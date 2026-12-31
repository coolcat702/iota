"""Compares compiler/src/parser/parser.iota with the Rust parser on real files.

    AST_DUMP_DIR=out cargo test ast_dump_repo      # the Rust ASTs, as JSON, one per .iota file
    iota compiler/tools/parse_dump.iota -o parse_dump    # the Iota parser as a program
    python3 -I tests/ast_compare.py out parse_dump

Each JSON dump is turned into the S-expression text that `Ast:render_program` prints, and compared
with the output of `parse_dump FILE`. Prints the files that differ and the first difference.
"""
import json, os, subprocess, sys


def q(s):
    out = ['"']
    for c in s:
        if c == '"': out.append('\\"')
        elif c == '\\': out.append('\\\\')
        elif c == '\n': out.append('\\n')
        elif c == '\t': out.append('\\t')
        elif c == '\r': out.append('\\r')
        elif ord(c) < 32 or ord(c) == 127: out.append('\\u{%x}' % ord(c))
        else: out.append(c)
    out.append('"')
    return ''.join(out)


def node(tag, *fields):
    return '(' + tag + ''.join(' ' + f for f in fields) + ')'


def seq(items): return '[' + ' '.join(items) + ']'
def opt(f, x): return 'none' if x is None else node('some', f(x))
def qual(x): return seq([q(s) for s in x])
def tup(*xs): return node('tuple', *xs)


def tagged(v):
    """('Tag', payload) of an externally tagged enum value; payload None for a unit variant."""
    if isinstance(v, str): return v, None
    (k, p), = v.items()
    return k, p


def args(p, n):
    return p if n > 1 else [p]


def literal(v):
    k, p = tagged(v)
    if k == 'Int': return node('Int', str(p))
    if k == 'Float': return node('Float', 'f:' + repr(float(p)))
    if k == 'Char': return node('Char', q(p))
    if k == 'String': return node('String', q(p))
    if k == 'Constructor': return node('Constructor', qual(p))
    return k


def pattern(v):
    k, p = tagged(v)
    if k == 'Hole': return 'Hole'
    if k == 'Variable': return node(k, q(p))
    if k == 'Literal': return node(k, literal(p))
    if k == 'Constructor': return node(k, qual(p[0]), pattern(p[1]))
    if k == 'Product': return node(k, pattern(p[0]), pattern(p[1]))
    if k in ('Left', 'Right'): return node(k, pattern(p))
    if k == 'And': return node(k, seq([pattern(x) for x in p]))
    raise Exception(k)


def typ(v):
    k, p = tagged(v)
    if k in ('Unit', 'Int', 'Float', 'Char', 'Hole'): return k
    if k == 'Var': return node(k, q(p))
    if k in ('Fn', 'Sum', 'Product', 'App', 'Annot'): return node(k, typ(p[0]), typ(p[1]))
    if k == 'Lit': return node(k, str(p))
    if k in ('Pi', 'Sigma'): return node(k, p[0], q(p[1]), typ(p[2]), typ(p[3]))
    if k == 'Match':
        return node(k, seq([tup(seq([typ(x) for x in ps]), typ(r)) for ps, r in p]))
    if k == 'Term': return node(k, expr(p))
    raise Exception(k)


def expr(v):
    k, p = tagged(v)
    if k == 'Hole': return 'Hole'
    if k == 'Qualified': return node(k, qual(p))
    if k == 'Literal': return node(k, literal(p))
    if k == 'Fn': return node(k, q(p[0]), expr(p[1]))
    if k in ('App', 'Product'): return node(k, expr(p[0]), expr(p[1]))
    if k == 'Match':
        return node(k, seq([tup(seq([pattern(x) for x in ps]), expr(b)) for ps, b in p]))
    if k == 'Type': return node(k, typ(p))
    if k == 'Named': return node(k, q(p[0]), expr(p[1]))
    if k == 'Let': return node(k, q(p[0]), opt(typ, p[1]), expr(p[2]), expr(p[3]))
    raise Exception(k)


def kind(v):
    k, p = tagged(v)
    if k == 'Type': return 'Type'
    if k == 'Data': return node(k, q(p))
    if k == 'Arrow': return node(k, kind(p[0]), kind(p[1]))
    if k == 'Term': return node(k, typ(p))
    raise Exception(k)


def constraint(c):
    return node('Constraint', q(c['type_var']), seq([q(x) for x in c['class_names']]),
                c['quantity'], opt(kind, c['kind']))


def binding(b):
    return node('Binding', q(b['name']), seq([constraint(c) for c in b['constraints']]),
                typ(b['typ']), opt(expr, b['value']), seq([binding(w) for w in b['with_clauses']]),
                opt(lambda f: node('ForeignLink', q(f['lib']), q(f['symbol'])), b['foreign']))


def header(h):
    return node('TypeHeader', seq([opt(kind, k) for k in h['param_kinds']]),
                seq([x for x in h['param_quantities']]), opt(kind, h['result_kind']),
                'true' if h['opaque'] else 'false')


def top(v):
    k, p = tagged(v)
    if k == 'Module': return node(k, q(p[0]), seq([top(x) for x in p[1]]))
    if k == 'ImportFile': return node(k, q(p))
    if k in ('ImportUnqualified', 'Import', 'Export'): return node(k, qual(p))
    if k == 'ImportAlias': return node(k, qual(p[0]), qual(p[1]))
    if k == 'Binding': return binding(p)
    if k == 'TypeDef':
        return node(k, qual(p[0]), seq([q(x) for x in p[1]]), typ(p[2]), header(p[3]))
    if k == 'ClassDef':
        return node(k, q(p[0]), seq([q(x) for x in p[1]]), seq([q(x) for x in p[2]]),
                    seq([binding(b) for b in p[3]]))
    if k == 'Instance':
        return node(k, q(p[0]), seq([typ(x) for x in p[1]]), seq([binding(b) for b in p[2]]))
    raise Exception(k)


def float_normal(s):
    import re
    return re.sub(r'f:([^ )\]]+)', lambda m: 'f:' + repr(float(m.group(1))), s)


def main():
    dump_dir, exe = sys.argv[1], sys.argv[2]
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    bad = 0
    names = sorted(os.listdir(dump_dir))
    for name in names:
        if not name.endswith('.json'): continue
        src = name[:-5]
        # the file's repo-relative path, recovered by trying `_` as `/`
        path = None
        for cand in candidates(src, root):
            if os.path.exists(cand): path = cand; break
        if path is None: print('?? no source for', name); continue
        want = '\n'.join(top(x) for x in json.load(open(os.path.join(dump_dir, name))))
        r = subprocess.run([exe, path], capture_output=True, text=True, errors='replace')
        got = float_normal(r.stdout.rstrip('\n'))
        if got != want:
            bad += 1
            i = next((i for i in range(min(len(got), len(want))) if got[i] != want[i]),
                     min(len(got), len(want)))
            print('DIFF', os.path.relpath(path, root), 'at', i)
            print('   want', want[max(0, i - 80):i + 120])
            print('   got ', (got or r.stderr)[max(0, i - 80):i + 120])
    print(bad, 'file(s) differ')
    sys.exit(1 if bad else 0)


def candidates(src, root):
    parts = src.split('_')
    # try every way of splitting the flattened name back into directories
    def rec(i, cur):
        if i == len(parts):
            yield os.path.join(root, cur); return
        yield from rec(i + 1, cur + '_' + parts[i] if cur else parts[i])
        if cur: yield from rec(i + 1, cur + '/' + parts[i])
    return rec(0, '')


main()
