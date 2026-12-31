"""Compares compiler/tools/check_files.iota (loading + explicit exports) with the Rust compiler.

    iota compiler/tools/check_files.iota -o check_files
    python3 -I tests/vis_compare.py ./iota ./check_files file.iota ...

For each file the Rust compiler says whether the name visibility check passes (or the program
stops before it, at loading), and the Iota program must say the same. Prints the files that differ.
"""
import re, subprocess, sys


def rust(iota, path):
    r = subprocess.run([iota, path, '--emit', 'check'], capture_output=True, text=True, errors='replace')
    out = re.sub(r'\x1b\[[0-9;]*m', '', r.stdout + r.stderr)
    if 'could not load every required file' in out or 'failed to parse' in out:
        return 'load'
    if 'name visibility check failed' in out:
        return 'private'
    return 'ok'


def iota_side(exe, paths):
    r = subprocess.run([exe] + paths, capture_output=True, text=True, errors='replace')
    res = {}
    for line in r.stdout.split('\n'):
        if ': ' not in line: continue
        path, rest = line.split(': ', 1)
        res[path] = 'ok' if rest == 'ok' else 'load' if rest.startswith('load:') else 'private'
    return res


def main():
    iota, exe, paths = sys.argv[1], sys.argv[2], sys.argv[3:]
    mine = iota_side(exe, paths)
    bad = 0
    for p in paths:
        want, got = rust(iota, p), mine.get(p, '?')
        if want != got:
            bad += 1
            print('DIFF', p, 'rust:', want, 'iota:', got)
    print(len(paths), 'files,', bad, 'differ')
    sys.exit(1 if bad else 0)


main()
