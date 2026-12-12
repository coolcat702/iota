/* A small library for tests/ffi: every type mapping, checked on the C side. */
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct { uint8_t r, g, b, a; } Color;
typedef struct { float x, y; } Vector2;
typedef struct { Vector2 offset, target; float rotation, zoom; } Camera;
typedef struct { double d; bool flag; int64_t big; } Mixed;
typedef enum { RED, GREEN, BLUE } Channel;

void t_hello(const char *who, int32_t n) { printf("hello %s %d\n", who, n); fflush(stdout); }
int32_t t_add(int32_t a, int32_t b) { return a + b; }
int32_t t_i8(int8_t x) { return x; }
int32_t t_u8(uint8_t x) { return x; }
int32_t t_i16(int16_t x) { return x; }
int32_t t_u16(uint16_t x) { return x; }
int8_t t_ret_i8(void) { return -2; }
uint8_t t_ret_u8(void) { return 254; }
uint32_t t_ret_u32(void) { return 4294967295u; }
int64_t t_i64(int64_t x) { return x * 3; }
uint64_t t_u64(uint64_t x) { return x + 1; }
float t_f32(float x) { return x / 2; }
double t_f64(double x, float y, int32_t z) { return x + y + z; }
bool t_not(bool b) { return !b; }
Channel t_next(Channel c) { return (Channel)((c + 1) % 3); }
Channel t_bad_enum(void) { return (Channel)7; }
size_t t_unused_never_declared(void) { return 0; }
int32_t t_len(const char *s) { return (int32_t)strlen(s); }
const char *t_skip(const char *s) { return *s ? s + 1 : s; }
const char *t_null(void) { return NULL; }
int32_t t_color(Color c, int32_t k) { return c.r + c.g * 10 + c.b * 100 + c.a * 1000 + k; }
Color t_make_color(uint8_t v) { return (Color){v, (uint8_t)(v + 1), (uint8_t)(v + 2), 255}; }
Vector2 t_vadd(Vector2 a, Vector2 b) { return (Vector2){a.x + b.x, a.y + b.y}; }
float t_camera(Camera c) { return c.offset.x + 10 * c.offset.y + 100 * c.target.x + 1000 * c.target.y + c.rotation + c.zoom / 10; }
Camera t_make_camera(void) { return (Camera){{1, 2}, {3, 4}, 5, 6}; }
Mixed t_mixed(Mixed m) { return (Mixed){m.d * 2, !m.flag, m.big + 1}; }
static int32_t counter;
void t_tick(void) { counter++; }
int32_t t_ticks(void) { return counter; }

/* pointers and handles */
typedef struct Counter { int32_t n; } Counter;
static int32_t counters_open;
Counter *t_counter_new(int32_t n) { Counter *c = malloc(sizeof *c); c->n = n; counters_open++; return c; }
int32_t t_counter_bump(Counter *c) { return ++c->n; }
void t_counter_free(Counter *c) { counters_open--; free(c); }
int32_t t_counters_open(void) { return counters_open; }
int32_t t_open(int32_t n, Counter **out) { if (n < 0) { *out = NULL; return 1; } *out = t_counter_new(n); return 0; }
Counter *t_nothing(void) { return NULL; }

int32_t t_sum(const int32_t *xs, int32_t n) { int32_t s = 0; for (int32_t i = 0; i < n; i++) s += xs[i]; return s; }
void t_fill_f32(float *xs, int32_t n) { for (int32_t i = 0; i < n; i++) xs[i] = (float)i / 2; }
void t_bytes(uint8_t *b) { b[0] = 255; b[1] = 1; }

typedef struct { Color color; Vector2 at; const char *label; int64_t id; } Sprite;
void t_move(Sprite *s, float dx) { s->at.x += dx; s->color.r++; s->id++; }
void t_print_sprite(const Sprite *s) { printf("%s %d %g %g %lld\n", s->label, s->color.r, s->at.x, s->at.y, (long long)s->id); fflush(stdout); }

typedef struct { uint8_t *data; int32_t len; } Slice;
Slice t_slice(void) { static uint8_t d[] = {7, 8, 9}; return (Slice){d, 3}; }
int32_t t_slice_sum(Slice s) { int32_t n = 0; for (int32_t i = 0; i < s.len; i++) n += s.data[i]; return n; }

static const char *kept;
void t_keep(const char *s) { kept = s; }
int32_t t_kept_len(void) { return (int32_t)strlen(kept); }

/* function pointers, callbacks, globals, variadics */
#include <stdarg.h>
int32_t t_answer = 42;
int32_t t_apply(int32_t (*f)(int32_t), int32_t x) { return f(x); }
void t_sort(int32_t *xs, int32_t n, int (*cmp)(const void *, const void *)) { qsort(xs, n, sizeof *xs, cmp); }
int32_t (*t_get_add(void))(int32_t, int32_t) { return t_add; }
double t_fold(double (*f)(double, Channel, Vector2, int64_t, Counter *), int32_t n) {
	double acc = 0;
	for (int32_t i = 0; i < n; i++) acc = f(acc, (Channel)(i % 3), (Vector2){(float)i, 0.5f}, (int64_t)i * 4294967296LL + 7, NULL);
	return acc;
}
Channel t_pick(Channel (*f)(Channel, bool), Channel c) { return f(c, true); }
void t_each(void (*f)(int32_t), int32_t n) { for (int32_t i = 0; i < n; i++) f(i); }
int32_t t_vfmt(const char *fmt, ...) {
	va_list ap; va_start(ap, fmt);
	int32_t n = vprintf(fmt, ap);
	va_end(ap); fflush(stdout);
	return n;
}
