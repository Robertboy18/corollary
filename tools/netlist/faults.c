// Simulate 512 copies in parallel. Bit 0 is the reference. Bits 1–511 each carry one fault. tools/netlist/faults.py writes both files.
//
//   faults <circuit> <faults> scenarios <stimulus>    a fault is found when a pin differs from the Lean model in some clock, or a bit that the host reads is wrong
//   faults <circuit> <faults> states <seed> <n>       n random states, one clock each: a fault is found when a next value or an output pin differs from copy 0
//
// Prints for each fault how many scenarios find it, the first clock in which one does, and the number of that scenario; or 1 and the number of the first such state.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef uint64_t V __attribute__((vector_size(64), aligned(64)));
typedef struct { int level, op, first, end; } Run;                 // gates of one kind on one level: none needs another one of them
typedef struct { int a, b, s; } Gate;                              // gate i drives net base + i
typedef struct { int d, init, still, fault; } Reg;                 // register i drives net 2 + i; a still one never changes; `fault`: its first one
typedef struct { int kind, place, pin, other, level, op; Gate gate; } Fault;      // sorted by level and place; faults of registers have level 0, `gate` is the gate as it was
enum { NOT, AND, OR, XOR, MUX, XUM };                              // XUM: a multiplexer with its data inputs swapped
enum { STUCK0, STUCK1, INVERTED, GATE, INPUT, RESET, REGISTER };

static int regs, runs, gates, base, outs[24], pins[18], faults;
static Run *run;
static Gate *gate;
static Reg *reg;
static Fault *fault;                                               // fault f sits in copy f + 1
static V *net;
static unsigned char *moved;                                       // for each net: has it changed since the last clock, in any copy

static V all(int x) { uint64_t w = x ? ~0ull : 0; return (V){w, w, w, w, w, w, w, w}; }
static V copy(int i) { V v = all(0); v[i / 64] = 1ull << i % 64; return v; }
static int get(V v, int i) { return v[i / 64] >> i % 64 & 1; }
static int any(V v) { uint64_t w = 0; for (int i = 0; i < 8; i++) w |= v[i]; return w != 0; }
static void put(int n, V v) { moved[n] = any(v ^ net[n]); net[n] = v; }

static V value(int op, V a, V b, V s) {
  switch (op) {
    case NOT: return ~a;
    case AND: return a & b;
    case OR: return a | b;
    case XOR: return a ^ b;
    case MUX: return (a & ~s) | (b & s);
    default: return (b & ~s) | (a & s);
  }
}

// The gates level by level: all of them, or only those with an input that has changed.  Gates with a fault come last on their level, one after the other: `gate` has no inputs for
// them, so the loops leave them alone, and the fault has a copy.
static void eval(int full) {
  int f = 0;
  while (f < faults && fault[f].level == 0) f++;
  for (int r = 0; r < runs; r++) {
#define EACH(e) for (int i = run[r].first; i < run[r].end; i++) { \
      Gate g = gate[i]; \
      if (!full && !(moved[g.a] | moved[g.b] | moved[g.s])) { moved[base + i] = 0; continue; } \
      V a = net[g.a], b = net[g.b], s = net[g.s]; (void)b; (void)s; put(base + i, e); } break
    switch (run[r].op) {
      case NOT: EACH(~a);
      case AND: EACH(a & b);
      case OR: EACH(a | b);
      case XOR: EACH(a ^ b);
      default: EACH((a & ~s) | (b & s));
    }
    if (r + 1 < runs && run[r + 1].level == run[r].level) continue;
    while (f < faults && fault[f].level == run[r].level) {
      int here = fault[f].place;
      Gate g = fault[f].gate;
      V v = value(fault[f].op, net[g.a], net[g.b], net[g.s]);
      for (; f < faults && fault[f].place == here; f++) {
        Fault *x = fault + f;
        V m = copy(f + 1), z;
        Gate h = x->gate;
        if (x->kind == INPUT) *(x->pin == 0 ? &h.a : x->pin == 1 ? &h.b : &h.s) = x->other;
        z = x->kind == STUCK0 ? all(0) : x->kind == STUCK1 ? all(1) : value(x->kind == GATE ? x->pin : x->op, net[h.a], net[h.b], net[h.s]);
        if (x->kind == INVERTED) z = ~z;
        v = (v & ~m) | (z & m);
      }
      put(base + here, v);
    }
  }
}

// What register i gets with the next clock.
static V next(int i) {
  V v = net[reg[i].d];
  for (int f = reg[i].fault; f < faults && fault[f].level == 0 && fault[f].place == i; f++)
    if (fault[f].kind == REGISTER) { V m = copy(f + 1); v = (v & ~m) | (net[reg[fault[f].other].d] & m); }
  return v;
}

static void *some(size_t n) { void *p = aligned_alloc(64, (n + 64) / 64 * 64); if (!p) exit(3); memset(p, 0, n); return p; }
static void take(void *p, size_t n, FILE *f) { if (fread(p, 4, n, f) != n) { fprintf(stderr, "short file\n"); exit(3); } }

static void load(const char *circuit, const char *list) {
  int h[4];
  FILE *f = fopen(circuit, "rb");
  take(h, 4, f);
  regs = h[0]; base = h[1]; runs = h[2]; gates = h[3];
  run = some(sizeof(Run) * runs); gate = some(sizeof(Gate) * gates); reg = some(sizeof(Reg) * regs);
  take(run, 4 * (size_t)runs, f); take(gate, 3 * (size_t)gates, f);
  for (int i = 0; i < regs; i++) { take(reg + i, 3, f); reg[i].fault = 511; }
  take(outs, 24, f); take(pins, 18, f);
  fclose(f);
  f = fopen(list, "rb");
  take(&faults, 1, f);
  if (faults > 511) exit(3);
  fault = some(sizeof(Fault) * 512);
  for (int i = 0; i < faults; i++) take(fault + i, 5, f);
  fclose(f);
  for (int i = faults - 1; i >= 0; i--) if (!fault[i].level) reg[fault[i].place].fault = i;
  for (int i = 0; i < faults; i++) if (fault[i].level) {
    int r = 0, same = i && fault[i - 1].level && fault[i - 1].place == fault[i].place;
    while (run[r].end <= fault[i].place) r++;
    fault[i].op = run[r].op;
    fault[i].gate = same ? fault[i - 1].gate : gate[fault[i].place];
    gate[fault[i].place] = (Gate){0, 0, 0};
  }
  net = some(sizeof(V) * (base + (size_t)gates)); moved = some(base + (size_t)gates);
  net[1] = all(1);
}

static void reset(void) {
  for (int i = 0; i < regs; i++) net[2 + i] = all(reg[i].init);
  for (int f = 0; f < faults && !fault[f].level; f++) if (fault[f].kind == RESET) net[2 + fault[f].place] ^= copy(f + 1);
}

int main(int argc, char **argv) {
  static int count[512], first[512], where[512];
  if (argc < 5) return 2;
  load(argv[1], argv[2]);
  net[pins[16]] = net[pins[17]] = all(1);                          // ena and rst_n
  if (!strcmp(argv[3], "scenarios")) {
    char l[64];
    int scenario = -1, clock = 0;
    long clocks = 0;
    V seen = all(0), *later = some(sizeof(V) * regs);
    int *which = some(sizeof(int) * regs);
    FILE *in = fopen(argv[4], "r");
    while (fgets(l, sizeof l, in)) {                               // stimulus.py: flags, ui_in, uio_in, then uio_out, uio_oe, uo_out[7:1] as the model gives them
      uint64_t w = strtoull(l, 0, 16);
      int flags = w >> 40, in16 = (w >> 32 & 255) | (w >> 24 & 255) << 8, out24 = (w >> 16 & 255) | (w >> 8 & 255) << 8 | (w & 127) << 17;
      if (!(flags & 1)) { reset(); continue; }
      if (flags & 16) { scenario++; clock = 0; seen = all(0); }
      for (int i = 0; i < 16; i++) put(pins[i], all(in16 >> i & 1));
      eval(clock == 0);
      V bad = all(0);
      if (flags & 2) for (int i = 0; i < 24; i++) if (i != 16) bad |= net[outs[i]] ^ all(out24 >> i & 1);
      if (flags & 4) bad |= net[outs[16]] ^ all(flags >> 3 & 1);   // MISO
      bad &= ~seen;
      seen |= bad;
      for (int i = 0; i < 8; i++)
        for (uint64_t b = bad[i]; b; b &= b - 1) {
          int c = 64 * i + __builtin_ctzll(b);
          if (!count[c]++ || clock < first[c]) { first[c] = clock; where[c] = scenario; }
        }
      int n = 0;                                                   // the registers whose next value has changed; the others keep their value
      for (int i = 0; i < regs; i++) if (clock == 0 || moved[reg[i].d] || reg[i].fault < faults) { later[n] = next(i); which[n++] = i; }
      memset(moved + 2, 0, regs);
      for (int i = 0; i < n; i++) put(2 + which[i], later[i]);
      clock++; clocks++;
    }
    fprintf(stderr, "scenarios %d, clocks %ld, the chip without a fault %s\n", scenario + 1, clocks, count[0] ? "DIFFERS" : "agrees");
  } else {
    uint64_t z = 88172645463325252ull + 977 * strtoull(argv[4], 0, 10);
    long n = argc > 5 ? atol(argv[5]) : 1000;
#define RANDOM (z ^= z << 13, z ^= z >> 7, z ^= z << 17, z >> 20)
    for (long k = 0; k < n; k++) {
      int share = k % 3;                                           // a half, a quarter or three quarters of the bits are 1
      for (int i = 0; i < regs; i++) {
        int w = RANDOM & 3;
        net[2 + i] = all(reg[i].still ? reg[i].init : share == 0 ? w & 1 : share == 1 ? w == 0 : w != 0);
      }
      for (int i = 0; i < 16; i++) net[pins[i]] = all(RANDOM & 1);
      eval(1);
      V bad = all(0);
      for (int i = 0; i < 24; i++) bad |= net[outs[i]] ^ all(get(net[outs[i]], 0));
      for (int i = 0; i < regs; i++) { V v = next(i); bad |= v ^ all(get(v, 0)); }
      for (int c = 0; c < 512; c++) if (get(bad, c) && !count[c]) { count[c] = 1; first[c] = k; }
    }
    fprintf(stderr, "random states %ld\n", n);
  }
  for (int f = 1; f <= faults; f++) printf("%d %d %d\n", count[f], count[f] ? first[f] : -1, count[f] ? where[f] : -1);
  return count[0] > 0;
}
