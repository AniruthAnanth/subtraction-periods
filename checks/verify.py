#!/usr/bin/env python3
"""Independent checks for the subtraction-game construction, Python 3.9+.

The finite calculation uses ordinary sets of offsets. The sample games run
the normal-play recurrence on actual heaps without using the counter model.
No Python computation is trusted by the Lean proof.
"""

import argparse
from itertools import product
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
W = 256
SWITCH = 98
DELTA = 122


def require(condition, message):
    if not condition:
        raise ValueError(message)


def base_moves():
    challenge = (ROOT / "Challenge.lean").read_text(encoding="utf-8")
    spec = (ROOT / "Counter" / "Spec.lean").read_text(encoding="utf-8")
    start = "namespace Subtraction"
    lhs = challenge.split(start, 1)[1].split("/-- For every n", 1)[0].strip()
    rhs = spec.split(start, 1)[1].split("end Subtraction", 1)[0].strip()
    require(lhs == rhs, "Challenge and Solution definitions differ")
    match = re.search(r"def base : List Nat :=\s*\[([\s\d,]+)\]", challenge)
    require(match, "Cannot read the move list")
    moves = tuple(int(s) for s in match.group(1).split(","))
    require(len(moves) == len(set(moves)) == 90, "Invalid base size")
    require(min(moves) > 0 and max(moves) < W, "Invalid base range")
    require(SWITCH not in moves, "Switch is already in the base")
    return moves


# Each record lists reset, boundary request, pulse, old bit and carry in.
# The empty past is treated separately.
def make_tile(reset, request, pulse, y, c):
    active = {0, 1, 4}
    for i, signal in (
        (24, reset), (32, not request), (74, pulse), (120, not y),
        (146, not pulse), (154, pulse), (164, not c), (177, y),
        (226, not y and not c), (232, y and c), (242, y != c),
    ):
        if signal:
            active.add(i)
    return frozenset(active)


LIVE = [
    make_tile(1, 1, 1, 0, 1),
    *(make_tile(0, 1, 1, y, 1) for y in (0, 1)),
    *(make_tile(0, 0, 0, y, c) for c, y in product((0, 1), repeat=2)),
    make_tile(1, 1, 0, 0, 1),
]
ALL = [frozenset(), *LIVE]


def follows(stop, prev, old, cur):
    reset = (not prev or 232 in prev) and (not old or 154 in old)
    request = reset or 154 in old
    pulse = request and not (stop and 232 in prev)
    cin = pulse or 232 in prev
    return ((24 in cur) == reset and (32 not in cur) == request
            and (154 in cur) == pulse and (164 not in cur) == cin
            and (177 in cur) == (242 in old))


def check_tiles(moves):
    positions = set(range(W))
    reserved = set().union(*LIVE)
    require(len(reserved) == 14, "Unexpected number of reserved positions")
    for tile in LIVE:
        require({r for r in tile if r+1 in tile} == {0} and W-1 not in tile,
                "Boundary marker is ambiguous")
    require(max(LIVE[-1] ^ make_tile(0, 0, 0, 1, 0)) == 177,
            "Incorrect last disagreement")
    require(min(LIVE[0] ^ LIVE[-1]) == 74, "Incorrect first difference")
    free = set(range(W)) - {(i-j) % W for i in reserved for j in reserved}
    require(len(free) == 127 and {2, 17} <= free, "Incorrect residue set")
    for k in range(10):
        j = 256*k+9
        n = 1 << j
        e = n+j+8
        require((257*e) % W in free and 257*e > W*n-DELTA, "Dagstuhl move")
        # Avoid expanding 2^e. Check the odd factor and the exponent separately.
        require(W*n == 1 << (e-n), "Dagstuhl period")
    print("All 127 safe residues and 10 symbolic Dagstuhl examples passed.")
    count = 0
    for z, prev, old, cur in product((False, True), ALL, ALL, LIVE):
        if not follows(z, prev, old, cur):
            continue
        count += 1
        short = (*moves, SWITCH) if z else moves
        # Use integer positions relative to the current tile, with the
        # preceding tile assigned positions from -256 to -1.
        source = cur | {i-W for i in prev}
        hits = {i+s for i in source for s in short if 0 <= i+s < W}
        hits.update(i-DELTA for i in old if i >= DELTA)
        require(hits == positions-cur, f"Wrong short or delayed hits in case {count}")
        # Any part of the long move coming from the next tile must be safe.
        for other in ALL:
            spill = {W+i-DELTA for i in other if i < DELTA}
            require(not (spill & cur), f"Spill collision in case {count}")
    require(count == 150, f"Unexpected case count {count}")
    print(f"Local check passed for {count} triples including the switch choice,"
          f" each with {len(ALL)} spill cases.")


def direct(moves, length):
    # The low bit of 'reached' says whether the player at heap x can
    # move to a previously discovered losing position. Initially no heap
    # has been marked. A newly found loss marks all its legal successors.
    step = sum(1 << s for s in moves)
    reached = 0
    losses = bytearray(length)
    for x in range(length):
        if not reached & 1:
            losses[x] = 1
            reached |= step
        reached >>= 1
    return losses


def prime_divisors(v):
    a = 2
    while a*a <= v:
        if v % a == 0:
            yield a
            while v % a == 0:
                v //= a
        a += 1
    if v > 1:
        yield v


def check_game(base, n, stop):
    largest = W*n-DELTA
    moves = (*base, largest, SWITCH) if stop else (*base, largest)
    size = W*n*(1 << n)
    b, p = (size + 178, W*n) if stop else (0, size)
    # Equal windows of max(moves) outcomes imply identical futures.
    w = direct(moves, b+p+largest)
    require(w[b:b+largest] == w[b+p:b+p+largest], "Window mismatch")
    if b:
        require(w[b-1] != w[b+p-1], "Onset can be shortened")
    # A nonprimitive block has a period p/r for some prime r dividing p.
    for r in prime_divisors(p):
        shift = p // r
        require(w[b:b+p-shift] != w[b+shift:b+p], "Period can be shortened")
    # Independent move-by-move check of the recurrence for an initial segment.
    for x in range(min(8192, len(w))):
        require(w[x] == all(not w[x-s] for s in moves if x >= s),
                f"Direct recurrence failed at {x}")
    if n <= 8:
        # Independently check mex, the shift for sink play, and a dense
        # extension containing every safe move below the maximum.
        r = set().union(*LIVE)
        free = set(range(W)) - {(x-y) % W for x in r for y in r}
        extended = set(moves) | {s for s in range(1, largest) if s % W in free}
        require(direct(extended, len(w)) == w, "A safe move changed an outcome")
        sg = []
        sink = [True]
        for x in range(min(8192, len(w))):
            opts = {sg[x-s] for s in moves if s <= x}
            v = 0
            while v in opts:
                v += 1
            sg.append(v)
            require((v == 0) == w[x], "Grundy projection failed")
            sink.append(all(not sink[max(0, x+1-s)] for s in moves))
        require(sink[1:largest+1] == [False]*largest, "Bad sink initial values")
        tail = sink[largest+1:]
        require(bytes(tail) == w[:len(tail)], "Bad sink translation")
    return (b, p), w


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, default=8, choices=range(2, 15),
                        help="check every length 2 through this value (default 8)")
    args = parser.parse_args()
    base = base_moves()
    check_tiles(base)
    print(" n     max      running (onset, period)        stopped (onset, period)")
    for n in range(2, args.through+1):
        a, running = check_game(base, n, False)
        b, stopped = check_game(base, n, True)
        x = a[1] + 74
        require(memoryview(running)[:x] == memoryview(stopped)[:x],
                "Earlier disagreement")
        require(running[x] == 1 and stopped[x] == 0, "Missing first difference")
        del running, stopped
        print(f"{n:2d}  {W*n-DELTA:6d}  {str(a):>27s}  {str(b):>29s}", flush=True)


if __name__ == "__main__":
    main()
