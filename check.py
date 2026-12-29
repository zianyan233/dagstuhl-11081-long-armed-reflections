"""Exact checks of the gapped count. No files, shell commands or network."""
from itertools import combinations, product
from fractions import Fraction


def check(ok):
    if not ok:
        raise ValueError("palindrome regression failed")


def by_intervals(w):
    # Fix the entire factor and split it in all admissible ways.
    n = len(w)
    out = set()
    for a in range(n):
        for end in range(a + 2, n + 1):
            if a and end < n and w[a - 1] == w[end]:
                continue
            size = end - a
            for m in range((size + 2) // 3, size // 2 + 1):
                gap = size - m - m
                if gap >= 2 and w[a + m] == w[end - m - 1]:
                    continue
                if w[a:a + m] == w[end - m:end][::-1]:
                    out.add((a, m, gap))
    return out


def by_gap(w):
    # For each proposed gap, extend toward the boundaries until a mismatch.
    n = len(w)
    out = set()
    for left in range(1, n):
        for right in range(left, n):
            if right > left + 1 and w[left] == w[right - 1]:
                continue
            m = 0
            while left > m and right + m < n and w[left - m - 1] == w[right + m]:
                m += 1
            if m and m >= right - left:
                out.add((left - m, m, right - left))
    return out


def audit(w):
    hits = by_intervals(w)
    check(hits == by_gap(w))
    small = [2 * (a + m) + g for a, m, g in hits if g <= 1]
    check(len(small) == len(set(small)) <= 2 * len(w))
    check(len(hits) - len(small) <= 292 * len(w))
    charges = [[] for _ in w]
    for a, m, g in hits:
        if g >= 2:
            for x in range(a, a + (m + 1) // 2):
                charges[x].append((m, 2 * (a + m) + g))
    triples = 0
    for x, group in enumerate(charges):
        check(len(group) == len({c for m, c in group}))
        for m, _ in group:
            tail = [c for length, c in group if length >= 6 * m]
            for u, v in combinations(tail, 2):
                check(2 * abs(u - v) > m)
                triples += 1
        s = 1
        while group:
            m = min(group)[0]
            check(m >= s and sum(Fraction(1, l) for l, _ in group) <= Fraction(146, s))
            starts = sorted(4 * (c - 2 * x) for l, c in group if l < 6 * m)
            check(starts[0] >= 0 and starts[-1] + s <= 73 * m)
            check(all(a + s <= b for a, b in zip(starts, starts[1:])))
            group = [(l, c) for l, c in group if l >= 6 * m]
            s *= 2
    return hits, triples


def main():
    count = 0
    for n in range(13):
        for w in product("ab", repeat=n):
            audit(w)
            count += 1
    check(count == 8191)
    print("Binary words through length 12:", count)
    check((0, 2, 2) in audit("abxyba")[0])
    check((0, 2, 2) not in audit("abxxba")[0])
    check((1, 2, 2) not in audit("zabxybaz")[0])
    check(all(g < 2 for _, _, g in audit("a" * 60)[0]))
    blocks = audit("abxybazt" * 8)[0]
    check(all((8 * j, 2, 2) in blocks for j in range(8)))
    v = ("aaaba" * 3)[:13]
    s = v + "ab" + v[::-1] + v[::-1][-5:]
    hits, t = audit(s)
    check(len(s) == 33 and {(0, 2, 2), (0, 13, 2), (0, 13, 7)} <= hits)
    check(t > 0)
    u = s + "b" * 45
    hits, t2 = audit(u + "ab" + u[::-1])
    check((0, 78, 2) in hits and t2 > 0)
    print("Cross-scale triples at front positions (33, 158):", t, t2)
    print("All checks passed.")


if __name__ == "__main__":
    main()
