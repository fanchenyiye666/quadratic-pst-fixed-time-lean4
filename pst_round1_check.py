"""Round 1, Python >= 3.9. Independent inequalities and two small toy tests.

No input from pst_probe. No actual large graph, search, or external packages.
"""
from collections import Counter, deque
from fractions import Fraction as Q
from itertools import combinations

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def constants():
    s = 3**12
    k = 27*s
    # Divide the per-stage estimates by M and use M >= 2*s^2.
    m0 = 2*s*s
    assert Q(s+9, m0) + 18 < 19
    assert Q(5, m0) + Q(456, s) < Q(1, 1000)
    assert Q(3, 2000) < Q(1, 18*8)
    assert Q(7, 8)*27 - 4 >= Q(27, 2) >= 6
    assert 5 + Q(3*(s+9), s) + 2*243 < 500 < Q(s, 9)-250
    assert 9 - Q(19, 8) > 1 > Q(18, s)
    assert Q(2*106, 9) + Q(12*(s+9), s*s) + 81 < 106
    assert k % 4 == 3
    print("Full constants: PASS, k =", k, "C0 =", 1+212*k*k)


def merge(items, r, x, exchange):
    """Items are tuples of row IDs. Keep repeated tokens, compare distinct rows."""
    assert len(items) % r == 0
    groups = [list(range(j, j+r)) for j in range(0, len(items), r)]
    support = [set(a) for a in items]
    swaps = 0
    if exchange:
        # Compute the actual symmetric irreflexive conflict degrees.
        incidence = {}
        for j, colors in enumerate(support):
            for color in colors:
                incidence.setdefault(color, set()).add(j)
        degree = max(len(set().union(*(incidence[c] for c in a)))-1
                     for a in support)
        assert degree <= x and len(items) > 2*r*x
        for g in groups:
            while True:
                a = next((j for j, l in combinations(range(r), 2)
                          if support[g[j]] & support[g[l]]), None)
                if a is None:
                    break
                occupied = set().union(*(support[j] for j in g))
                X = support[g[a]]
                other, b = next((t, j) for t in groups
                                if all(X.isdisjoint(support[l]) for l in t)
                                for j, l in enumerate(t)
                                if occupied.isdisjoint(support[l]))
                g[a], other[b] = other[b], g[a]
                swaps += 1
        assert all(support[j].isdisjoint(support[l])
                   for g in groups for j, l in combinations(g, 2))
    out = [sum((items[j] for j in g), ()) for g in groups]
    assert Counter(c for a in items for c in a) == Counter(c for a in out for c in a)
    return out, swaps


def colors(t):
    # Synthetic top allocations, not data from the full ternary construction.
    # F=27, p=3t, x_9=t. The prescribed 13 native rows suffice for N>6*x_9.
    p, h = 3*t, 5
    n = 2*p+1
    items = []
    trace = []
    for w in (1, 3, 9, 27):
        x = Q(p*w, 27)
        if w == 27:
            q, rem = divmod(n*h-len(items), p)
            counts = [p]*q + ([rem] if rem else [])
        else:
            counts = {1: [t//9]*3, 3: [t//3]*17, 9: [(t+1)//2]*13}[w]
        assert max(counts) <= x
        items += [((w, j),) for j, cnt in enumerate(counts) for _ in range(cnt)]
        r = h if w == 27 else 3
        items, swaps = merge(items, r, x, x >= 27)
        assert all(sum(c[0] for c in a) == w*r for a in items)
        peak = max(max(Counter(a).values()) for a in items)
        assert peak <= 26
        trace.append((w, swaps, peak))
    assert len(items) == n and trace[2][1] and trace[3][1]
    print("Toy x_9 =", t, "n =", n, "(weight, swaps, peak multiplicity):", trace)


def toy_graph(d, k=3):
    # At d=4 the inner block has row sums 3, column sums 2 and entries up to 2.
    block = [[2, 1, 0, 0, 0, 0], [0, 1, 2, 0, 0, 0],
             [0, 0, 0, 2, 1, 0], [0, 0, 0, 0, 1, 2]]
    star = [[1]*d]
    half = [star] if d == 2 else [star, block]
    blocks = half + [list(zip(*b)) for b in reversed(half)]
    cur = [[0]]
    order, edges = 1, []
    for i, matrix in enumerate(blocks):
        nxt = []
        size = 1 if i == d-1 else k*k
        for _ in matrix[0]:
            nxt.append(list(range(order, order+size)))
            order += size
        for row, left in zip(matrix, cur):
            for c, right in zip(row, nxt):
                if i in (0, d-1):
                    assert c == 1
                    edges.extend((a, b) for a in left for b in right)
                else:
                    edges.extend((a, right[(j+l) % size])
                                 for j, a in enumerate(left) for l in range(k*c))
        cur = nxt
    assert order == 2 + (2 if d == 2 else 14)*k*k
    return order, edges


def check_walk(d, odd):
    # Full adjacency action. Prove support containment by polynomial annihilation,
    # then evaluate the exponential by rational interpolation after factoring (-i)^odd.
    n, edges = toy_graph(d)
    spectrum = [3*(d-2*j) for j in range(d+1)]
    if odd:
        edges = edges + [(a+n, b+n) for a, b in edges] + [(a, a+n) for a in range(n)]
        n *= 2
        spectrum = sorted({a+b for a in spectrum for b in (-1, 1)})
    adj = [set() for _ in range(n)]
    for a, b in edges:
        assert a != b and a not in adj[b]
        adj[a].add(b)
        adj[b].add(a)
    dist, todo = {0: 0}, deque([0])
    while todo:
        a = todo.popleft()
        for b in adj[a]:
            if b not in dist:
                dist[b] = dist[a]+1
                todo.append(b)
    assert len(dist) == n and dist[n-1] == d+odd

    def shifted(v, lam):
        return [sum(v[j] for j in row)-lam*v[i] for i, row in enumerate(adj)]

    src = [1]+[0]*(n-1)
    out = [Q(0)]*n
    for lam in spectrum:
        assert lam % 2 == odd
        v, denominator = src, 1
        for mu in spectrum:
            if lam != mu:
                v = shifted(v, mu)
                denominator *= lam-mu
        assert not any(shifted(v, lam))
        scale = Q(1 if lam % 4 < 2 else -1, denominator)
        out = [a+scale*b for a, b in zip(out, v)]
    assert out == [0]*(n-1) + [(-1)**(d//2)]
    print("Toy d =", d+odd, "vertices =", n, "edges =", len(edges),
          "distance =", dist[n-1], "phase =", ("1", "-i", "-1", "i")[(d+odd) % 4])


if __name__ == "__main__":
    constants()
    for threshold in (27, 78):
        colors(threshold)
    for base in (2, 4):
        for extra in (0, 1):
            check_walk(base, extra)
