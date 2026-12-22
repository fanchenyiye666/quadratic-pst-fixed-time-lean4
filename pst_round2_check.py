"""Bounded second-round PST audit. Python 3.9+, standard library, assertions required.

Full parameters use counts, never full rows or a large graph. Synthetic matrices
and tiny product graphs are explicitly separate tests. Run from this directory:
    python -B pst_round2_check.py
"""
from collections import Counter, deque
from fractions import Fraction
from math import comb
from pst_round1_check import merge, toy_graph

if not __debug__:
    raise RuntimeError("Assertions required. Do not use -O.")

S = 3**12
K = 27
C0 = 1 + 212*(K*S)**2
totals = Counter()


def qnorm(d, j):
    return 81 * (S//9)**(2*j) * comb(d, j)


def powers(top):
    z = 1
    while z <= top:
        yield z
        z *= 3


def top_value(norm, m):
    # Largest power of 3 with 9*m*B^2 <= norm.
    answer = 1
    for z in powers(norm):
        if 9*m*z*z > norm:
            break
        answer = z
    assert 9*m*answer**2 <= norm < 81*m*answer**2
    return answer


def legal_input(d, i, pattern):
    """Synthesize old multiplicities by carrying base-9 digits, without any prior layer."""
    m = S*S*d
    if i == 2:
        return {1: m}
    r = qnorm(d, i-1)
    f = top_value(r, m)
    if pattern == "floor":
        f *= 3   # choose the last free digit to make c_F exactly M
    counts = {}
    for j, w in enumerate(powers(f)):
        if w == f:
            counts[w] = r
            break
        if 3*w == f and pattern == "floor":
            c = r-9*m
        elif pattern == "high" or (pattern == "zig" and j % 2 == 0):
            cap = min(81*m, r-9*m) if 3*w == f else 81*m
            c = cap-(cap-r) % 9
        else:
            c = S+(r-S) % 9
        assert S <= c <= 81*m and (r-c) % 9 == 0
        counts[w] = c
        r = (r-c)//9
    assert m <= counts[f] <= 81*m
    if pattern == "floor":
        assert counts[f] == m
    return counts


def debit(bank, b, groups, cyclic, weight, beta, F, m):
    """Rows keyed by remaining cash in original units. Stress the poorest rows first."""
    per, extra = divmod(groups, sum(bank.values())) if cyclic else (0, groups)
    total = 0
    new = Counter()

    def apply(rest, number, assigned):
        nonlocal total
        if number == 0:
            return
        assert rest % b == 0
        used = (rest//b) % 3 + 3*assigned
        after = rest-b*used
        assert after >= 0 and after % (3*b) == 0
        if weight == F:
            assert used < 500
        elif b <= weight:
            assert 1000*used < m and 8*(beta*weight-after) < beta*weight
        elif beta*weight >= 27*b:
            assert used <= 8
        else:
            assert used <= 26
        total += used*number
        new[after] += number

    for rest, number in sorted(bank.items()):
        if cyclic:
            t = min(number, extra)
            apply(rest, t, per+1)
            apply(rest, number-t, per)
            extra -= t
        else:
            cap = rest//(3*b)
            full = min(number, extra//cap) if cap else 0
            apply(rest, full, cap)
            extra -= full*cap
            number -= full
            if extra and number and cap:
                assert extra < cap
                apply(rest, 1, extra)
                number -= 1
                extra = 0
            apply(rest, number, 0)
    assert extra == 0 and sum(new.values()) == sum(bank.values())
    return new, total


def adversarial(d, i, pattern):
    assert d % 2 == 0 and 2 <= i <= d//2
    m, alpha, beta = d*S*S, 9*i, (S*S//9)*(d+1-i)
    f = legal_input(d, i, pattern)
    F = max(f)
    assert set(f) == set(powers(F))
    assert all(S <= c <= 81*m for c in f.values()) and f[F] >= m
    assert sum(w*w*c for w,c in f.items()) == qnorm(d, i-1)
    R = qnorm(d, i)
    B = top_value(R, m)
    assert B > F and B % F == 0
    h, p = alpha*B//F, Fraction(beta*F, B)
    assert all(S <= 9*x and S*x <= 9*m for x in (h, p))
    H = len(list(powers(B)))-1
    assert H <= 12*d
    bank = {w: Counter({beta*w:c}) for w,c in f.items()}
    widths = {}
    for b in powers(B):
        assert R % (b*b) == 0 and 8*R > 53*m*B*B
        assert sum(w*r*n for w in f for r,n in bank[w].items()) == alpha*R
        for w, rows in bank.items():
            assert sum(rows.values()) == f[w]
            assert all(0 <= r <= beta*w and r % b == 0 for r in rows)
            if w < F and w < b and beta*w >= 27*b:
                assert 8*min(rows) >= 7*beta*w-32*b
                assert 2*min(rows) >= beta*w
            if w == F:
                assert min(rows) > beta*w-250*b
        if b == B:
            break
        L, u = alpha*b, min(b,F)
        W = max(w for w in f if 9*w <= L)
        must = {w: sum((r//b % 3)*n for r,n in rows.items())
                for w,rows in bank.items()}
        assert all(27*w <= L for w in f if must[w])
        totals['residue2_rounds'] += int(any(r//b % 3 == 2 for rows in bank.values() for r in rows))
        T = sum(w*c for w,c in must.items())
        assert T < min(9*m*L,243*m*F)
        lower = S + (2*T+L-1)//L
        n = lower+(R//(b*b)-lower) % 9
        assert n < 19*m and 0 <= (n-S)*L-2*T < 9*L
        stock = {w:sum((r//(3*b))*c for r,c in bank[w].items()) for w in f if w < u}
        y = sum(w*c for w,c in stock.items()) % u
        target = y
        orders = Counter()
        for w in sorted(stock, reverse=True):
            orders[w] = min(target//w, stock[w])
            target -= w*orders[w]
            if beta*w >= 27*b:
                assert stock[w] >= 2 and orders[w] <= 2
        assert target == 0
        small = 3*y + sum(w*must[w] for w in f if w <= u)
        assert small % (3*u) == 0
        parcels = Counter({w:must[w] for w in f if w > u and must[w]})
        parcels[3*u] += small//(3*u)
        assert sum(w*c for w,c in parcels.items()) == T+3*y
        assert 2*(T+3*y) < n*L
        # Aligned remainders. Column j gets one extra if j < rem.
        splits = sorted({0,n} | {c % n for c in parcels.values()})
        for start, stop in zip(splits, splits[1:]):
            load = sum(w*((c+n-1-start)//n) for w,c in parcels.items())
            assert 4*load < 3*L and (L-load) % (3*u) == 0
            free = L-load
            for w in reversed(list(powers(W))):
                if w < u:
                    break
                count, free = divmod(free, 3*w)
                if w < F:
                    assert count <= 8
                else:
                    assert count < f[F]
                orders[w] += count*(stop-start)
            assert free == 0
        filled = 0
        for w in f:
            bank[w], cost = debit(bank[w], b, orders[w], w >= u, w, beta, F, m)
            filled += w*cost
        assert filled == n*L
        widths[b] = n
        R -= n*b*b
        totals['low_rounds'] += 1
        totals['correction'] += int(y != 0)
        totals['large_mandatory'] += int(any(w>u and must[w] for w in f))
    n = R//(B*B)
    assert m <= n < 81*m and n > 2*p
    carry = 0
    for w in f:
        original = sum((r//B)*c for r,c in bank[w].items())
        x = p*w/F
        assert max(bank[w])//B <= x
        if w == F:
            assert carry+original == n*h
        else:
            if x >= 27:
                assert original > 6*x
                totals['high_merge'] += 1
            else:
                assert max(bank[w])//B <= 26
                totals['low_merge'] += 1
            carry, rem = divmod(carry+original,3)
            assert rem == 0
    widths[B] = n
    assert sum(b*b*c for b,c in widths.items()) == qnorm(d, i)
    assert 9*sum(widths.values()) <= 2*sum(f.values())+9*((S+9)*H+81*m)
    totals['inputs'] += 1
    totals['wide_inputs'] += int(sum(f.values()) > 106*m)
    totals['nonintegral_p'] += int(p.denominator != 1)
    print(f"  d={d} i={i} {pattern}: H={H} old_width/M_floor={sum(f.values())//m}"
          f" new_width/M_floor={sum(widths.values())//m} p_den={p.denominator}")

def explicit_interface(alpha, beta, multiplicities, B):
    """Small synthetic data. Write all cells, then re-read row and column sums."""
    floor_count = 4
    F = 3**(len(multiplicities)-1)
    labels = {w: [(w,j) for j in range(n)]
              for w,n in zip(powers(F),multiplicities)}
    rows = [v for group in labels.values() for v in group]
    old = sum(w*w for w,_ in rows)
    target, rem = divmod(beta*old,alpha)
    assert rem == 0
    balance = {v: beta*v[0] for v in rows}
    matrix = []  # (column value, Counter of actual row labels)
    R = target
    trail = []
    for b in powers(B//3):
        L, u = alpha*b, min(b,F)
        W = max(w for w in labels if 9*w <= L)
        assert R % (b*b) == 0
        assert sum(v[0]*s for v,s in balance.items()) == alpha*R
        assert all(s % b == 0 for s in balance.values())
        P = {v:balance[v]//b for v in rows}
        forced = [v for v in rows for _ in range(P[v]%3)]
        assert all(27*v[0] <= L for v in forced)
        T = sum(v[0] for v in forced)
        n = floor_count+(2*T+L-1)//L
        n += (R//(b*b)-n) % 9
        triple_supply = {v:P[v]//3 for v in rows}
        y = sum(v[0]*triple_supply[v] for v in rows if v[0]<u) % u
        small = [(v[0],(v,)) for v in forced if v[0]<=u]
        packets = [(v[0],(v,)) for v in forced if v[0]>u]
        need = y
        for v in sorted(rows,reverse=True):
            w = v[0]
            if w < u:
                take = min(need//w, triple_supply[v])
                small.extend([(3*w,(v,v,v))]*take)
                triple_supply[v] -= take
                need -= w*take
        assert need == 0
        # In descending order each next weight divides both 3u and the current fill.
        box, weight = (), 0
        for mass, parts in sorted(small,reverse=True):
            assert (3*u-weight) % mass == 0
            weight += mass
            box += parts
            if weight == 3*u:
                packets.append((weight,box))
                box, weight = (), 0
        assert not box and weight == 0
        columns = [Counter() for _ in range(n)]
        ptr = Counter()
        for size, bundle in packets:
            columns[ptr[size] % n].update(bundle)
            ptr[size] += 1
        cycle = Counter()
        for column in columns:
            free = L-sum(v[0]*cnt for v,cnt in column.items())
            assert 0 <= free <= L and free % (3*u) == 0
            for w in reversed(list(powers(W))):
                if w < u:
                    break
                count, free = divmod(free, 3*w)
                for _ in range(count):
                    v = labels[w][cycle[w] % len(labels[w])]
                    cycle[w] += 1
                    assert triple_supply[v] > 0
                    triple_supply[v] -= 1
                    column[v] += 3
            assert free == 0
            for v,cnt in column.items():
                balance[v] -= b*cnt
            matrix.append((b,column))
        for v in rows:
            assert balance[v] == 3*b*triple_supply[v]
        trail.append((b,n,len(forced),sum(v[0]>u for v in forced),y))
        R -= n*b*b
    n, rem = divmod(R,B*B)
    p, h = Fraction(beta*F,B), alpha*B//F
    assert rem == 0 and n > 2*p and h*F == alpha*B
    assert all(s % B == 0 for s in balance.values())
    items = []
    swaps_total = 0
    for w in powers(F):
        x = p*w/F
        originals = {v:balance[v]//B for v in labels[w]}
        # Interleave occurrences. Repeated colors inside objects are retained.
        for j in range(max(originals.values())):
            items.extend((v,) for v in labels[w] if originals[v] > j)
        assert all(sum(v[0] for v in a) == w for a in items)
        r = 3 if w < F else h
        items, swaps = merge(items,r,x,w == F or x >= 27)
        swaps_total += swaps
        assert all(max(Counter(a).values()) <= 26 for a in items)
    assert len(items) == n
    matrix.extend((B,Counter(a)) for a in items)
    paid = Counter()
    for b, column in matrix:
        assert sum(v[0]*cnt for v,cnt in column.items()) == alpha*b
        for v, cnt in column.items():
            assert v in balance and 1 <= cnt <= 26
            paid[v] += cnt*b
    assert all(paid[v] == beta*v[0] for v in rows)
    assert sum(b*b for b,c in matrix) == target
    peak = max(max(c.values()) for b,c in matrix)
    print(f"  alpha={alpha} beta={beta} counts={multiplicities} B={B}"
          f" matrix={len(rows)}x{len(matrix)} max={peak} swaps={swaps_total}"
          f" stages={trail}")

def product_walk(d):
    """Small simple graphs. Check exact signed spectral projections of BOTH endpoints."""
    base = d-1 if d % 2 else d-2
    factors = d-base
    n,edges = toy_graph(base,3) if base else (1,[])
    candidates = set(range(-3*base,3*base+1,6))
    for _ in range(factors):
        edges = edges + [(x+n,y+n) for x,y in edges] + [(x,x+n) for x in range(n)]
        n *= 2
        candidates = {lam+s for lam in candidates for s in (1,-1)}
    adj = [set() for _ in range(n)]
    for a,b in edges:
        assert a != b and b not in adj[a]
        adj[a].add(b)
        adj[b].add(a)
    todo, dist = deque([0]),{0:0}
    while todo:
        a = todo.popleft()
        for b in adj[a]:
            if b not in dist:
                dist[b] = dist[a]+1
                todo.append(b)
    assert len(dist) == n and dist[n-1] == d

    def shift(x, u):
        return [sum(x[b] for b in row)-u*x[a] for a,row in enumerate(adj)]

    source, dest = [Fraction(0)]*n, [Fraction(0)]*n
    signs = {}
    for lam in sorted(candidates):
        v, denom = [1]+[0]*(n-1), 1
        for mu in sorted(candidates-{lam}):
            v = shift(v,mu)
            denom *= lam-mu
        assert not any(shift(v,lam))
        if not any(v):
            continue
        assert (lam-d) % 2 == 0
        signs[lam] = 1 if (lam-d) % 4 == 0 else -1
        for j,entry in enumerate(v):
            z = Fraction(entry,denom)
            source[j] += z
            dest[j] += signs[lam]*z
    assert source == [1]+[0]*(n-1) and dest == [0]*(n-1)+[1]
    # Opposite signs at a gap of two force exp(-2it)=-1 at any transfer time.
    gap = next((v,v+2) for v in signs if signs.get(v+2) == -signs[v])
    print(f"  d={d} vertices={n} edges={len(edges)} dist={dist[n-1]}"
          f" phase={('1','-i','-1','i')[d%4]} opposite_gap2={gap}")


def run():
    print("Full constants, compressed arbitrary inputs. No full graph.")
    print(f"  s={S} K={K} k={S*K} C0={C0} C={2*C0}")
    for c in range(27):
        # All other rows and columns are translates of the zero row/column.
        offsets = set(range(K*c))
        incoming = {(-t) % (K*K) for t in offsets}
        assert len(incoming) == len(offsets) == K*c < K*K
        assert all(t < K*K for t in offsets)
    print("  Cyclic blocks: c=0..26 PASS")
    for d,i in ((4,2), (2*3**34+2,2)):
        adversarial(d,i,"F1")
    for d,i in ((6,3), (8,4), (12,5), (18,9), (24,7), (32,16)):
        for variant in ("low", "high", "zig", "floor"):
            adversarial(d,i,variant)
    assert totals["wide_inputs"] and totals["nonintegral_p"]
    print(dict(totals))
    print("Synthetic interfaces, not full constants. Both matrix equations read back.")
    print("  stages are (b, columns, mandatory tokens, mandatory above u, y)")
    for args in ((18,27,[170],3), (18,81,[18,506],27),
                 (18,243,[16,20,144],27), (81,27,[21,24,54,810],81)):
        explicit_interface(*args)
    print("Small graphs, s=1 and K=3 for positive base, plus K2 factors.")
    for d in range(2,7):
        product_walk(d)
    print("PASS: finite checks only")


if __name__ == "__main__":
    run()
