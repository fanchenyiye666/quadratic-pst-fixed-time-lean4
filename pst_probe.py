"""Budget-level tests for a ternary adaptation of Cançado--Coutinho--Spier,
Hexagon 2612.02692v1, Sections 3 and 4. Python 3.9+, standard library.
These tests do not materialize the graph, perform the final conflict swaps,
certify the general lemma, or test first arrival. Run without python -O.
"""
from collections import Counter
from itertools import product
from math import comb

if not __debug__:
    raise RuntimeError("Run without -O: tests use assertions.")
S = C = 3**12
K = 27
stats = Counter()

def power3(x):
    assert x >= 1
    a = 1
    while a*3 <= x:
        a *= 3
    return a

def coins(c, u):
    """Choose coins totaling sum(c[w]*w) mod u by descending denomination."""
    rem = sum(w*n for w,n in c.items()) % u
    picked = {}
    for w in sorted(c, reverse=True):
        picked[w] = min(c[w], rem//w)
        rem -= picked[w]*w
    assert rem == 0
    return picked

def spend(counts, groups, even):
    """Counts of rows keyed by P. Use P mod 3 and the assigned triples.
    even=True means distribute triples as evenly as possible (cyclic rule).
    False means take triples greedily from the rows with small weights.
    """
    q,r = divmod(groups,sum(counts.values())) if even else (0,groups)
    new = Counter()
    for p,n in counts.items():
        if even:
            take = min(r,n)
            assert p//3 >= q + int(take>0)
            if take:
                new[p//3-q-1] += take
            if n>take:
                new[p//3-q] += n-take
            r -= take
        else:
            t = p//3
            if t==0:
                new[0] += n
                continue
            filled = min(n,r//t)
            r -= filled*t
            if filled:
                new[0] += filled
            n -= filled
            if n and r:
                new[t-r] += 1
                n -= 1
                r = 0
            if n:
                new[t] += n
    assert not r and min(new)>=0 and sum(new.values())==sum(counts.values())
    return new

def step(d,i,f,stats):
    M = d*S*S
    a, beta = 9*i, (S*S//9)*(d+1-i)
    assert a*beta==S*S*i*(d+1-i)
    F = max(f)
    Q = sum(w*w*n for w,n in f.items())
    R = goal = 81*(S//9)**(2*i)*comb(d,i)
    assert a*R==beta*Q
    B = 1
    while 81*M*B**2<=R:
        B *= 3
    assert 9*M*B**2<=R<81*M*B**2 and B>F and B%F==0
    h = a*B//F
    assert S<=9*h and S*h<=9*M and S*B<=9*beta*F and S*beta*F<=9*M*B
    pool = {w:Counter({beta*w:n}) for w,n in f.items()}
    b,g = 1,{}
    while b<B:
        stats['stages']+=1
        assert R%(b*b)==0
        assert b*sum(w*p*n for w,rows in pool.items() for p,n in rows.items())==a*R
        L,u = a*b,min(b,F)
        D = min(F,power3(L//9))
        must = {w:sum((p%3)*n for p,n in rows.items()) for w,rows in pool.items()}
        assert all(27*w<=L for w in pool if must[w])
        T = sum(w*n for w,n in must.items())
        m = C+(2*T+L-1)//L
        m += (R//(b*b)-m)%9
        assert C<=m<19*M
        if T: stats['nonzero_mandatory']+=1
        if any(p%3==2 for rows in pool.values() for p in rows): stats['residue_two']+=1
        c = {w:sum(p//3*n for p,n in rows.items()) for w,rows in pool.items() if w<u}
        qty = coins(c,u)
        y = sum(w*n for w,n in qty.items())
        if y: stats['nonzero_correction']+=1
        small = 3*y+sum(w*n for w,n in must.items() if w<=u)
        assert small%(3*u)==0 and 2*(T+3*y)<m*L
        packets = Counter({3*u:small//(3*u)})
        for w in pool:
            if w>u and must[w]:
                packets[w]+=must[w]
        # Distribute each packet size cyclically among m boxes (compressed).
        # For each size the first r boxes each get one additional packet.
        breaks = Counter()
        free = L
        for weight,n in packets.items():
            q,r = divmod(n,m)
            free -= weight*(q+int(r>0))
            if r: breaks[r]+=weight
        breaks[m] = 0
        prev = 0
        for j,delta in sorted(breaks.items()):
            assert free>=0 and free%(3*u)==0
            rem,w = free,D
            while w>=u:
                count,rem = divmod(rem,3*w)
                if w<F: assert count<=8
                else: assert count<f[F]
                qty[w]=qty.get(w,0)+(j-prev)*count
                w//=3
            assert rem==0
            free+=delta
            prev=j
        assert T+3*sum(w*n for w,n in qty.items())==m*L
        for w,rows in pool.items():
            if w<u and beta*w>=27*b:
                assert qty[w]<=2
            pool[w]=spend(rows,qty.get(w,0),w>=u)
        R -= m*b*b
        g[b]=m
        b*=3
    n,rem = divmod(R,B*B)
    assert rem==0 and M<=n<81*M and n*B>2*beta*F
    assert sum(w*p*j for w,rows in pool.items() for p,j in rows.items())==n*h*F
    bundles=0
    for w,rows in sorted(pool.items()):
        assert max(rows)*B<=beta*w
        original=sum(p*j for p,j in rows.items())
        if w<F:
            if beta*w>=27*B:
                assert 2*min(rows)*B>=beta*w and original*B>6*beta*w
                stats['large_conflict_checks']+=1
            else:
                assert max(rows)<=26
                stats['small_conflict_checks']+=1
            bundles,rem=divmod(bundles+original,3)
            assert rem==0
        else:
            assert bundles+original==n*h
    g[B]=n
    assert sum(w*w*j for w,j in g.items())==goal
    assert 9*sum(g.values())<=2*sum(f.values())+9*((C+9)*(len(g)-1)+81*M)
    assert sum(g.values())<=106*M and len(g)-1<=12*d
    stats['interfaces']+=1
    return g

if __name__=='__main__':
    assert (K*S)%2==1 and K*S==3**15
    for a in product(range(5),repeat=5):
        coins(dict(zip((1,3,9,27,81),a)),243)
        stats['coin_tests']+=1
    for d in (2,4,6,8,10,12,14,16,18,20,24,32):
        layer={1:d*S*S}
        for i in range(2,d//2+1):
            layer=step(d,i,layer,stats)
        print(f"d={d:2d} peak weight exponent at middle={len(layer)-1:3d}, middle width={sum(layer.values())}")
    print(dict(stats))
    print('PASS: sampled integer budgets only. No full graph or universal proof.')
