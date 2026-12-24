#!/usr/bin/env python3
"""Independent finite mathematical checks, NOT execution of Lean proofs."""
from itertools import product, combinations
from collections import Counter

def sign(x): return (-1)**x.bit_count()
def trade(g,n,k):
    for m in range(1<<n):
        if m.bit_count()<k and sum(v*sign(x&m) for x,v in g.items()): return False
    return True

def span(points):
    s={0}
    for p in points: s |= {x^p for x in s}
    return s

count=0; checked=Counter()
for n in range(4):
    N=1<<n
    for vs in product(range(-2,3),repeat=N):
        count+=1
        if not any(vs) or sum(vs): continue
        v=sum(map(abs,vs))//2
        g={x:y for x,y in enumerate(vs) if y}
        for k in range(1,n+1):
            if v>=2**k or not trade(g,n,k): continue
            assert v in {2**k-2**j for j in range(k)}, (n,k,g,v)
            checked[n,k,v]+=1
            if v==2**(k-1):
                assert all(abs(y)==1 for y in g.values())
                x0=next(iter(g)); s={x^x0 for x in g}
                assert len(s)==2**k and span(s)==s
print('Bounded enumeration n=0..3, entries -2..2:',count,'functions;',sum(checked.values()),'nonzero trade/strength pairs below threshold')
print('Observed (n,k,V):',sorted(checked.items()))
count=0
for k in range(1,7):
    for j in range(k):
        n=2*k-j; A=(1<<k)-1; B=((1<<k)-1)<<(k-j)
        g={}
        for x in range(1<<n):
            v=sign(x)*(int(x&A==x)-int(x&B==x))
            if v:g[x]=v
        assert trade(g,n,k) and sum(map(abs,g.values()))==2*(2**k-2**j)
        # Constant-weight antipodal lift; verify all low-order Walsh sums by substitution.
        full=(1<<n)-1
        lift={x|((x^full)<<n):v for x,v in g.items()}
        assert all(x.bit_count()==n for x in lift)
        for q in range(k):
            for cs in combinations(range(2*n),q):
                m=0
                for c in cs:m^=1<<(c%n)
                assert m.bit_count()<k
        assert sum(map(abs,lift.values()))==sum(map(abs,g.values()))
        count+=1
print('Reachability constructions and constant-weight lifts, k=1..6:',count)
count=0
for n in range(6):
    for x in range(1<<n):
        for y in range(1<<n):
            assert sum(sign(m&x)*sign(m&y) for m in range(1<<n)) == ((1<<n) if x==y else 0)
            count+=1
print('Walsh dual orthogonality pairs, n=0..5:',count)
count=0
for n in range(4):
    N=1<<n
    for f in product(range(2),repeat=N):
        a=[sum(f[x] for x in range(N) if x&s==x)%2 for s in range(N)]
        assert all(sum(a[s] for s in range(N) if s&x==s)%2==f[x] for x in range(N))
        if any(a):
            d=max(s.bit_count() for s in range(N) if a[s]); assert sum(f)>=2**(n-d)
        count+=1
print('ANF inversion and nonzero weight lower bound, n=0..3:',count,'Boolean functions')
count=0
for k in range(4,9):
    n=k+2
    for nu in range(3,n//2+1):
        W={x for x in range(1<<n) if sum(((x>>(2*i))&1)*((x>>(2*i+1))&1) for i in range(nu))%2}
        H={u for u in range(1<<n) if all(x^u in W for x in W)}
        assert len(W)==2**(k+1)-2**(k+1-nu)
        assert H=={u for u in range(1<<n) if u%(1<<(2*nu))==0}
        count+=1
print('Canonical quadratic type B: weights and period groups:',count,'parameter pairs, k=4..8')
print('All finite checks passed. Not a Lean compilation, not a general proof.')
