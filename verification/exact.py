#!/usr/bin/env python3
"""Finite stress tests for the structural proof. No inference from finite to diffuse spaces."""
from itertools import product
from fractions import Fraction
from collections import Counter
from math import prod
import json

if not __debug__:
    raise SystemExit("Run without -O; assertions implement checks.")


def exact_boxes(weights, d):
    """All positive and empty subsets. Compare direct corner tests with a sum-over-subsets transform."""
    q = len(weights)
    cells = list(product(range(q),repeat=d))
    rank = {w:i for i,w in enumerate(cells)}
    den = sum(weights)**d
    mass = [prod(weights[x] for x in w) for w in cells]
    pair = Counter()
    for x,y in product(cells,repeat=2):
        hull = 0
        for bits in product((0,1), repeat=d):
            z = tuple((x[j],y[j])[b] for j,b in enumerate(bits))
            hull |= 1 << rank[z]
        pair[hull] += mass[rank[x]] * mass[rank[y]]
    # Second computation: choose nonempty coordinate supports of size <=2;
    # for a pair of distinct letters, either order produces the same box.
    support = [(1<<i, w*w) for i,w in enumerate(weights)]
    support.extend(((1<<i)|(1<<j),2*weights[i]*weights[j])
                   for i in range(q) for j in range(i))
    zeta = [0]*(1<<len(cells))
    for pattern in product(support, repeat=d):
        mask = sum(1<<i for i,w in enumerate(cells)
                   if all((pattern[j][0]>>x)&1 for j,x in enumerate(w)))
        zeta[mask] += prod(c for _,c in pattern)
    assert Counter({i:n for i,n in enumerate(zeta) if n}) == pair
    for i in range(len(cells)):
        for m in range(1<<len(cells)):
            if (m>>i)&1:
                zeta[m] += zeta[m^(1<<i)]
    for m,num in enumerate(zeta):
        raw = sum(w for i,w in enumerate(mass) if (m>>i)&1)
        assert (num>0) == (raw>0)
        assert num * den**(2**d-2) >= raw**(2**d)
        assert num == sum(c for box,c in pair.items() if (box&m)==box)
    assert zeta[-1] == den**2
    return dict(alphabet=q,dimension=d,subsets=len(zeta),pairs=len(cells)**2)


def sample_coverage(weights=(2,3,5)):
    """All error-set families on a three-point law and all distinct error thresholds."""
    n=len(weights)
    assert n==3
    masses = [sum(w for i,w in enumerate(weights) if e>>i&1) for e in range(1<<n)]
    den=sum(weights)
    laws=[]
    for k in range(1,7):
        v=Counter()
        for w in product(range(n), repeat=k):
            v[sum(1<<i for i in set(w))]+=prod(weights[i] for i in w)
        assert sum(v.values()) == den**k
        laws.append(v)
    trials=0
    products=0
    for family in range(1,1<<(1<<n)):
        errors=[e for e in range(1<<n) if family>>e&1]
        # score on a sample is maximal true error among zero-sample-error choices;
        # if the version space is empty do NOT treat a nonzero ERM as a fit.
        score=[max((masses[e] for e in errors if e&t==0),default=-1) for t in range(1<<n)]
        for a in sorted(set(masses)):
            B=[e for e in errors if masses[e]>=a]
            nums=[sum(c for w,c in v.items() if score[w]>=a) for v in laws]
            for k,v in enumerate(laws,1):
                alternative=sum(c for w,c in v.items() if any(w&e==0 for e in B))
                assert alternative==nums[k-1]
                if family&1:
                    actual=sum(c*score[w] for w,c in v.items())
                    assert a*alternative <= actual <= a*den**k + den*alternative
            for m in range(1,6):
                for b in range(1,7-m):
                    assert nums[m+b-1] <= nums[m-1]*nums[b-1]
                    products+=1
            trials+=1
    return dict(classes=255,threshold_cases=trials,block_inequalities=products)


def cylinders(depth=3):
    """All nonempty occupied masks and all transversals one level deeper."""
    m=1<<depth
    trials = 0
    for s in range(1,1<<m):
        occupied = tuple(j for j in range(m) if s>>j&1)
        for bits in product((0,1),repeat=m):
            row = tuple(2*j+bits[j] for j in range(m))
            # A single finite-exception concept depends on its anchors only.
            anchors = frozenset(row[j] for j in occupied)
            assert all((x in anchors) == bool(s>>j&1) for j,x in enumerate(row))
            assert all(x not in anchors for x in range(2*m) if not (s>>(x//2)&1))
            assert Fraction(2*m-len(anchors),2*m) >= 1-Fraction(len(occupied),m)
            trials+=1
    return dict(depth=depth,transversals_with_anchors=trials)


def tensor():
    """Finite tests force simultaneous tensor hits; check every outsider event in a 3x3 product."""
    weights=(1,2,4)
    den=sum(weights)
    tests=[s for s in range(1,8)]
    ok=0
    for event in range(1,1<<9):
        ab=[(x,y) for x,y in product(range(3),repeat=2) if event>>(3*x+y)&1]
        base=sum(weights[x]*weights[y] for x,y in ab)
        for mins in product((1,2,3),repeat=3):
            nu=tuple(Fraction(i,4)*w for i,w in zip(mins,weights))
            c=min(Fraction(sum(nu[i] for i in range(3) if s>>i&1),
                           sum(weights[i] for i in range(3) if s>>i&1)) for s in tests)
            assert sum(nu[x]*nu[y] for x,y in ab)>=base*c*c>0
            assert sum(nu) <= den
            ok+=1
    return dict(positive_outsider_relations=511,dominated_tensor_cases=ok)


def tilted_selectors():
    """Tilting and score minimization; all samples, including positive empirical loss."""
    weights=(1,2,4)
    den=sum(weights)
    mu=lambda e:sum(w for i,w in enumerate(weights) if e>>i&1)
    risks=[mu(e) for e in range(8)]
    tilts=0
    for e,f in product(range(8), repeat=2):
        P=tuple(Fraction(w*(1+((e>>i)&1)),den+risks[e]) for i,w in enumerate(weights))
        assert sum(P)==1 and min(P)>0
        q=sum(P[i] for i in range(3) if f>>i&1)
        assert (1+Fraction(risks[e],den))*q == Fraction(risks[f]+mu(e&f),den)
        for num in range(8):
            t=Fraction(num,den)
            assert (t<Fraction(mu(e&f),den)) == (
              t+Fraction(risks[f],den) < (1+Fraction(risks[e],den))*q)
            tilts+=1
    cases=inconsistent=attainable=0
    for k in range(4):
        for w in product(range(3),repeat=k):
            losses=[sum(1 for j in w if e>>j&1) for e in range(8)]
            for family in range(1,256):
                errors=[e for e in range(8) if family>>e&1]
                best=min(losses[e] for e in errors)
                opts=[e for e in errors if losses[e]==best]
                for r in range(den):
                    f=min(errors,key=lambda e:2*losses[e]+int(risks[e]<=r))
                    assert f in opts
                    assert (risks[f]>r)==any(risks[e]>r for e in opts)
                    good=any(risks[e]>r and not losses[e] for e in errors)
                    if good: assert losses[f]==0 and risks[f]>r
                    cases+=1;inconsistent+=int(best>0);attainable+=int(good)
    return dict(tilt_comparisons=tilts,lexicographic_cases=cases,
                inconsistent_inputs=inconsistent,feasible_high_fits=attainable)


if __name__=='__main__':
    print(json.dumps(dict(boxes=[exact_boxes((1,1),4),exact_boxes((1,2,4),2)],
                          blocks=sample_coverage(),cylinders=cylinders(),tensor=tensor(),
                          selectors=tilted_selectors()),
                     indent=2,sort_keys=True))
