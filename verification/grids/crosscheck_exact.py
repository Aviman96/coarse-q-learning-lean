"""Exact finite stress tests. No numerical threshold is used as a proof."""
from collections import Counter
from fractions import Fraction as Q
import itertools as it


def mean(v):
    return sum(v) / len(v)


def classify(mu, rule, outside, competitor):
    total = sum(rule)
    if total == 0 or total == len(rule):
        return tuple(Q(0) for _ in rule)
    a = sum(x*y for x,y in zip(mu,rule)) / total
    if a <= competitor:
        scale = Q(0) if a < outside else Q(1,2) if a == outside else Q(1)
        return tuple(x*scale for x in rule)
    excess = (a - competitor) * total
    q = excess / (excess + len(mu)*(competitor-mean(mu)))
    return tuple(q+(1-q)*x for x in rule)


def competitor_face():
    count = Counter()
    seen = set()
    for mu in it.product(map(Q,[-6,-4,-1,0,1,2,3,4]),repeat=3):
        if not (mean(mu)<0<max(mu)):
            continue
        for d in it.product([Q(n,4) for n in range(5)],repeat=3):
            if sum((x-1)*y for x,y in zip(mu,d)) != 0:
                continue
            q = min(d)
            assert q < 1
            tau = tuple((x-q)/(1-q) for x in d)
            assert all(0 <= z <= 1 for z in tau)
            assert classify(mu,tau,Q(0),Q(1)) == d
            m = (mean(d)-q)/(1-q)
            assert mean(tau) == m
            kind = 'zero' if not max(d) else 'positive-minimum' if q else 'zero-minimum'
            for rho in {Q(0),m,Q(1),m/2,Q(1,3)}:
                condition = all(sum(d)-(3-3*rho)*x <= 3*rho for x in d)
                assert condition == (m<=rho)
                if condition:
                    count[kind] += 1
                    seen.add('zero-cap' if not rho else 'full-cap' if rho==1 else 'interior-cap')
                    if rho == 0:
                        assert tau == d == (Q(0),)*3
                    if rho == m and m > 0:
                        seen.add('binding')
                else:
                    count['under-capacity'] += 1
    assert len(count)==4 and len(seen)==4
    print('G.9 exact checks', sorted(count.items()), sorted(seen))


def invalid_extension():
    mu = (Q(1),Q(-2))
    d = (Q(1,3),Q(1,6))
    rho = Q(1,4)
    assert mean(d)==rho and sum(x*y for x,y in zip(mu,d))==0
    for eps in (Q(1,3),Q(1,16),Q(1,10**18)):
        candidate = ((1-eps)*d[0]+eps, (1-eps)*d[1])
        assert mean(candidate)>rho and classify(mu, candidate, Q(0), Q(2))==candidate
    print('G.9 direct boundary retained. The G.14 uncapped perturbation exceeds the cap.')


def dual_eval():
    # The moment fiber of the half rule has direction (13,-16,3).
    # Constraints at zero and infinity have opposite signs in this direction.
    x = (Q(3),Q(3,2),Q(-5))
    center = (Q(1,2),)*3
    for i in range(-10,11):
        t = Q(i,320)
        tau = tuple(c+t*z for c,z in zip(center,(13,-16,3)))
        assert all(Q(0)<=p<=Q(1) for p in tau)
        assert mean(tau) == Q(1,2) and sum(a*b for a,b in zip(x,tau))/3 == Q(-1,12)
        coarse = classify(x,tau,Q(1),Q(2))
        assert not any(coarse)
        inc0 = (2*tau[0]+tau[1]-Q(3,2))/18
        incInf = (tau[1]-Q(1,2))/4
        assert inc0 == 5*t/9 and incInf == -4*t
        assert (inc0 >= 0 and incInf >= 0) == (t==0)
    print('G.12 mixed fixed-moment control. Profit changes are 5t/9 and -4t.')


def low():
    # β=15 log 2 gives exact t, U, V at c=3/5. Distinguish the two cases.
    t = U = 2**9
    low, high = (Q(t+v,2*t+U+v) for v in (2**6,2**10))
    assert (low,high) == (Q(9,25),Q(3,5))
    assert (Q(3,5)+Q(2,5))/2 == Q(1,2)
    assert (1+Q(2,5))/2 == Q(7,10)
    print('F.12 at c=3/5, β=15 log 2. Low target',low,'and high target',high)


if __name__ == '__main__':
    competitor_face()
    invalid_extension()
    dual_eval()
    low()
