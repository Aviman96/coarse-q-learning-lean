"""Original G.2 purchases and G.17 comparisons in exact rational arithmetic."""
from fractions import Fraction as F
from itertools import product

def physical(mu, outside, competitor, p, c):
    s=sum(p); freq=s/3
    mean=sum(mu)/3
    if s in [0,3]: a=b=F(0)
    else:
        score=sum(x*y for x,y in zip(mu,p))/s
        if score < outside: a=b=F(0)
        elif score == outside: a,b=F(1,2),F(0)
        elif score <= competitor: a,b=F(1),F(0)
        else:
            h=sum((u-competitor)*x for u,x in zip(mu,p))
            a,b=F(1),h/(3*(competitor-mean)+h)
    sales=[x*a+(1-x)*b for x in p]
    return (sum(sales)/3-c*freq, sum(u*d for u,d in zip(mu,sales))/3+competitor*(1-freq)*(1-b)+outside*freq*(1-a),sales)

for mu,outside,competitor,expected_q in [((5,2,-4),F(3,2),4,F(1,10)),((5,3,-7),2,4,F(1,12))]:
    mu=tuple(map(F,mu));q=(mu[0]-competitor)/(2*competitor-mu[1]-mu[2]); upper=(1-q)*(1+2*q)
    assert q==expected_q and 0<q<F(1,2)
    high=(F(1),F(0),F(0));pair=(F(1),F(1),F(0))
    policies=list(product([F(x,6) for x in range(7)], repeat=3))
    for c in [F(1),(1+upper)/2,upper]:
        n,w,d=physical(mu,outside,competitor,high,c)
        assert (n,w,d)==((1+2*q-c)/3,competitor,[1,q,q]);assert n>0
        assert all(physical(mu,outside,competitor,p,c)[0]<n for p in policies if p!=high)
    for delta in [F(1,10),F(1,10**5)]:
        c=upper+delta; n=physical(mu,outside,competitor,high,c)[0]
        x=1-delta/(2*c*q)
        assert 0 < x < 1 and physical(mu,outside,competitor,(x,F(0),F(0)),c)[0]>n
    best=physical(mu,outside,competitor,pair,0)[0]
    assert all(physical(mu,outside,competitor,p,0)[0]<best for p in product([F(0),F(1)],repeat=3) if p!=pair)
    print('q =',q,'upper =',upper,'strict endpoint controls passed for all',len(policies),'grid rules and exact positive above-cutoff deviation.')
