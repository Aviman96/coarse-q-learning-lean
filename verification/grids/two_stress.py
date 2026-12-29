"""Finite rational checks of the reductions and support conventions of December C.6."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product


def shares(u, v, p, weights, a, b):
    """Compare raw incidence sums to the shared formula at arbitrary scores."""
    q = 1 - p
    common = u & v
    x = sum(weights[i] for i in common)
    c = sum(weights[i] for i in u - v)
    d = sum(weights[i] for i in v - u)
    assert c + x > 0 and d + x > 0
    H = p / (x + c) + q / (x + d)
    Q = p * (x + d) / (x + p*d + q*c)
    assert 0 < Q < 1 and Q == p / (x + c) / H
    assert 1 - Q == q / (x + d) / H
    assert (Q > p) == (d > c) and (Q == p) == (d == c)
    if common:
        y = x + F(1, 21)
        R = p * (y + d) / (y + p*d + q*c)
        assert R - Q == p*q*(c-d)*(y-x) / ((x + p*d + q*c) * (y + p*d + q*c))
    z = {}
    for i in u | v:
        raw = []
        for menu, mass, mean in ((u, p, a[i] + b[i]), (v, q, a[i])):
            if i in menu:
                rate = mass * weights[i] / sum(weights[j] for j in menu)
                raw.append((rate, mean))
        lam = sum(rate for rate, _ in raw)
        g = sum(rate * mean for rate, mean in raw) / lam
        if i in common:
            assert lam == weights[i] * H
            assert raw[0][0] / lam == Q
            assert g == a[i] + b[i]*Q
        else:
            assert g == (a[i] + b[i] if i in u else a[i])
        z[i] = (lam, g)
    assert sum(rate for rate, _ in z.values()) == 1
    return z


def all_pairs():
    seen = defaultdict(int)
    count = 0
    for n in range(2, 7):
        a = [F(i-4, i+1) for i in range(n)]
        b = [F((-1)**i * (1 if i % 3 != 2 else 0), i+2) for i in range(n)]
        for inclusion in product((1, 2, 3), repeat=n):
            u = {i for i in range(n) if inclusion[i] & 1}
            v = {i for i in range(n) if inclusion[i] & 2}
            if not u or not v or u == v:
                continue
            key = ('disjoint' if not u & v else 'nested' if u < v or v < u else 'other')
            seen[key] += 1
            for p in (F(1, 2), F(2, 3), F(1, 1000003)):
                # Unit weights model β=0. Other weights model v_i = log(weight_i) at β=1.
                for wt in ([F(1)] * n, [F(2)**(i-3) for i in range(n)]):
                    direct = shares(u, v, p, wt, a, b)
                    reverse = shares(v, u, 1-p, wt, [x+y for x, y in zip(a, b)], [-x for x in b])
                    assert direct == reverse
                    count += 1
    print('Ordered distinct covering menu pairs by overlap', dict(seen))
    print(count, 'weighted inputs checked in both orders, including β = 0 and tiny mass')


def examples():
    # Opposite differences on two shared labels, one outside label.
    u, v = {0, 1, 2}, {0, 1}
    p = F(2, 3)
    a, b = [-1, -3, 0], [4, -1, 0]
    x = shares(u, v, p, [1, 2, 1], a, b)
    y = shares(u, v, p, [1, 2, 2], a, b)
    assert x[0] == (F(5, 18), F(7, 5)) and x[1] == (F(5, 9), F(-18, 5))
    assert y[0][1] == -1 + 4*F(6, 11) and y[1][1] == -3 - F(6, 11)
    assert all(x[i][1] != y[i][1] for i in u & v)
    assert x[2][1] == y[2][1] == 0
    # Unequal cardinalities can yield identical outside sums despite distinct menus.
    u, v = {0, 1, 2}, {0, 1, 3, 4}
    a, b = [0, -1, 2, 1, 1], [1, -2, 0, 0, 0]
    for s, t in product(range(1, 5), repeat=2):
        z = shares(u, v, p, [s, t, 4, 2, 2], a, b)
        assert z[0][1] == p and z[1][1] == -1 - 2*p
    print('Off-slice changes and equal outside sums with unequal menu cardinalities passed')


def physical():
    # A and B have multiple representatives. D occurs only in a null menu.
    labels = ['A', 'B', 'C', 'A', 'B', 'D']
    means = [3, -4, 0, -1, -3, 999]
    rows = [((0, 1, 2), F(1, 6)), ((0, 1, 2, 3), F(1, 3)),
            ((3, 4), F(1, 3)), ((1, 3, 4), F(1, 6)), ((5,), F(0))]
    totals = defaultdict(F)
    weighted = defaultdict(F)
    for menu, p in rows:
        if p == 0:
            continue
        key = ''.join(sorted({labels[i] for i in menu}))
        totals[key] += p
        for label in key:
            # One admissible deterministic implementation, with a zero weight when duplicated.
            rep = next(i for i in menu if labels[i] == label and
                       (len(menu) == 2 or i in ({0, 1, 2} if 'C' in key else {3, 4})))
            weighted[key, label] += p * means[rep]
    assert totals == {'ABC': F(1, 2), 'AB': F(1, 2)}
    assert {k: m / totals[k[0]] for k, m in weighted.items()} == {
        ('ABC', 'A'): 3, ('ABC', 'B'): -4, ('ABC', 'C'): 0,
        ('AB', 'A'): -1, ('AB', 'B'): -3}
    assert len({labels[i] for menu, p in rows if p > 0 for i in menu}) == 3
    print('Four positive physical menus reduce to two class menus, one null menu ignored')
    # At β=8 and parameter z, A = -1+4z, B = -3-z, C = 0.
    # Shared sum S=exp(8A)+exp(8B), Q=S/(1+2S).
    # At z=1/8, S<2 exp(-4)<1/8 since exp(1)>2.
    # At z=1/4, S>1. Positivity and the strict upper bound 1/2 handle the ends.
    assert 2*F(1, 2)**4 == F(1, 8)
    assert F(1, 1+2) > F(1, 4)
    print('Mixed payoff differences with three sign changes at z = 0, 1/8, 1/4, 1/2')


all_pairs()
examples()
physical()
