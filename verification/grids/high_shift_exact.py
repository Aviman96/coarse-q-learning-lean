"""Finite rational checks of thresholds and the choice of equilibrium policy."""

from fractions import Fraction as F
from itertools import combinations, product


def subsets(s):
    return [frozenset(a) for k in range(1, len(s) + 1) for a in combinations(s, k)]


def menu_law(rows, weights):
    assert len(set(rows)) == len(rows) == len(weights)
    assert min(weights) > 0
    return {frozenset(row): F(w, sum(weights)) for row, w in zip(rows, weights)}


def cutoffs(p, payoff):
    classes = sorted(set.union(*map(set, p)))
    q = {s: p[frozenset(s)] for s in classes}
    anchor = {s: payoff(s, frozenset(s)) for s in classes}
    assert set(q) == set(anchor) and sum(p.values()) == 1
    cov = []
    for s in classes:
        comp = [payoff(s, w) for w in p if s in w and len(w) > 1]
        alpha = q[s] / sum(p[w] for w in p if s in w)
        assert comp and 0 < alpha < 1
        cov.append((max(comp) - (1 - alpha) * min(comp)) / alpha - anchor[s])
    best = {w: max(payoff(s, w) for s in w) for w in p}
    U = sum(p[w] * best[w] for w in p)
    mix = (U - min(anchor.values())) / (1 - sum(q.values()))
    competitive = min(p[w] for w in p if len(w) > 1)
    old = (max(best.values()) - min(anchor.values())) * (1 + max(q.values()) / competitive)
    return max(cov), mix, max(0, *cov, mix), max(0, *cov, old)


def check_group_laws():
    # Exhaust all 3-class, full-support, inclusion-monotone positive integer
    # weight tables on {1,2,3}, without imposing equal singleton weights.
    s = 'ABC'
    groups = subsets(s)
    checked = positive_c = equal_q = 0
    for weights in product((1, 2, 3), repeat=len(groups)):
        p = menu_law(groups, weights)
        if any(p[a] > p[b] for a in p for b in p if a < b):
            continue
        checked += 1
        q = {i: p[frozenset(i)] for i in s}
        Q = sum(q.values())
        lo, hi = min(q.values()), max(q.values())
        c = lo**2 - (hi - lo)
        positive_c += int(c > 0)
        equal_q += int(lo == hi)
        r = {}
        for a in groups:
            m = sum(prob for w, prob in p.items() if w <= a)
            r[a] = sum(q[i] for i in a) / m
            h = len(s) - len(a)
            outside = sum(q[i] for i in s if i not in a)
            assert 1 - m >= h*m + outside
            assert r[a] - Q >= h*c
        gap = min(x-min(r.values()) for x in r.values() if x > min(r.values()))
        if c > 0:
            assert gap >= c
            assert all(x > Q for a, x in r.items() if len(a) < len(s))
    assert checked > 0 and positive_c > 0 and equal_q > 0
    print(f"Monotone three-class laws {checked}, positive margin {positive_c}, equal masses {equal_q}")


def check_selected_vs_arbitrary():
    # All unshifted payoffs vanish. Every shifted balance holds exactly,
    # even with deterministic pair choices. The selected profile is fully
    # mixed by symmetry, so any universal all-VE positivity test must fail.
    s = 'ABC'
    groups = subsets(s)
    p = menu_law(groups, [1] * 7)
    assert cutoffs(p, lambda i, w: 0) == (0, 0, 0, 0)
    winners = {frozenset(w): w[0] for w in ('AB', 'BC', 'CA')}
    for z in [F(1, 41), F(27, 4)]:
        v = 3*z/7
        def prob(i, w):
            if i not in w:
                return F(0)
            if len(w) == 2:
                return F(winners[w] == i)
            return F(1, len(w))
        for w in groups:
            assert sum(prob(i, w) for i in s) == 1
        for i in s:
            d = sum(p[w]*prob(i, w) for w in groups)
            assert d == F(1, 3) and d*v == z*p[frozenset(i)]
        assert prob('B', frozenset('AB')) == 0
    print("Cyclic VE on uniform full support has a zero pair entry at both positive shifts")


def main():
    # With one binary competitive row, z=2 meets the new threshold alone.
    p = menu_law(['A', 'B', 'AB'], [1, 6, 3])
    x = cutoffs(p, lambda s, w: int(s == 'A'))
    assert x == (0, F(4, 3), F(4, 3), 3) and x[2] < 2 < x[3]
    print("Asymmetric binary example has December cutoff 4/3 and November cutoff 3")
    # Three tied valuations at z=3 cannot justify a positive C probability.
    p = menu_law(['A', 'B', 'C', 'ABC'], [1]*4)
    x = cutoffs(p, lambda s, w: int(s != 'C'))
    assert x == (0, 3, 3, 2)
    assert (F(1, 4) + F(1, 8))*3 == F(4, 4) + F(1, 8)
    assert F(1, 4)*3 == F(3, 4)
    print("Four-menu equality example reverses cutoff ordering, 3 versus 2")
    # No off-menu zero may affect U or the payoff extrema here.
    p = menu_law(['A', 'B', 'AB'], [1, 1, 1])
    x = cutoffs(p, lambda s, w: -3 if len(w) > 1 else -1)
    assert x[:3] == (-2, -2, 0)
    print("All-negative case gives raw cutoffs -2 and -2, truncated to 0")
    # A and C never meet, yet the graph is connected via B.
    p = menu_law(['A', 'B', 'C', 'AB', 'BC'], [1, 1, 1, 1, 1])
    x = cutoffs(p, lambda s, w: (4 if 'A' in w else -2)
                if len(w) > 1 and s == 'B' else 0)
    assert x[:3] == (16, 2, 16)
    print("Incomplete connected graph with signed competitive variation gives cutoffs 16 and 2")
    p = menu_law(subsets("ABC"), [10, 10, 11, 11, 11, 11, 11])
    q = {s: p[frozenset(s)] for s in "ABC"}
    c = min(q.values())**2 - (max(q.values()) - min(q.values()))
    assert c == F(1,225)
    for a in subsets("ABC"):
        m = sum(prob for w, prob in p.items() if w <= a)
        r = sum(q[i] for i in a)/m
        assert r - sum(q.values()) >= (3-len(a))*c
    print("Unequal singleton probabilities give a positive margin 1/225 in an additional table")
    check_selected_vs_arbitrary()
    check_group_laws()


if __name__ == "__main__":
    main()
