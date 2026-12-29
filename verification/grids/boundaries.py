"""Finite exact controls for the December comparison. No numerical limits."""
from fractions import Fraction as F
from itertools import combinations, product


def shares(menu, weights):
    total = sum(weights[s] for s in menu)
    return {s: weights[s] / total for s in menu}


def estimate(menus, weights, s):
    terms = [(p * shares(menu, weights)[s], row[s])
             for menu, p, row in menus if s in menu]
    return sum(w * val for w, val in terms) / sum(w for w, _ in terms)


def high_cutoffs(menus):
    labels = sorted(set().union(*(set(m) for m, _, _ in menus)))
    singleton = {m: (p, row[m]) for m, p, row in menus if len(m) == 1}
    assert sorted(singleton) == labels
    assert sum(p for _, p, _ in menus) == 1
    assert all(p > 0 and set(row) == set(m) for m, p, row in menus)
    q = sum(p for p, _ in singleton.values())
    top = sum(p * max(row.values()) for _, p, row in menus)
    low = min(a for _, a in singleton.values())
    qmax = max(p for p, _ in singleton.values())
    pmin = min(p for m, p, _ in menus if len(m) > 1)
    old = (max(max(row.values()) for _, _, row in menus) - low) * (1 + qmax / pmin)
    mix = (top - low) / (1 - q)

    def cov(s):
        alpha = singleton[s][0] / sum(p for m, p, _ in menus if s in m)
        payoff = [row[s] for m, _, row in menus if len(m) > 1 and s in m]
        return (max(payoff) - (1 - alpha) * min(payoff)) / alpha - singleton[s][1]

    return max(map(cov, labels)), old, mix


# Calendar versus active counts, with a large inactive prior, signed rewards,
# nonintegral counts, skipped visits and successive visits to one label.
prior = {'A': F(1, 3), 'B': F(5, 2), 'C': F(1000)}
value = {'A': F(-1), 'B': F(2), 'C': F(9)}
num = {s: prior[s] * v for s, v in value.items()}
count = prior.copy()
active = 'AB'
total = sum(prior[s] for s in active)
for k, (choice, reward) in enumerate(zip('BAABA', [-20, 2, 13, -2, 100])):
    dt = 1 / (total + k + 1)
    for s in active:
        prev = count[s] / (total + k)
        statistic = prev * value[s]
        chosen = int(s == choice)
        gain = 1 / (count[s] + 1)
        assert (chosen * gain)**2 == chosen * gain**2
        value[s] += chosen * gain * (reward - value[s])
        count[s] += chosen
        num[s] += chosen * reward
        new = count[s] / (total + k + 1)
        assert value[s] == num[s] / count[s]
        assert new - prev == dt * (chosen - prev)
        assert new * value[s] - statistic == dt * (chosen * reward - statistic)
    assert sum(count[s] for s in active) == total + k + 1
assert count['C'] == 1000 and value['C'] == 9
print('Retained clock, gain, sufficient statistics and signed reward controls passed.')

# Strictness and pinning. Weights proportional to 2^(10 k v)
# encode sensitivity 10 k log 2 at scores (3/5,3/5,1/2). Perturb A and B
# by ±1/(10 k). The limiting ratio of the two C logits is then 1/4.
pair = [('AC', F(1, 2), {'A': F(3, 5), 'C': 1}),
        ('BC', F(1, 2), {'B': F(3, 5), 'C': 0})]
for k in (0, 1, 10, 100):
    w = dict(A=F(2)**k, B=F(2)**k, C=F(1))
    assert tuple(estimate(pair, w, s) for s in 'ABC') == (F(3, 5), F(3, 5), F(1, 2))
    if k > 1:
        w.update(A=2*w['A'], B=w['B']/2)
        assert estimate(pair, w, 'C') == F(2 + 2**k, 4 + 5*2**k)
        assert estimate(pair, w, 'C') < F(3, 10)
# Equal singleton winners satisfy coverage and strictness, with no injectivity.
single = [('A', F(1, 3), {'A': 2}), ('B', F(2, 3), {'B': 2})]
values = {s: F(2) for s in 'AB'}
winners = [{s for s in m if values[s] == max(values[t] for t in m)} for m, _, _ in single]
assert all(len(w) == 1 for w in winners) and set.union(*winners) == set(values)
assert len(set(values.values())) < len(values)
for weights in [dict(A=F(1), B=F(1)), dict(A=F(7), B=F(7))]:
    assert all(estimate(single, weights, s) == values[s] for s in values)
print('Tied AC/BC and covered singleton controls passed.')

# Two menus ABC and AB share two heterogeneous classes. The conditional
# menu probability is common, yet both targets vary when C changes.
two = [('ABC', F(1, 2), {'A': 1, 'B': 0, 'C': 0}),
       ('AB', F(1, 2), {'A': 0, 'B': 1})]
assert [tuple(estimate(two, dict(A=F(1), B=F(1), C=w), s) for s in 'AB')
        for w in (1, 2)] == [(F(2, 5), F(3, 5)), (F(1, 3), F(2, 3))]
print('Two supported menus need not have at most one heterogeneous target.')

# The original whole-path threshold can lie strictly above or below the
# December threshold. Covariance alone permits either example.
x = [(m, F(1, 4), {s: int(s != 'C') for s in m}) for m in ('A', 'B', 'C', 'ABC')]
y = [(m, F(1, 3), {s: int(m == 'A') for s in m}) for m in ('A', 'B', 'AB')]
assert high_cutoffs(x) == (0, 2, 3)
assert high_cutoffs(y) == (0, 2, 1)
# A non-monotone example with unequal singleton masses and a nonzero
# competing-payoff spread probes the α weighting as well.
w = [('A', F(1, 12), {'A': -1}), ('B', F(1, 6), {'B': 0}),
     ('C', F(1, 4), {'C': 1}), ('AB', F(1, 3), {'A': 1, 'B': 2}),
     ('AC', F(1, 6), {'A': 2, 'C': 1})]
assert high_cutoffs(w) == (9, F(15, 2), F(13, 3))
print('Cutoff controls passed for both strict orderings and heterogeneous payoffs.')

# A logarithmic gap can eliminate a class even when limiting scores coincide.
# With weights (k,k,1) and sensitivity k the gap is log(k)/k. A VE at z=3
# in x has all scores 3 and the row (1/2,1/2,0), satisfying exact balance.
for s in 'ABC':
    competitive = F(0) if s == 'C' else F(1, 2)
    a = int(s != 'C')
    assert 3 * (1 + competitive) == (a + 3) + competitive * a
print('Equal limiting valuations alone do not ensure every entry is positive.')

# D.5 monotone supports. Exhaust integer masses 1..3 on non-singletons through
# three classes and check the lower bound for each nonempty proper group.
count = 0
for n in (2, 3):
    all_menus = [frozenset(c) for r in range(1, n+1)
                 for c in combinations(range(n), r)]
    for common in range(1, 4):
        for large in product(range(common, 4), repeat=len(all_menus)-n):
            units = [common]*n + list(large)
            p = {m: F(u, sum(units)) for m, u in zip(all_menus, units)}
            if any(p[i] > p[j] for i in p for j in p if i < j):
                continue
            q = p[frozenset({0})]
            assert q <= F(1, 3) and min(p.values()) == q
            for group in all_menus[:-1]:
                contained = sum(p[m] for m in p if m <= group)
                assert len(group)*q/contained - n*q >= (n-len(group)) * q**2
            count += 1
print(f'Group bounds passed for {count} monotone integer specifications.')

# D.7 center calibration uses per-incidence logit at a constant score.
assert (F(10) + 2 * F(10, 2) + F(1, 3))/61 == F(1, 3)
assert (F(10) + F(2, 3))/61 == F(32, 183)
assert F(10, 31) - F(2, 11) == F(48, 341) > 0
print('D.7 exact frequency, reward mass and displaced-mean gap passed.')
