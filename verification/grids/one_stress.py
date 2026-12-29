"""Independent finite calculations. The general theorems use Lean."""
from fractions import Fraction as Q
from itertools import product, combinations


def check(ok):
    if not ok:
        raise ValueError('control failed')


def target(table, weights):
    """The weights are positive exp(β v) values on the entire label set."""
    gains, masses = {}, {}
    for p, means in table:
        z = sum(weights[s] for s in means)
        for s, m in means.items():
            w = Q(p) * weights[s] / z
            gains[s] = gains.get(s, 0) + w * m
            masses[s] = masses.get(s, 0) + w
    return {s: gains[s] / masses[s] for s in gains}


def labels(n):
    return [frozenset(c) for k in range(1, n+1)
            for c in combinations(range(n), k)]


def run():
    # A and B have equal-mass singletons/pair as specified in the source checks.
    first = [(1, {'A': -1}), (1, {'A': 3, 'B': 0})]
    check(target(first, {'A': 1, 'B': 1}) == {'A': Q(1, 3), 'B': 0})
    # For q = 1/(1+exp(-8u)), sign(h) = sign((3-u)*q - (1+u)).
    # At -1, 0, 1 use only positivity, exact 1/2, and strict q < 1.
    # At -1/2 use exp(4) > 1+4+4²/2 and the consequent upper bound.
    def numerator(u, q):
        return (3-u)*q - (1+u)
    check(numerator(-1, 0) == numerator(1, 1) == 0)
    check(numerator(Q(-1, 2), 1 / (1 + Q(1+4+8))) < 0 < numerator(0, Q(1, 2)))
    print('One varying target, β = 8. Signs at -1, -1/2, 0, 1 are + - + -.')
    two = [(1, {'A': 0}), (1, {'B': 0}), (1, {'A': 1, 'B': 1})]
    check(target(two, {'A': 1, 'B': 1}) == {'A': Q(1, 3), 'B': Q(1, 3)})
    check(target(two, {'A': 3, 'B': 1}) == {'A': Q(3, 7), 'B': Q(1, 5)})
    overlap = [(1, {'A': 0, 'B': 0}), (1, {'A': 1, 'B': 1, 'C': -5})]
    check(target(overlap, {'A': 1, 'B': 1, 'C': 1}) ==
          {'A': Q(2, 5), 'B': Q(2, 5), 'C': -5})
    check(target(overlap, {'A': 1, 'B': 1, 'C': 2}) ==
          {'A': Q(1, 3), 'B': Q(1, 3), 'C': -5})
    print('Two varying targets occur with two labels and with two overlapping menus.')

    # Every supported union can occur as a single physical menu. Vary all
    # supported unions and all ambient maps, including unused alternatives.
    cases = 0
    for n in range(1, 5):
        for rho in product(range(5), repeat=n):
            for support in labels(n):
                active = {rho[a] for a in support}
                repeated = {s for s in active if sum(rho[a] == s for a in support) > 1}
                check(len(active) <= 2 or len(repeated) <= 1)
                cases += 1
    print(cases, 'class maps with their nonempty supported unions through four alternatives')

    # Two distinct C representatives in separate physical menus, and a
    # third menu containing both. The fixed kernel assigns zero mass to C2
    # when both appear. There is deliberately no singleton support.
    physical = [(Q(1, 3), {'A': [(-2,1)], 'C': [(1,1)]}),
                (Q(1, 3), {'B': [(7,1)], 'C': [(6,1)]}),
                (Q(1, 3), {'A': [(-2,1)], 'B': [(7,1)], 'C': [(1,1),(6,0)]})]
    table = [(p,{s: sum(v*w for v,w in k) for s,k in menu.items()}) for p, menu in physical]
    outputs = [target(table, dict(zip('ABC', z))) for z in product(range(1,5), repeat=3)]
    check({(t['A'], t['B']) for t in outputs} == {(-2, 7)})
    check(len({t['C'] for t in outputs}) > 1)
    print(len(outputs), 'signed four-arm inputs on three menus with a fixed kernel allowing zeros')

    seen = 0
    for arms in product((0,1), repeat=4):
        for rewards in product((-6,3), repeat=4):
            kappa, initial = [Q(1, 2),Q(3, 4),Q(8)], [Q(3),Q(-1),Q(17)]
            count, state = [0,0,0], initial.copy()
            for k, (s, r) in enumerate(zip(arms, rewards)):
                chi = sum(kappa[:2])
                gain = 1 / (kappa[s] + count[s] + 1)
                state[s] += gain * (r - state[s])
                count[s] += 1
                check(sum((kappa[i]+count[i])/(chi + k+1) for i in range(2)) == 1)
                check(sum((kappa[i]+count[i])/(sum(kappa) + k+1) for i in range(2)) < 1)
                check(state[s] == (kappa[s]*initial[s] +
                    sum(rewards[j] for j in range(k+1) if arms[j] == s))/(kappa[s] + count[s]))
                seen += 1
    print(seen, 'fractional-prior updates with signed rewards and a discarded label')


if __name__ == '__main__':
    run()
