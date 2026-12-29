"""Exact finite controls for the December A.10 maximal inequality.

These are proof-author tests, independent of the Lean execution. All probabilities,
energies and comparisons use rational arithmetic. No Monte Carlo draws are used.
"""
from collections import defaultdict
from fractions import Fraction as Q


def norm_sq(z):
    return sum(t * t for t in z)


def experiment(priors, multiple, horizon):
    # A single supported menu contains both available classes. The first
    # returns ±1 with equal probability and the second returns +1. Both
    # conditional second moments equal 1, so the manuscript gives C = 2.
    # Sensitivity is multiple * log(2), chosen so each logit is rational.
    chi = sum(priors)
    gains = [1 / (chi + k + 1) for k in range(horizon)]
    counts = defaultdict(int)
    frequencies = set()

    def enumerate_suffixes(n, weights, totals):
        if n == horizon:
            return [(Q(1), ())]
        v0, v1 = (a / b for a, b in zip(totals, weights))
        power = multiple * (v1 - v0)
        assert power.denominator == 1
        q = 1 / (1 + Q(2) ** power.numerator)
        frequencies.add(q)
        mean = (q, 1 - q, 0, 1 - q)
        next_steps = []
        paths = []
        for prob, arm, r in [(q / 2, 0, -1), (q / 2, 0, 1), (1 - q, 1, 1)]:
            observed = (1 - arm, arm, (1 - arm) * r, arm * r)
            innovation = tuple(x - y for x, y in zip(observed, mean))
            next_steps.append((prob, innovation))
            delta = tuple(t * gains[n] for t in innovation)
            w = list(weights)
            a = list(totals)
            w[arm] += 1
            a[arm] += r
            for mass, suffix in enumerate_suffixes(n + 1, w, a):
                paths.append((prob * mass, (delta,) + suffix))

        # Condition on this entire prefix, strictly before the next menu.
        counts["prefixes"] += 1
        assert sum(p for p, _ in paths) == 1
        for i in range(4):
            assert sum(p * z[i] for p, z in next_steps) == 0
        assert sum(p * norm_sq(z) for p, z in next_steps) == 2 - norm_sq(mean)

        budget = 2 * sum(g * g for g in gains[n:])
        endpoint = Q(0)
        energy = Q(0)
        laws = [defaultdict(Q), defaultdict(Q)]
        for mass, changes in paths:
            vector = (Q(0),) * 4
            peak = [Q(0), Q(0)]
            for delta in changes:
                vector = tuple(a + b for a, b in zip(vector, delta))
                peak[0] = max(peak[0], norm_sq(vector))
                peak[1] = max(peak[1], max(abs(t) for t in vector) ** 2)
                energy += mass * norm_sq(delta)
            assert peak[1] <= peak[0]
            endpoint += mass * norm_sq(vector)
            for law, r in zip(laws, peak):
                law[r] += mass
        assert endpoint == energy <= budget
        # The maximum has finite support. Its values give every jump of
        # the tail function, including paths equal to the threshold.
        for law in laws:
            above = Q(0)
            for threshold in sorted(law, reverse=True):
                at_least = above + law[threshold]
                assert threshold * at_least <= endpoint
                assert threshold * above <= budget
                if 2 * budget < threshold:
                    assert 1 - above >= Q(1, 2)
                    counts["half-mass checks"] += 1
                counts["jump checks"] += 1
                above = at_least
            assert above == 1
        return paths

    paths = enumerate_suffixes(0, priors, (Q(0), Q(0)))
    assert len(paths) == 3 ** horizon
    assert (len(frequencies) == 1) == (multiple == 0)
    assert counts["half-mass checks"] > 0
    print(f"β = {multiple} log(2), κ = {priors}, horizon {horizon}, "
          f"{len(paths)} terminal histories, {len(frequencies)} logits, {dict(counts)}")


def reject_current_menu_conditioning():
    # A distinct model has two singleton menus of masses 1/100 and 99/100,
    # two zero rewards, and two priors of 1/200 each. Given the rare current
    # menu at n=0, the first innovation is fixed with squared energy 2*(99/100)^2.
    # This alone crosses η = (27/20) γ(0). For the infinite tail,
    # sum_{j>=1} 1/j² <= 1 + 1/4 + integral_2^infty 1/x² dx = 7/4.
    # Hence the A.5 constant 1 + M₂ = 1 cannot give the same conditional
    # inequality with the current menu revealed.
    chi = Q(1, 100)
    gain = 1 / (1 + chi)
    eta = Q(27, 20) * gain
    assert eta**2 < gain**2 * 2 * Q(99, 100) ** 2
    assert Q(7, 4) / eta**2 < 1
    print(f"Current menu rejected for C=1, crossing certain but proposed upper bound ≤ {Q(7,4) / eta**2}")


if __name__ == "__main__":
    experiment((Q(1, 4), Q(3, 2)), 0, 6)
    experiment((Q(1), Q(1)), 60, 5)
    reject_current_menu_conditioning()
