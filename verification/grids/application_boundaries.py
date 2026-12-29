"""Finite exact arithmetic regressions for the source interpretation. No Lean imports."""
from fractions import Fraction as Q
from itertools import product, permutations

half, third = Q(1, 2), Q(1, 3)


def avg(v):
    v = tuple(v)
    return sum(v, Q()) / len(v)


def dot(v, w):
    return sum((x*y for x, y in zip(v, w, strict=True)), Q())


def errors(x, y):
    return y[0], y[1]-x[2]+x[0]+third, y[2]-3*half*x[2]+Q(3, 4)


def centered():
    n = 0
    for x in permutations([half, third, Q(1, 6)]):
        y = (Q(-3), Q(1, 7), Q(4))
        for a, c in product(map(lambda i: Q(i, 6), range(1, 6)), repeat=2):
            # Two independent binary probabilities, not historical filtered shares.
            rate = (third*a, third*((1-a)+(1-c)), third*(1+c))
            reward = (0, third*((1-a)-(1-c)), third*(3*half*c-Q(3, 4)))
            dx = tuple(r-t for r, t in zip(rate, x, strict=True))
            dy = tuple(r-t for r, t in zip(reward, y, strict=True))
            de = (dy[0], dy[1]-dx[2]+dx[0], dy[2]-3*half*dx[2])
            assert de == tuple(-e for e in errors(x, y))
            assert 3*dx[0] == a-3*x[0] and 3*dx[2] == c-(3*x[2]-1)
            n += 1
    assert 3*half > 1 and 3*Q(1, 6)-1 < 0
    print("Centered off-plane filter and affine-error identities", n)


def two_menu():
    a, b = Q(3, 5), Q(2, 5)
    score = list(map(Q, range(-2, 3)))
    n = 0
    for p in (Q(1, 9), half, Q(8, 9)):
        ceiling = max(p*a+(1-p)*b, p)
        assert p+(1-p)*b-ceiling == min(p*(1-a), (1-p)*b)
        for A, B, C in product(score, repeat=3):
            if A < B:
                continue
            for prob in (lambda x, y: Q(2)**x/(Q(2)**x+Q(2)**y),
                         lambda x, y: half if x == y else Q(x > y)):
                u, w = prob(C, A), prob(C, B)
                assert u <= w
                assert p*((1-u)*a+u)+(1-p)*(1-w)*b <= ceiling
                n += 1
    # Finite β = 15 log 2, candidate C score a. The two targets differ.
    def target(b):
        x, y = 2**int(15*a), 2**int(15*b)
        return Q(x+y, 3*x+y)
    assert target(Q(2, 3)) == a and target(b) == Q(9, 25) < a
    print("Monotone and logit ceiling controls", n, "different C targets", target(b), target(Q(2, 3)))


def outcome(mu, O, C, t):
    # Compute state masses directly. The competitive rate solves the zero-surplus balance.
    f = avg(t)
    assert avg(mu) < O < C and max(mu) > O
    promoted = sum(t) and dot(mu, t)/sum(t)
    if f in (0, 1) or promoted < O:
        branch, A, B = ("end" if f in (0, 1) else "below"), Q(), Q()
    elif promoted == O:
        branch, A, B = "outside", half, Q()
    elif promoted <= C:
        branch, A, B = ("competitor" if promoted == C else "direct"), Q(1), Q()
    else:
        high = dot(t, [x-C for x in mu])
        B = high / dot([1-x for x in t], [C-x for x in mu])
        assert 0 < B < 1
        branch, A = "mixed", Q(1)
    sales = tuple(x*A+(1-x)*B for x in t)
    competitor, outside = (1-f)*(1-B), f*(1-A)
    assert avg(sales)+competitor+outside == 1
    welfare = dot(mu, sales)/len(t)+C*competitor+O*outside
    lo = dot(sales, [x-O for x in mu])
    lc = dot(sales, [x-C for x in mu])
    assert lo >= 0 and lc <= 0
    q = min(sales) if lc == 0 else Q()
    assert q < 1 and (avg(sales)-q)/(1-q) <= f
    return branch, sales, welfare


def main_market():
    O, C = Q(3, 2), Q(3)
    mu = (4, 2, -4)
    q = Q(1, 8)
    high = (Q(1), Q(), Q())
    pair = (Q(1), Q(1), Q())
    hs = (1, q, q)
    k = (1-q)*(1+2*q)
    assert outcome(mu, O, C, high) == ("mixed", hs, C)
    assert outcome(mu, O, C, pair) == ("competitor", pair, C)
    grid = list(Q(i, 11) for i in range(12))
    branches = set()
    tied = set()
    faces = 0
    for t in product(grid, repeat=3):
        case, d, w = outcome(mu, O, C, t)
        branches.add(case)
        if all(x in (0, 1) for x in t):
            margins = (1, 1, 7)
            assert dot(d, margins) <= dot(hs, margins)
            if dot(d, margins) == dot(hs, margins):
                tied.add(t)
        if t != high:
            for c in (1, k):
                assert avg(d)-c*avg(t) < avg(hs)-c*third
        if dot(t, [x-C for x in mu]) == 0:
            floor = min(t)
            assert floor < 1
            r = tuple((x-floor)/(1-floor) for x in t)
            for cap in (0, third, 1):
                if all(sum(t)-(3-3*cap)*x <= 3*cap for x in t):
                    assert avg(r) <= cap and outcome(mu, O, C, r)[1] == t
                    faces += 1
    assert tied == {high, pair} and avg(high) < avg(pair)
    assert branches == {"end", "below", "outside", "direct", "competitor", "mixed"}
    dev = (half, Q(), Q())
    assert avg(outcome(mu, O, C, dev)[1])-3*half*avg(dev) > avg(hs)-3*half*third
    print("Three-state policies", len(grid)**3, "regimes", sorted(branches),
          "competitor-face cap checks", faces, "equal-margin upper cost", k)


def cap_and_cost():
    mu = (Q(601, 500), Q(4, 5), Q(1, 5))
    margins = (Q(1, 1000), Q(1, 1000), 1)
    case, d, w = outcome(mu, 1, Q(11, 10), (Q(4, 5), Q(), Q(1, 5)))
    assert case == "direct" and dot(d, margins)*third == Q(251, 3750) and w == Q(667, 625)
    star = (Q(400, 501), Q(), Q(101, 501))
    case, d, w = outcome(mu, 1, Q(11, 10), star)
    assert case == "outside" and dot(d, margins)*third == Q(169, 5010)
    grid = list(Q(i, 15) for i in range(16))
    for t in product(grid, repeat=2):
        case, d, w = outcome((4, 0), Q(5, 2), 3, t)
        for c in (Q(4, 9), Q(2, 3), Q(8, 9)):
            assert (avg(d)-c*avg(t) >= Q(2, 3)-c*half) == (t == (1, 0))
        if t == (1, third):
            assert d == (1, third) and w == 3 and avg(d)-Q(2, 3)*avg(t) == Q(2, 9)
    print("Sharp cap example and its nonattaining boundary verified. Two-state policies", len(grid)**2)


if __name__ == "__main__":
    centered()
    two_menu()
    main_market()
    cap_and_cost()
