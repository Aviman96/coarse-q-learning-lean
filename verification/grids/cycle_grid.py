"""Independent rational checks of the plane and the two comparisons."""

from fractions import Fraction as R
from itertools import permutations, product


def coordinates(theta, q, r):
    a, b, c, u, v, w, z, t = theta
    weights = (a*q, a*(1-q), b*(1-r), b*r, c)
    B = (weights[1]*v + weights[2]*w)/(weights[1]+weights[2])
    C = (weights[3]*z + c*t)/(weights[3]+c)
    H = sum(x*y for x, y in zip(weights, theta[3:]))
    return B, C, H


def residuals(theta):
    a, b, c, u, v, w, z, t = theta
    d, e = v-u, z-w
    return (e*v+d*w)/(e+d) - (c*t+b*z)/(b+c), b*e/2 - a*d


base = (R(1,3), R(1,3), R(1,3), R(1,100), R(1), R(-1), R(3,2), R(-3,4))
qstar, rstar = R(7378,14751), R(76,149)
assert coordinates(base,qstar,rstar) == (base[3],base[3],base[3])
assert residuals(base) == (R(161,2792),R(13,150))
assert coordinates(base,R(1,2),R(401,500)) == (R(151,349),R(453,1802),R(19,75))

# The sign margins do not follow just from the two efficient comparisons.
# With the first margin alone, beta zero can already reverse the ceiling.
skew = (R(3,5),R(1,5),R(1,5)) + base[3:]
assert residuals(skew)[0] > 0 > residuals(skew)[1]
avoid_skew = skew[0]*skew[3] + skew[1]*skew[6] + skew[2]*skew[7]
assert coordinates(skew,R(1,2),R(1,2))[2] - avoid_skew == R(47,1000)
# With only the second margin the inference B > C can fail at equality.
rich = base[:-1] + (R(1,2),)
assert residuals(rich)[0] < 0 < residuals(rich)[1]
B, C, H = coordinates(rich,R(1,2),R(401,500))
assert B < C and H == (rich[3]+rich[6]+rich[7])/3

count = favorable = ties = 0
for offsets in product((-1,0,1), repeat=7):
    da, db = (R(i,1000) for i in offsets[:2])
    theta = tuple(x+y for x,y in zip(base, (da,db,-da-db) +
        tuple(R(i,1000) for i in offsets[2:])))
    a, b, c, u, v, w, z, t = theta
    d, e = v-u, z-w
    assert a+b+c == 1 and min(a,b,c,d,e,v-w,z-t,*residuals(theta)) > 0
    A, O = a*u+b*z+c*t, a*v+b*z+c*t
    rankings = [a*(u if x > y else v) + b*(w if y > l else z) + c*t
                for x,y,l in permutations((0,1,2))]
    assert max(rankings) == O and rankings.count(A) == 2 and O-A == a*d
    for q,r in product([R(i,8) for i in range(1,8)],repeat=2):
        X, Y = a*(1-q), b*(1-r)
        B, C, H = coordinates(theta,q,r)
        assert H == A+d*X-e*Y
        assert (e+d)*(X+Y)*(B-(e*v+d*w)/(e+d)) == (v-w)*(H-A)
        assert (c+b)*(c+b*r)*((c*t+b*z)/(c+b)-C) == b*c*(z-t)*(1-r)
        if H >= A:
            assert B > C and Y/X <= d/e
            favorable += 1
        count += 1
    # Deliberately test the equality face for every tree.
    q = R(1,2)
    r = 1-d*a*(1-q)/(b*e)
    B, C, H = coordinates(theta,q,r)
    assert 0 < r < 1 and H == A and B == (e*v+d*w)/(e+d) > C
    ties += 1
print(f"Verified {count} grid points, {favorable} at or above avoidance, and {ties} equality points.")
print("Isolating the margins gives a reversal at beta zero and a failed B > C step at equality.")
