"""Integer-only strict-gap certificate for the six sites, Python 3.10+."""
from itertools import combinations

# Coordinates are x/10 and y*sqrt(51)/10.
pts = [(-7, 0), (7, 0), (17, 0), (-17, 0), (0, 1), (0, -1)]
v = [-21665, -21665, -14109, -14109, -19934, -19934]
lower = {100: 10000, 196: 7142, 204: 7001, 340: 5423, 576: 4166, 1156: 2941}
for n, k in lower.items():
    if not k*k*n <= 10**10 < (k+1)**2*n:
        raise ArithmeticError((n, k))

def val(indices, upper=False):
    result = sum(v[i] for i in indices)
    for i, j in combinations(indices, 2):
        x, y = pts[i]
        X, Y = pts[j]
        n = (x-X)**2 + 51*(y-Y)**2
        result += lower[n] + int(upper)
    return result

L = min(val(s) for s in combinations(range(6), 3))
U2, U4 = val((0, 1), True), val((2, 3, 4, 5), True)
gap = 2*L-U2-U4
if (L, U2, U4, gap) != (-36131, -36187, -36446, 371):
    raise ArithmeticError((L, U2, U4, gap))
print("Certified discrete strict gap: at least 371/10000")
