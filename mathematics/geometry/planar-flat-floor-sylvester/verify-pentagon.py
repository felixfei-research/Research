"""Replay the exact polygon area, normalization, and probability lower bound."""
from fractions import Fraction as F

e = F(1, 100)
vertices = [(0, 0), (e, 0), (1, e), (1, 1), (0, 1)]
pairs = list(zip(vertices, vertices[1:] + vertices[:1]))
area = sum(x*y1-y*x1 for (x,y),(x1,y1) in pairs)/2
assert area == F(19901, 20000)
normalized = [(x/e, e*y/area) for x,y in vertices]
pairs = list(zip(normalized, normalized[1:] + normalized[:1]))
assert sum(x*y1-y*x1 for (x,y),(x1,y1) in pairs)/2 == 1
assert normalized[:2] == [(0,0), (1,0)]
lower = 1 - 3/area*(e+1/(4*area**2))
assert lower == F(1644157209101, 7881787089701)
assert lower-F(5,36) == F(19780724079131, 283744335229236)
assert lower > F(1043, 5000) > F(5,36)
print("Exact polygon area, normalization and rational lower bound verified.")
