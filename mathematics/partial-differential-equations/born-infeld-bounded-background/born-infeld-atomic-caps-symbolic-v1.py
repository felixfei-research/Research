"""Symbolic identities for the Born-Infeld atomic-cap proof.
Run python3 born-infeld-atomic-caps-symbolic-v1.py (requires SymPy).
This is a reproducible algebra check, not a numerical source computation.
"""
import sympy as s

m = s.symbols("m", integer=True, positive=True)
z = s.symbols("z", real=True)
R, g, ell0, K, beta = s.symbols("R g ell0 K beta", positive=True)
d = 2 * m - 2
y = s.Function("y")(z)
a = s.diff(y, z) / (2 * y)
assert s.simplify(-2 * s.diff(a, z) - 4 * a**2 + s.diff(y, z, 2) / y) == 0
kap = beta * y**(d - 2)
assert s.simplify(s.diff(kap, z) - 4 * (m - 2) * a * kap) == 0

# Component divergence in the cap: factor g^(-1/2) outside.
# The logarithmic derivative of g^((m-2)/2)(2-g)^((m-1)/2) supplies
# the first part; differentiating ell(R,g)^(-1/2) supplies the second.
ell, ellder = s.symbols("ell ellder", positive=True)
angular = g * (2 - g) * (
    (m - 2) / (2 * g) - (m - 1) / (2 * (2 - g)) - ellder / (2 * ell)
) / s.sqrt(ell)
angular_expected = ((m - 2) - (2 * m - 3) * g / 2) / s.sqrt(ell) - (
    g * (2 - g) * ellder / (2 * ell**s.Rational(3, 2))
)
assert s.simplify(angular - angular_expected) == 0

# Independent direct cap-axis cancellation:
# kappa(1-R) = R^(d-2) ell0(R)/2, by comparing r^2 coefficients
# of the gap. The oscillator gives kappa_z/kappa=4(m-2)a, so after
# the change z=1-R and substitution for a:
a_axis = (-1 / R + R**(d-1) * K) / 2
ell0_logder = s.simplify(-4 * (m - 2) * a_axis - (d - 2) / R)
assert s.simplify(ell0_logder + 2 * (m - 2) * R**(d-1) * K) == 0
radial_at_g0 = R**(-(m-1)) * ell0_logder / (2 * s.sqrt(ell0))
angular_at_g0 = R**(m-2) * K * (m-2) / s.sqrt(ell0)
assert s.simplify(radial_at_g0 + angular_at_g0) == 0

alpha = s.symbols("alpha", positive=True)
K0 = 2 * alpha**2 / 5
sphere_integral = 2 * s.pi * s.integrate(g**(-s.Rational(1, 2)), (g, 0, 2))
Q3 = sphere_integral / s.sqrt(10 * K0)
assert s.simplify(Q3 - 4 * s.pi / (s.sqrt(2) * alpha)) == 0

# Bregman identity scalar simplification with c_j=sqrt(1-|p_j|^2),
# c=sqrt(1-|p|^2), and t=p_j dot p.
cj, c, t = s.symbols("cj c t", positive=True)
bregman = (1-c) - (1-cj) - (t-(1-cj**2))/cj
assert s.simplify(bregman - (1/cj-t/cj-c)) == 0
print("PASS: all-dimension oscillator, angular and cap-axis identities, 3D tip flux and Bregman identity")
