"""Exact check of the electric half of the fixed-volume identity.

For TT h and time-symmetric data (1+alpha^2 u)^4 (delta + alpha h), at a fixed
coordinate sphere,
 -A2 + 2 V2/R = (1/8) int_B N |grad h|^2 - oint ( |h_nT|^2/4 + h_nn^2/8 ).
1. R_2[h], the second-order scalar curvature, from the full curvature formula.
2. The identity on a polynomial TT tensor, with 8 Delta u = R_2[h].
"""
import sympy as sp
X = sp.symbols("x y z", real=True)
al = sp.symbols("alpha")
R = sp.Rational(3, 2)
r3 = range(3)
D = sp.diff


def tt_polynomial():
    x, y, z = X
    S = sp.Matrix([[x**4*y**2*z, y**5*x, x**3*z**3 + y**7], [0, z**6*x, x**2*y**2*z**3], [0, 0, x**5*y**2]])
    S = sp.Matrix(3, 3, lambda i, j: S[min(i, j), max(i, j)])
    lap = lambda f: sum(D(f, c, 2) for c in X)
    q = lambda i, j, f: D(f, X[i], X[j]) - (lap(f) if i == j else 0)
    tr = sum(q(a, b, S[a, b]) for a in r3 for b in r3)
    h = sp.Matrix(3, 3, lambda i, j: sp.expand(
        sum(q(i, a, q(j, b, S[a, b])) for a in r3 for b in r3) - q(i, j, sp.expand(tr)) / 2))
    # q(i,j) has symbol |k|^2 (delta - kk/|k|^2)
    assert sp.expand(h.trace()) == 0 and h == h.T and any(e != 0 for e in h)
    assert all(sp.expand(sum(D(h[i, j], X[i]) for i in r3)) == 0 for j in r3)
    return h


def second_order_curvature(h):
    cut = lambda f: sum(sp.expand(f).coeff(al, n) * al**n for n in range(3))
    g = sp.eye(3) + al * h
    gi = (sp.eye(3) - al * h + al**2 * h * h)
    G = [[[cut(sum(gi[i, l] * (D(g[l, j], X[k]) + D(g[l, k], X[j]) - D(g[j, k], X[l])) for l in r3) / 2)
           for k in r3] for j in r3] for i in r3]
    ric = lambda j, k: sum(D(G[i][j][k], X[i]) - D(G[i][j][i], X[k])
                           + sum(G[i][i][l] * G[l][j][k] - G[i][k][l] * G[l][j][i] for l in r3) for i in r3)
    return sp.expand(sp.expand(sum(gi[j, k] * ric(j, k) for j in r3 for k in r3)).coeff(al, 2))


def ball(f):
    """Exact integral of a polynomial over the ball of radius R."""
    tot = 0
    for (a, b, c), co in sp.Poly(sp.expand(f), *X).terms():
        if a % 2 or b % 2 or c % 2:
            continue
        tot += co * sph(a, b, c) * R**(a + b + c + 3) / (a + b + c + 3)
    return tot


def sph(a, b, c):
    f2 = lambda n: sp.factorial2(n - 1) if n else 1
    return 4 * sp.pi * f2(a) * f2(b) * f2(c) / sp.factorial2(a + b + c + 1)


def sphere(f):
    tot = 0
    for (a, b, c), co in sp.Poly(sp.expand(f), *X).terms():
        if not (a % 2 or b % 2 or c % 2):
            tot += co * sph(a, b, c) * R**(a + b + c + 2)
    return tot


h = tt_polynomial()
R2 = second_order_curvature(h)
grad2 = sum(D(h[i, j], c)**2 for i in r3 for j in r3 for c in X)
h2 = sum(e**2 for e in h)
lap = lambda f: sum(D(f, c, 2) for c in X)
hh = h * h
assert sp.expand(R2 - (-grad2 / 4 + lap(h2) / 2
                       - sum(D(hh[i, j], X[i], X[j]) for i in r3 for j in r3) / 2)) == 0
print("R_2[h] = -|grad h|^2/4 + Lap|h|^2/2 - d_i d_j (h h)_ij/2: OK")

N = (R**2 - sum(c**2 for c in X)) / (2 * R)
n = sp.Matrix(X) / R
hn = h * n
hnn = sp.expand((n.T * hn)[0])
hn2 = sp.expand((hn.T * hn)[0])          # |h_nT|^2 + h_nn^2
hnT2 = hn2 - hnn**2
hT2 = h2 - 2 * hnT2 - hnn**2
assert sp.simplify(sphere(hnn)) == 0     # first-order area change vanishes
# Green: -4 oint u + (12/R) int_B u = -(1/2) int_B N R_2
u_part = -ball(N * R2) / 2
A2h = sphere(-hT2 / 4 + hnn**2 / 8)
V2h = ball(-h2 / 4)
lhs = u_part - A2h + 2 * V2h / R
rhs = ball(N * grad2) / 8 - sphere(hnT2 / 4 + hnn**2 / 8)
assert sp.simplify(lhs - rhs) == 0
print("electric fixed-volume identity with corner term: OK,", sp.N(lhs), sp.N(rhs))
