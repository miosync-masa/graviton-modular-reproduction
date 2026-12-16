"""Exact checks of proof steps that the existing scripts do not test.

1. Hamilton's equations (Fourier space, TT projector applied explicitly) give the
   local Weyl flow: electric and magnetic blocks. No cancellation is put in by hand.
2. The angular operator on the TT bundle has eigenvalues l(l+1)-2, l >= 2, so
   4*lambda + 35/4 = (2l+1)^2 - 1/4.
3. The half-space integrals for rough joins, starting from the TT symbol.
"""
import itertools
import numpy as np
import sympy as sp

k = sp.symbols("k1:4", real=True)
R = sp.symbols("R", positive=True)
K2 = sum(c**2 for c in k)
PT = {k[0]: sp.Rational(2, 3), k[1]: sp.Rational(-5, 7), k[2]: sp.Rational(3, 2)}
eps = sp.LeviCivita
r3 = range(3)


def proj(X):
    q = sp.eye(3) - sp.Matrix(3, 3, lambda i, j: k[i] * k[j]) / K2
    return q * X * q - q * (q * X).trace() / 2


def lap(X):
    return X.applyfunc(lambda f: sum(sp.diff(f, c, 2) for c in k))


def N(X):                       # N = (R^2 - r^2)/(2R),  x -> i d/dk
    return (R**2 * X + lap(X)) / (2 * R)


def a_times(m, f):              # a_m = -x_m/R
    return -sp.I * sp.diff(f, k[m]) / R


def curl(X):
    return sp.Matrix(3, 3, lambda i, j: sum(
        eps(i, a, b) * sp.I * k[a] * X[b, j] for a in r3 for b in r3))


def a_cross(X):                 # symmetrized
    Y = sp.Matrix(3, 3, lambda i, j: sum(
        eps(i, a, b) * a_times(a, X[b, j]) for a in r3 for b in r3))
    return (Y + Y.T) / 2


def L_N(X):
    return sum((k[i] * N(k[i] * X) for i in r3), sp.zeros(3))


def zero(X):
    return all(sp.simplify(e.subs(PT)) == 0 for e in X)


def weyl_flow():
    S = sp.Matrix([[2, 1, 0], [1, -1, -1], [0, -1, 3]])
    P = proj(S) * (1 + k[0] + 2 * k[1] * k[2] + k[0]**2 * k[2])
    h = proj(S + sp.Matrix([[0, 0, 1], [0, 1, 0], [1, 0, 0]])) * (2 - k[1] + k[0] * k[2]**2)
    E, B = K2 * h / 2, curl(P)
    Edual = K2 * proj(N(P)) - P / R
    local = N(curl(B)) + 2 * a_cross(B)
    assert zero(Edual - local)
    Eein = K2 * proj(N(P))
    assert zero(Eein - local - P / R) and not zero(Eein - local)
    Bdot = curl(-proj(L_N(h)) / 2)
    assert zero(Bdot + N(curl(E)) + 2 * a_cross(E))
    print("Hamilton equations -> local Weyl flow (E and B), Einstein excess P/R: OK")


def angular_spectrum(deg=3):
    c, w = np.polynomial.legendre.leggauss(24)
    ph = 2 * np.pi * np.arange(48) / 48
    C, F = np.meshgrid(c, ph, indexing="ij")
    S = np.sqrt(1 - C**2)
    W = np.sqrt(w[:, None] * np.ones(48) * 2 * np.pi / 48).ravel()[None, :, None, None]
    n = np.stack([S * np.cos(F), S * np.sin(F), C], -1).reshape(-1, 3)

    def sections(y):
        m = y / np.linalg.norm(y, axis=1, keepdims=True)
        q = np.eye(3) - m[:, :, None] * m[:, None, :]
        out = []
        for mon in itertools.product(range(deg + 1), repeat=3):
            if sum(mon) > deg:
                continue
            f = np.prod(m**np.array(mon), axis=1)[:, None, None]
            for i in r3:
                for j in range(i, 3):
                    e = np.zeros((3, 3)); e[i, j] = e[j, i] = 1
                    t = q @ e @ q
                    out.append(f * (t - q * np.trace(t, axis1=1, axis2=2)[:, None, None] / 2))
        return np.array(out)
    flat = lambda X: (X * W).reshape(len(X), -1)
    M = flat(sections(n)); M = M @ M.T
    K, d = 0, 1e-4
    for e in np.eye(3):
        g = flat((sections(n + d * e) - sections(n - d * e)) / (2 * d)); K = K + g @ g.T
    ev, U = np.linalg.eigh(M); keep = ev > 1e-8 * ev.max()
    V = U[:, keep] / np.sqrt(ev[keep])
    lam = np.linalg.eigvalsh(V.T @ K @ V)
    for l in (2, 3, 4):
        assert np.sum(np.abs(lam - (l * (l + 1) - 2)) < 1e-4) == 2 * (2 * l + 1)
    l = sp.symbols("l")
    assert sp.expand(4 * (l * (l + 1) - 2) + sp.Rational(35, 4) - (2 * l + 1)**2 + sp.Rational(1, 4)) == 0
    print("TT angular spectrum l(l+1)-2, multiplicity 2(2l+1), l=2,3,4: OK")


def rough_joins():
    q, a, b, z, d, rho = sp.symbols("q a b z d rho", positive=True)
    # Residues at p=+-iq of the symbol k^2 Pi_{ij,nn}; axes: normal, parallel, perpendicular.
    p = sp.symbols("p")
    s2 = p**2 + q**2
    Q = sp.eye(3) - sp.Matrix([[p*p, p*q, 0], [p*q, q*q, 0], [0, 0, 0]]) / s2
    nn = sp.diag(1, 0, 0)
    sym = (s2 * (Q * nn * Q - Q * Q[0, 0] / 2)).applyfunc(sp.cancel)
    contact = sym.applyfunc(lambda f: sp.limit(f, p, sp.oo))
    assert contact == q**2 / 2 * sp.diag(0, 1, -1)

    def regular(sign):          # coefficient of exp(-q|z|), momentum sign via q->-q in odd entries
        c = (sym - contact).applyfunc(sp.cancel)
        return c.applyfunc(lambda f: sp.simplify(
            sign * sp.I * sp.residue(f, p, sign * sp.I * q)))
    flip = lambda X: sp.Matrix(3, 3, lambda i, j: X[i, j] * (-1 if (i == 1) != (j == 1) else 1))
    dot = lambda X, Y: sp.simplify(sum(X[i, j] * Y[i, j] for i in r3 for j in r3))
    mid = dot(regular(1), flip(regular(-1)))
    out = dot(regular(1), flip(regular(1)))
    con = dot(regular(1), contact)
    assert mid == 0 and sp.simplify(out - q**6 / 4) == 0 and sp.simplify(con + q**5 / 8) == 0
    dens = {}
    for m in (1, 2):
        # integral over z>b written with z=b+t
        t = sp.symbols("t", positive=True)
        I = sp.integrate(sp.expand((b + t)**m) * sp.exp(-2 * q * t), (t, 0, sp.oo))
        dens[m] = sp.simplify(out * I + con * b**m)            # times exp(-q(a+b))
    assert sp.simplify(dens[1] - q**4 / 16) == 0
    assert sp.simplify(dens[2] - (b * q**4 / 8 + q**3 / 16)) == 0
    J = {m: sp.simplify(sp.integrate(sp.expand(dens[m] * q) * sp.exp(-q * d), (q, 0, sp.oo)) / (2 * sp.pi))
         for m in dens}
    assert sp.simplify(J[1] - 15 / (4 * sp.pi * d**6)) == 0
    assert sp.simplify(J[2] - 3 * (10 * b + d) / (4 * sp.pi * d**6)) == 0
    # outer Laplacian: d^2/db^2 - q^2 acting on dens*exp(-q(a+b))
    g = dens[2] * sp.exp(-q * (a + b))
    L = sp.simplify((sp.diff(g, b, 2) - q**2 * g) * sp.exp(q * (a + b)))
    Lap = sp.integrate(sp.expand(L * q) * sp.exp(-q * d), (q, 0, sp.oo)) / (2 * sp.pi)
    assert sp.simplify(Lap + 90 / (sp.pi * d**7)) == 0
    beta, nu = sp.symbols("beta nu")
    c1 = sp.simplify(-8 * sp.pi * J[1] * d**6)
    c2 = sp.expand(sp.simplify(-8 * sp.pi * d**5 * (J[2].subs(b, beta * d) + nu * d**2 * Lap / 6)))
    assert c1 == -30 and sp.expand(c2 + 60 * beta + 6 - 120 * nu) == 0
    print("rough joins: -30 c1/d^6 and -c2(60 beta + 6 - 120 nu)/d^5: OK")


if __name__ == "__main__":
    weyl_flow()
    angular_spectrum()
    rough_joins()
