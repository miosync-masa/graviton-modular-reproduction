"""Independent checks for the boundary discussion of Section 5.

1. The TT Hessian H = Hess(xyz) is in the kernel of curl, so P = 0 inside the ball
   does not determine Z = curl^{-1} P there ("Which boundary data enter?").
2. The one-sided terms it moves: int_B |H|^2 = 8 pi R^5/5 and
   oint |n.H|^2 = 16 pi R^4/5; its normal-normal trace is H_nn = 6 R n_x n_y n_z (l = 3).
3. In the ball, the electric and dual canonical potentials differ by a sphere term.
   For the pair vZ = H, wh = diag(z^2 - y^2, x^2 - z^2, y^2 - x^2)/2 with curl(wh) = H,
   the bulk pairing int_B |H|^2 = 8 pi R^5/5 is cancelled by
   oint sum_j n.(H_j x wh_j) = -8 pi R^5/5, so the original two-form pairs them to zero.
4. The separated commutator kernel: d^4/dx^4 (1/r) on the axis equals 24/d^5, so
   4 pi G hbar/R * d^4 Delta^{-1} = -24 G hbar/(R d^5) (Corollary 5.1).
"""

import numpy as np
import sympy as sp
from scipy import integrate

X = sp.symbols("x y z", real=True)
x, y, z = X


def hessian(f):
    return sp.Matrix(3, 3, lambda i, j: sp.diff(f, X[i], X[j]))


def curl(T):
    return sp.Matrix(3, 3, lambda i, j: sum(
        sp.LeviCivita(i, a, b) * sp.diff(T[b, j], X[a]) for a in range(3) for b in range(3)))


def is_tt(T):
    divergence = [sp.simplify(sum(sp.diff(T[i, j], X[j]) for j in range(3))) for i in range(3)]
    return sp.simplify(T.trace()) == 0 and all(d == 0 for d in divergence)


def hessian_kernel():
    H = hessian(x * y * z)
    assert is_tt(H)
    assert curl(H) == sp.zeros(3)
    R, r, th, ph = sp.symbols("R r theta phi", positive=True)
    sub = {x: r * sp.sin(th) * sp.cos(ph), y: r * sp.sin(th) * sp.sin(ph), z: r * sp.cos(th)}
    n = sp.Matrix([sp.sin(th) * sp.cos(ph), sp.sin(th) * sp.sin(ph), sp.cos(th)])
    H2 = sum(H[i, j]**2 for i in range(3) for j in range(3)).subs(sub)
    volume = sp.integrate(H2 * r**2 * sp.sin(th), (r, 0, R), (th, 0, sp.pi), (ph, 0, 2 * sp.pi))
    nH = (H.subs(sub) * n).subs(r, R)
    surface = sp.integrate(sp.expand((nH.T * nH)[0]) * R**2 * sp.sin(th),
                           (th, 0, sp.pi), (ph, 0, 2 * sp.pi))
    assert sp.simplify(volume - 8 * sp.pi * R**5 / 5) == 0
    assert sp.simplify(surface - 16 * sp.pi * R**4 / 5) == 0
    Hnn = sp.simplify((n.T * H.subs(sub) * n)[0].subs(r, R))
    assert sp.simplify(Hnn - 6 * R * n[0] * n[1] * n[2]) == 0
    return H


def canonical_potential_pair(H):
    wh = sp.diag(z**2 - y**2, x**2 - z**2, y**2 - x**2) / 2
    assert is_tt(wh)
    assert curl(wh) == H
    Hf = sp.lambdify(X, H, "numpy")
    wf = sp.lambdify(X, wh, "numpy")
    for R in (0.8, 1.0, 1.7):
        def integrand(theta, phi):
            n = np.array([np.sin(theta) * np.cos(phi), np.sin(theta) * np.sin(phi), np.cos(theta)])
            A = np.array(Hf(*(R * n)), dtype=float)
            B = np.array(wf(*(R * n)), dtype=float)
            value = sum(n @ np.cross(A[:, j], B[:, j]) for j in range(3))
            return value * R**2 * np.sin(theta)
        surface, _ = integrate.dblquad(integrand, 0, 2 * np.pi, 0, np.pi)
        np.testing.assert_allclose(surface / (np.pi * R**5), -8 / 5, rtol=1e-10)
        print(f"R={R:3.1f}, oint n.(H_j x wh_j)/(pi R^5) = {surface / (np.pi * R**5):.12f}"
              f"  (bulk int|H|^2/(pi R^5) = {8 / 5:.12f})")


def separated_kernel():
    d = sp.symbols("d", positive=True)
    r = sp.sqrt(x**2 + y**2 + z**2)
    fourth = sp.diff(1 / r, x, 4).subs({y: 0, z: 0}).subs(x, d)
    assert sp.simplify(fourth - 24 / d**5) == 0
    G, hbar, R = sp.symbols("G hbar R", positive=True)
    coefficient = 4 * sp.pi * G * hbar / R * (-fourth / (4 * sp.pi))
    assert sp.simplify(coefficient + 24 * G * hbar / (R * d**5)) == 0


def main():
    H = hessian_kernel()
    print("Hess(xyz): TT, curl-free, int|H|^2 = 8 pi R^5/5, oint|n.H|^2 = 16 pi R^4/5, "
          "H_nn = 6 R n_x n_y n_z: OK")
    canonical_potential_pair(H)
    separated_kernel()
    print("d^4(1/r) on axis = 24/d^5, commutator = -24 G hbar/(R d^5): OK")


if __name__ == "__main__":
    main()
