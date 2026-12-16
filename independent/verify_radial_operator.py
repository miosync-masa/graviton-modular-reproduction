"""Independent symbolic checks for the one-particle generator (Lemma 6.1 and Proposition 6.2).

1. In Fourier space L_N = R p^2/2 + (p^2 Lap_k + 2 k.grad_k)/(2R) for N = (R^2 - r^2)/(2R).
2. D N D = L_N + 1/R on scalar components (used in the proof of Lemma 6.1).
3. For a scalar angular channel with Laplacian eigenvalue mu, D^{-1/2} L_N D^{-1/2}
   reproduces the radial form (1/2R)[p F'' + 3F' - (mu + 5/4) F/p + R^2 p F].
4. The unitary change x = sqrt(p), measure p^2 dp -> dx, maps that form to
   (1/8R)[d^2/dx^2 - (4 lambda + 35/4)/x^2 + 4 R^2 x^2].

Check 3 treats the scalar case; on the TT bundle lambda is the eigenvalue of the
projected angular Laplacian, as stated in the manuscript.
"""

import sympy as sp


def fourier_lapse_operator():
    """Check item 1 on a generic Fourier-space function in Cartesian components."""
    k = sp.symbols("k1:4", real=True)
    R = sp.symbols("R", positive=True)
    f = sp.Function("f")(*k)
    p2 = sum(c**2 for c in k)
    # Position-space N = (R^2 - r^2)/(2R); r^2 acts as -Lap_k on Fourier transforms,
    # and d/dx_i acts as i k_i. L_N f = -d_i (N d_i f).
    def times_N(g):
        return (R**2 * g + sum(sp.diff(g, c, 2) for c in k)) / (2 * R)
    lhs = sum(-sp.I * k[i] * times_N(sp.I * k[i] * f) for i in range(3))
    lap = sum(sp.diff(f, c, 2) for c in k)
    grad = sum(c * sp.diff(f, c) for c in k)
    rhs = R * p2 * f / 2 + (p2 * lap + 2 * grad) / (2 * R)
    assert sp.simplify(sp.expand(lhs - rhs)) == 0
    return lhs, rhs, k, R, f


def dnd_identity():
    """Check item 2 with D = |k| acting by multiplication."""
    _, _, k, R, f = fourier_lapse_operator()
    p = sp.sqrt(sum(c**2 for c in k))
    def L_N(g):
        p2 = p**2
        return R * p2 * g / 2 + (p2 * sum(sp.diff(g, c, 2) for c in k)
                                 + 2 * sum(c * sp.diff(g, c) for c in k)) / (2 * R)
    def times_N(g):
        return (R**2 * g + sum(sp.diff(g, c, 2) for c in k)) / (2 * R)
    dnd = p * times_N(p * f)
    assert sp.simplify(sp.expand(dnd - L_N(f) - f / R)) == 0


def scalar_radial_form():
    """Check item 3 in one angular channel."""
    p, R, mu = sp.symbols("p R mu", positive=True)
    F = sp.Function("F")(p)
    g = F / sp.sqrt(p)
    radial_lap = sp.diff(g, p, 2) + 2 * sp.diff(g, p) / p - mu * g / p**2
    L = R * p**2 * g / 2 + (p**2 * radial_lap + 2 * p * sp.diff(g, p)) / (2 * R)
    lhs = L / sp.sqrt(p)
    rhs = (p * sp.diff(F, p, 2) + 3 * sp.diff(F, p)
           - (mu + sp.Rational(5, 4)) * F / p + R**2 * p * F) / (2 * R)
    assert sp.simplify(lhs - rhs) == 0


def liouville_form():
    """Check item 4."""
    p, x, R, lam = sp.symbols("p x R lambda", positive=True)
    G = sp.Function("G")

    def radial(F):
        return (p * sp.diff(F, p, 2) + 3 * sp.diff(F, p)
                - (lam + sp.Rational(5, 4)) * F / p + R**2 * p * F) / (2 * R)

    F_of_p = G(sp.sqrt(p)) / (sp.sqrt(2) * p**sp.Rational(5, 4))
    transformed = sp.sqrt(2) * x**sp.Rational(5, 2) * radial(F_of_p).subs(p, x**2)
    target = (sp.diff(G(x), x, 2) - (4 * lam + sp.Rational(35, 4)) * G(x) / x**2
              + 4 * R**2 * x**2 * G(x)) / (8 * R)
    assert sp.simplify(transformed.doit() - target) == 0
    # Limit point at the origin needs the inverse-square coefficient >= 3/4.
    assert sp.Rational(35, 4) >= sp.Rational(3, 4)


def main():
    fourier_lapse_operator()
    print("L_N in Fourier space: OK")
    dnd_identity()
    print("D N D = L_N + 1/R: OK")
    scalar_radial_form()
    print("radial form (1/2R)[pF'' + 3F' - (mu+5/4)F/p + R^2 pF]: OK")
    liouville_form()
    print("Liouville form (1/8R)[d^2/dx^2 - (4 lambda + 35/4)/x^2 + 4R^2 x^2]: OK")


if __name__ == "__main__":
    main()
