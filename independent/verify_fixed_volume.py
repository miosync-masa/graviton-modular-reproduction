"""Independent check of the fixed-volume identity (Proposition 7.1, momentum part) and an energy bound.

1. For a conformally flat maximal slice gamma = (1 + u)^4 delta with Delta u = -rho/8,
   the combination (-A_2 + 2 V_2/R)/(8 pi G) equals kappa int_B N rho, where
   rho stands for |P|^2 and N = (R^2 - r^2)/(2R). Checked for a family of radial
   profiles by direct radial integration (A_2 = 4 oint u, V_2 = 6 int_B u).
2. Supplementary: Pinsker plus the triangle inequality give mean relative entropy >= d^2/2
   for two branches at trace distance d; Longo's bound S <= 2 pi r E/(hbar c) then
   gives mean energy >= hbar c d^2/(4 pi r).
"""

import numpy as np
from scipy import integrate


def radial_solution(rho, R, r_max):
    """Decaying solution of Delta u = -rho/8 for a radial source supported in r < r_max."""
    def enclosed(r):
        return integrate.quad(lambda s: rho(s) * s**2, 0, r, limit=200)[0]
    total = enclosed(r_max)

    def u(r):
        # u(r) = (1/8)[ (1/r) int_0^r rho s^2 ds + int_r^inf rho s ds ]
        inner = enclosed(min(r, r_max)) / r if r > 0 else 0.0
        outer = integrate.quad(lambda s: rho(s) * s, r, r_max, limit=200)[0] if r < r_max else 0.0
        return (inner + outer) / 8
    return u, total


def check_profile(rho, R, r_max):
    u, _ = radial_solution(rho, R, r_max)
    A2 = 4 * 4 * np.pi * R**2 * u(R)
    V2 = 6 * integrate.quad(lambda r: 4 * np.pi * r**2 * u(r), 1e-9, R, limit=200)[0]
    lhs = (-A2 + 2 * V2 / R) / (8 * np.pi)           # units with G = 1
    N = lambda r: (R**2 - r**2) / (2 * R)
    rhs = integrate.quad(lambda r: N(r) * rho(r) * 4 * np.pi * r**2, 0, min(R, r_max),
                         limit=200)[0] / (16 * np.pi)
    return lhs, rhs


def pinsker_longo():
    rng = np.random.default_rng(0)
    for _ in range(1000):
        d = rng.uniform(0, 1)
        D0 = rng.uniform(0, 1)
        D1 = max(d - D0, rng.uniform(0, 1))       # triangle inequality d <= D0 + D1
        mean_S = (2 * D0**2 + 2 * D1**2) / 2      # Pinsker S >= 2 D^2
        assert mean_S >= d**2 / 2 - 1e-12
        r = rng.uniform(0.1, 3)
        mean_E = mean_S / (2 * np.pi * r)         # Longo, hbar = c = 1
        assert mean_E >= d**2 / (4 * np.pi * r) - 1e-12


def main():
    R = 1.0
    profiles = {
        "inside, Gaussian": (lambda r: np.exp(-((r - 0.4) / 0.15)**2), 1.0),
        "inside, shell near corner": (lambda r: np.exp(-((r - 0.9) / 0.03)**2), 1.0),
        "straddling the sphere": (lambda r: np.exp(-((r - 1.0) / 0.2)**2), 2.0),
    }
    for name, (rho, r_max) in profiles.items():
        lhs, rhs = check_profile(rho, R, r_max)
        np.testing.assert_allclose(lhs, rhs, rtol=1e-6)
        print(f"{name:28s} (-A2+2V2/R)/8piG = {lhs:.10f}, kappa int_B N rho = {rhs:.10f}")
    pinsker_longo()
    print("Pinsker + triangle + Longo: mean energy >= hbar c d^2/(4 pi r): OK")


if __name__ == "__main__":
    main()
