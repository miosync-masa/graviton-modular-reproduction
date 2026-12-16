"""Draw the commutator-scaling and Weyl-residual figures of the manuscript.

  python figures/make_figures.py [--out DIR] [--format pdf|png|svg]

fig_commutator: analytic leading terms, R = 1 (no simulation).
fig_weyl_check: 64 seeded samples, from the functions of ../verify_weyl_flow.py.
Needs NumPy and Matplotlib.
"""

import argparse
from pathlib import Path
import sys

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import verify_weyl_flow as weyl  # noqa: E402

BLUE, ORANGE, GREEN = "#2166AC", "#C8501E", "#1B7F5C"
STYLE = {
    "font.family": "serif", "mathtext.fontset": "cm", "font.size": 9,
    "axes.labelsize": 9, "legend.fontsize": 8, "xtick.labelsize": 8, "ytick.labelsize": 8,
    "axes.spines.top": False, "axes.spines.right": False,
    "legend.frameon": False, "pdf.fonttype": 42, "savefig.dpi": 400,
}
SIZE = (4.5, 3.3)  # inches; the manuscript uses 0.72 of a 160 mm text width


def weyl_residuals(trials=64, seed=19):
    """Relative errors (dual, Einstein); same random stream as verify_weyl_flow.verify."""
    rng = np.random.default_rng(seed)
    dual, einstein = [], []
    for _ in range(trials):
        radius = rng.uniform(0.8, 3.2)
        direction = rng.normal(size=3)
        x = radius * rng.uniform(0.2, 1.7) * direction / np.linalg.norm(direction)
        lapse, a = (radius**2 - x @ x) / (2 * radius), -x / radius
        lie, tt, p_sum = np.zeros((2, 3, 3)), np.zeros((2, 3, 3)), np.zeros((3, 3))
        for _ in range(4):
            k = rng.normal(size=3)
            freq = rng.choice((-1, 1)) * np.linalg.norm(k)
            raw = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
            h = weyl.transverse_traceless(weyl.symmetrize(raw), k) * np.exp(1j * (k @ x))
            lie += weyl.geometric_flow(k, freq, h, lapse, a).real
            flow, p = weyl.hamiltonian_flow(k, freq, h, x, radius, lapse, a)
            tt += flow.real
            p_sum += p.real
        scale = np.abs(lie).max()
        dual.append(np.abs(tt - lie).max() / scale)
        tt[0] += p_sum / radius
        einstein.append(np.abs(tt - lie).max() / scale)
    return np.array(dual), np.array(einstein)


def commutator_figure():
    d = np.geomspace(10**-2.5, 10**-0.5, 200)
    beta, c1, c2, nu = 0.5, 2.0, 1.0, 0.0
    smooth = 24 / d**5
    jump = (24 + c2 * (60 * beta + 6 - 120 * nu)) / d**5
    kink = 30 * c1 / d**6
    fig, ax = plt.subplots(figsize=SIZE)
    ax.loglog(d, kink, "--", color=ORANGE, lw=1.8, label=r"kink, $\widetilde N=|N|$: $60/d^6$")
    ax.loglog(d, jump, "-.", color=GREEN, lw=1.8,
              label=r"second-derivative jump, $Rc_2=1$: $60/(Rd^5)$")
    ax.loglog(d, smooth, "-", color=BLUE, lw=1.8, label=r"$C^2$ continuation: $24/(Rd^5)$")
    ax.set_xlabel(r"probe separation across the sphere, $d/R$")
    ax.set_ylabel(r"$|[\dot{\mathcal{E}}_{nn}(f_d),\,\mathcal{E}_{nn}(g_d)]|\,/\,G\hbar$")
    ax.set_ylim(1e1, 4e17)
    ax.legend(loc="lower left")
    ax.text(0.98, 0.95, r"$Q_{\mathrm{dual}}$: exactly $0$", transform=ax.transAxes,
            ha="right", va="top", fontsize=8)
    fig.tight_layout()
    return fig


def weyl_figure(dual, einstein):
    n = np.arange(1, len(dual) + 1)
    fig, ax = plt.subplots(figsize=SIZE)
    ax.semilogy(n, einstein, "o", color=ORANGE, ms=3.6)
    ax.semilogy(n, dual, "s", color=BLUE, ms=3.4)
    ax.text(len(n) + 2.5, np.median(einstein), r"$Q_{\mathrm{Ein}}$", va="center")
    ax.text(len(n) + 2.5, np.median(dual), r"$Q_{\mathrm{dual}}$", va="center")
    ax.set_xlim(-1, len(n) + 11)
    ax.set_ylim(1e-17, 1e2)
    ax.set_xticks(range(0, len(n) + 1, 16))
    ax.set_xlabel("random four-wave TT sample")
    ax.set_ylabel("relative deviation from\nthe Weyl Lie derivative")
    fig.tight_layout()
    return fig


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--out", type=Path, default=Path(__file__).resolve().parent)
    parser.add_argument("--format", choices=("pdf", "png", "svg"), default="pdf")
    args = parser.parse_args(argv)
    args.out.mkdir(parents=True, exist_ok=True)
    dual, einstein = weyl_residuals()
    print(f"dual: max {dual.max():.3e}; Einstein: min {einstein.min():.5f}, "
          f"median {np.median(einstein):.5f}")
    # The figure must agree with the numbers quoted in the manuscript.
    if dual.max() > 1e-11:
        raise AssertionError("dual flow does not reproduce the Weyl Lie derivative")
    np.testing.assert_allclose([einstein.min(), np.median(einstein)], [0.01195, 0.1238], rtol=1e-3)
    with plt.rc_context(STYLE):
        figures = {"fig_commutator": commutator_figure(), "fig_weyl_check": weyl_figure(dual, einstein)}
        for name, fig in figures.items():
            path = args.out / f"{name}.{args.format}"
            fig.savefig(path)
            print("wrote", path)
    return figures


if __name__ == "__main__":
    main()
