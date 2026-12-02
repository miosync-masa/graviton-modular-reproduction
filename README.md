# Free-graviton modular flow in a ball

This repository collects the computational checks for the manuscript in
`paper/` (Zenodo record [10.5281/zenodo.24706813](https://doi.org/10.5281/zenodo.24706813)). The main
experiments compare the signed full-space TT charge with the conformal flow of
the free radiative Weyl algebra in a round Minkowski diamond. They use c = 1.

## Reproduce

Python 3.9 or later and NumPy are sufficient for the main and supplementary checks.

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
python run_checks.py
```

Run only the two checks for the modular-charge theorem with
`python run_checks.py --core-only`. The independent symbolic checks need SymPy
and SciPy: install `requirements-independent.txt` and run
`python run_checks.py --independent`. To repeat the original notebook trials,
install `requirements-archive.txt` and run `python run_checks.py --archive`.
The archived scripts retain their original printouts. The observer grid scans
can take several minutes. The runner exits with an error if a selected script
fails.

## Correspondence with the manuscript

| Script | Quantity reproduced | Expected output |
| --- | --- | --- |
| `experiments/verify_weyl_flow.py` | Electric and magnetic Weyl variations from the four-dimensional Lie derivative and the TT Hamilton equations (Theorem 4.1) | 64 seeded samples of four TT waves. Relative to the largest Lie-derivative component, the dual residual is below 8×10⁻¹⁶ (6.53×10⁻¹⁶ with NumPy 2.5); the Einstein residual has minimum 0.01195 and median 0.12383. The script fails if the dual residual exceeds 10⁻¹¹ or if no sample exposes the Einstein mismatch. |
| `experiments/verify_quadratic_charge.py` | The signed full-space gradient-minus-curl identity and the separated curvature commutator (Eq. (4.4) and Corollary 5.1) | The charge difference divided by `−‖Z‖²/R` is 1, after stripping the common factor `1/(16πG)`. The separated commutator divided by `i G ħ` is `-24/(R d⁵)`. |
| `experiments/pp_maximal_diamond_check.py` | Perturbative area and maximal-volume comparison for polynomial pp-wave profiles (supplementary; not used in the manuscript's proofs) | For the constant profile and `R=1`, `−A₂+2V₂ = 4π/135` and `8πG Q_mod,rad = −16π/315`. The latter is the cone radiation integral used in the notebook comparison. |
| `experiments/york_pp_lapse.py` | Polynomial York-clock comparison for the constant pp wave (supplementary) | The coefficient of the relative slope correction is `−1/189`. |
| `independent/verify_radial_operator.py` | Appendix A: the Fourier form of `L_N`, `D N D = L_N + 1/R`, the radial form with `5/4`, and the Liouville form with `35/4` | Four symbolic identities print `OK`. The radial form is checked in a scalar angular channel; on the TT bundle `λ` is the projected angular eigenvalue. |
| `independent/verify_boundary_kernel.py` | Section 5: the TT Hessian kernel of curl, its one-sided terms, the cancellation between the electric and dual canonical potentials, and the separated kernel | `∫‖H‖² = 8πR⁵/5`, `∮‖n·H‖² = 16πR⁴/5`, `H_nn = 6R n_x n_y n_z`; the sphere term divided by `πR⁵` is `−8/5`; `∂₁⁴(1/r) = 24/d⁵`. |
| `independent/verify_fixed_volume.py` | Eq. (5.1) by radial integration of the Hamiltonian constraint, and the record-energy bound at the end of Section 3 | `(−A₂+2V₂/R)/8πG` equals `κ∫_B N‖P‖²` for interior, near-corner and straddling profiles. |
| `figures/make_figures.py` | The commutator-scaling and Weyl-residual figures | `fig_commutator.pdf` from the analytic leading terms of the commutator; `fig_weyl_check.pdf` from the same 64 samples as `verify_weyl_flow.py`. Requires Matplotlib (included in `requirements-independent.txt`). |
| `archive/` | Original observer, ADM and corner trials from `area19.zip` and `area19jk.zip` | Original notebook outputs, including symbolic and discretized exploratory checks. |

The Fourier-grid check uses a real-space polynomial weight on the full slice,
including the complement of the ball. The pp-wave calculation is a separate
geometric comparison on a perturbative diamond. The operator-domain,
self-adjointness and modular-identification arguments are analytic in the
manuscript. The entropy logarithm `−61/45` is taken from the free-graviton
mutual-information calculation of Benedetti and Casini
([arXiv:1908.01800](https://arxiv.org/abs/1908.01800)).

## Manuscript

`paper/causal-diamond-response.tex` is the standalone source of the manuscript.
Compile it twice with `pdflatex`.

## Provenance

The two `experiments/verify_*.py` scripts were written for this bundle. The
polynomial pp-wave and York-clock scripts are the existing independent checks.
The `independent/` scripts were written separately as cross-checks of the
analytic steps; they do not import the other scripts. The archive entries
preserve the source calculations. The identical `edge.py` entry
is shared between the two source archives. In `audit19.py`, the NumPy 1.26
spelling `np.trapz` is used for the original trapezoidal integration.
