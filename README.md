# The vacuum modular generator of linearized gravity in a ball

[![DOI](https://zenodo.org/badge/github/1478830249.svg)](https://doi.org/10.5281/zenodo.25309282)

Computational checks for the manuscript in `paper/`:
M. Iizumi, *The Vacuum Modular Generator of Linearized Gravity in a Ball*.
The code is archived at [doi:10.5281/zenodo.25309282](https://doi.org/10.5281/zenodo.25309282)
(all versions).

The manuscript determines the modular generator of the free graviton vacuum for
a round ball in Minkowski space, as a quadratic form in transverse-traceless (TT)
canonical variables, and compares it with the quadratic Einstein charge. The
scripts check its identities and numerical statements. Units have c = 1.

## Reproduce

Python 3.9 or later.

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements-independent.txt
python run_checks.py --independent
python figures/make_figures.py
```

The first command after the installation runs nine scripts in about two minutes
and ends with `9 scripts completed`. It stops with an error if a check fails.

| Command | Runs | Needs |
| --- | --- | --- |
| `python run_checks.py --core-only` | the two NumPy checks of the main theorem and the commutator | `requirements.txt` |
| `python run_checks.py` | these and the two supplementary scripts | `requirements.txt` |
| `python run_checks.py --independent` | these and the symbolic and numerical checks in `independent/` | `requirements-independent.txt` |
| `python run_checks.py --archive` | the default scripts and the exploratory scripts in `archive/` | `requirements-archive.txt` |

## Correspondence with the manuscript

| Manuscript | Script | What is checked |
| --- | --- | --- |
| Proposition 4.1, Appendix C, Figure 3 | `experiments/verify_weyl_flow.py` | The curvature flow of the dual generator against the four-dimensional Lie derivative of the Weyl tensor, for 64 seeded samples of four TT waves. Dual relative residual below 8×10⁻¹⁶; Einstein residual with minimum 0.01195 and median 0.12383. |
| Lemma 5.1, Proposition 5.2 | `independent/verify_proof_steps.py` | Hamilton's equations reproduce the local Weyl flow, and the Einstein charge leaves the excess `P/R`. Exact arithmetic, with the TT projector applied explicitly to polynomial Fourier data, evaluated at a rational momentum. |
| Lemma 5.3 | `experiments/verify_quadratic_charge.py` | The gradient-minus-curl identity on a Fourier grid. The ratio to `-‖Z‖²/R` is 1. |
| Lemma 6.1, Proposition 6.2 | `independent/verify_radial_operator.py` | The Fourier form of `L_N`, `D N D = L_N + 1/R`, and the radial and Liouville forms. |
| Lemma A.1 | `independent/verify_proof_steps.py` | The angular eigenvalues `l(l+1)-2` with multiplicity `2(2l+1)`, numerically for l = 2, 3, 4. |
| Proposition 7.1, momentum part | `independent/verify_fixed_volume.py` | The fixed-volume identity for three radial profiles of `\|P\|²`, by direct integration of the constraint. |
| Proposition 7.1, metric part | `independent/verify_fixed_volume_electric.py` | The second-order scalar curvature and the identity with its sphere term, exactly, for one polynomial TT tensor. |
| End of Section 7 | `independent/verify_boundary_kernel.py` | The Hessian of `xyz` is TT and has vanishing curl, so `P` in the ball does not determine `Z` there. |
| Corollary 8.2 | `experiments/verify_quadratic_charge.py`, `independent/verify_boundary_kernel.py` | The coefficient `-24/(R d⁵)` of the commutator divided by `iGħ`, including the radial smearing. |
| Proposition 9.3, Appendix B | `independent/verify_proof_steps.py` | The coefficients `-30 c₁` and `-c₂(60β+6-120ν)`, derived from the TT symbol. |
| Figures 2 and 3 | `figures/make_figures.py` | Draws both figures. Figure 2 shows analytic leading terms; Figure 3 uses the samples of Appendix C. |

The table above describes the Python checks. The Lean development below gives a
separate, computer-checked route to the one-particle result. It does not
formalize the manuscript's full angular limit-point proof, the Schwartz
extension argument of Proposition 6.4, or the estimates of Lemma 9.2.

The last digits of the dual residual depend on the numerical environment.
`verify_weyl_flow.py` in the top folder is the same file as the one in
`experiments/`; `figures/make_figures.py` imports it.

## Lean formalization

The Lean 4 development in [`lean/`](lean/) checks the TT Hamiltonian
and Weyl-flow identities of §5 and a shorter route to the one-particle
operator identification of §6. On the annular TT Schwartz core it constructs
the self-adjoint closure of the concrete operator. With the §3 representation
inputs, the closure equals the normalized one-particle modular logarithm,
`−log(Δ₁)/(2π)`. The closure argument does not invoke Stone's theorem or an
angular limit-point classification.

With [elan](https://github.com/leanprover/elan) installed, run from the repository root:

```sh
cd lean
lake exe cache get
lake build
```

The toolchain and Mathlib revision are pinned. Verified with Lean 4.24.0:
2,827 build jobs, no `sorry`, and only `propext`, `Classical.choice`, and
`Quot.sound` in the final theorem's axiom report.

See the [Lean guide](lean/README.md) and
[modular identification notes](lean/ModularIdentification.md) for the exact
scope. Hislop's modular theorem, the physical local-net representation and
its covariance and density, and the modular logarithm's spectral derivative
are external inputs. The full Fock-space identification and §§7–9 are outside
this formalization.

## Supplementary and archived scripts

These are not used in the manuscript.

- `experiments/pp_maximal_diamond_check.py`: second-order area and maximal volume
  for polynomial pp-wave profiles.
- `experiments/york_pp_lapse.py`: a York-time comparison for the constant pp wave.
  The relative slope correction is `-1/189`.
- `independent/verify_fixed_volume.py` and `independent/verify_boundary_kernel.py`
  also contain an energy bound and a surface-term check from an earlier manuscript.
- `archive/`: exploratory scripts with their original printouts.

## Manuscript

`paper/` contains the source and its figures. In that folder, run
`pdflatex graviton-ball-revised.tex` three times.

## License

The code is released under the MIT License (see `LICENSE`). The license does not
cover the manuscript and its figures in `paper/`, which remain under the author's copyright.
