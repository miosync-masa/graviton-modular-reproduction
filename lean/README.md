# Section 5 formalization seed

This branch begins the formalization of Lemma 5.1 in the graviton paper. It uses Lean core only; the toolchain is pinned in this directory. With Elan installed:

```sh
cd lean
lean Section5.lean
```

## What is checked

- The explicit three-dimensional transverse-traceless projector is linear, sends symmetric tensors to transverse-traceless symmetric tensors, fixes that subspace, and is idempotent. It kills a symmetric longitudinal tensor in the same unit Fourier direction.
- The Levi-Civita contraction underlying the curl calculation is checked for all indices.
- At the level of algebraic jets, with Hessian of the lapse equal to `-c I` and Laplacian equal to `-3c`, the Laplacian product rule contributes `+3c T` and the symmetric-gradient correction contributes `-2c T`. The surviving undifferentiated term is `+c T`, with `c = 1/R` for the ball. This theorem is over a characteristic-zero field; it is not a numerical test on sampled rational inputs.

The file does not identify position-space jets with a Fourier-mode tensor. In particular, the proof does not yet show that the corrected differential expression is TT on the stated Schwartz core or that the actual Fourier transform carries the symmetric gradient to the longitudinal tensors used here. These are the next steps for the projected electric identity. The magnetic identity, Hamiltonian flow, operator domains, and modular theorem are outside this milestone.

The printed axiom checks on the main declarations list only Lean's standard logical axioms; there are no admitted proofs or additional physical axioms in this file.
