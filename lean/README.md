# Section 5 formalization

This directory formalizes the algebraic and differential parts of the first two identities of Lemma 5.1. It uses only Lean core. The pinned toolchain is selected by Elan when run from this directory:

```sh
cd lean
lean -o Section5.olean Section5.lean
LEAN_PATH=. lean Differential.lean
```

- `Section5.lean`: the explicit matrix TT projector, linearity and idempotence, the kernel for symmetric longitudinal modes, the Levi-Civita contraction, and the electric product identity on jets.
- `Differential.lean`: three commuting derivations on a commutative ring. The output of the corrected weighted Laplacian is proved symmetric, divergence-free and trace-free (`correctedL_TT`). The electric remainder is derived from those same derivations, not from a separately prescribed jet: the Laplacian product rule contributes +3c T, the symmetric-gradient correction contributes −2c T, and the result is the local expression plus c T. The theorem `electric_remainder_TT` proves that this whole result is TT.
- `projected_weightedL` and `projected_electric` conclude the projected equations assuming only the structural projector laws (additivity, fixes TT, annihilates symmetric gradients). `mode_projected_electric` instead uses the explicit matrix projector of `Section5.lean`, given the three transform laws in `Mode`.

The remaining analytic step is to instantiate the interfaces on the concrete Schwartz core: prove the TT and symmetric-gradient Fourier-symbol identifications, the commutation of the projector with the Laplacian, and the required support/domain facts. In particular, the verified projected electric formula here has the Laplacian **inside** the projection. The magnetic identity, Hamiltonian flow, and modular theorem are not claimed at this stage.

The commands above were tested with Lean 4.24.0. The printed axiom checks list only `propext`, `Classical.choice`, and `Quot.sound`. There are no admitted proofs or Hilbert-space or modular-theoretic axioms.
