# Analytic estimate for the invariant-flow cutoff

This is the mathematical estimate for the remaining physical inputs to
`kCore_truncate_tendsto_L2`. It is not a Lean verification of those inputs,
nor a proof of the local pairing with the conformal generator.

Write $r=|\xi|$, so the physical momentum radius is $p=2\pi r$. Suppose
$F(\xi)=p^{3/2}G(p,\xi/r)$, with $G$ smooth up to $p=0$ and rapidly
decreasing at infinity together with its radial and angular derivatives
through order two. Only this finite number of derivative bounds is needed.

Let $b$ denote the fixed unit-scale smooth bump and $s=n+1$.
The cutoff is $m_s(\xi)=b(\xi/s)(1-b(s\xi))$. On the support of a
nonzero first or second derivative of $b(a\xi)$, $a r\in[1,2]$.
The chain rule and bounded derivatives of $b$ therefore give
$|\partial^\alpha m_s|\le C_\alpha r^{-|\alpha|}$
for $1\le |\alpha|\le2$, uniformly in $s$, with $0\le m_s\le1$.
This uses only the plateau and compact support of the bump, not spherical
harmonics or a radial eigenvalue.

Put $W(\xi)=\Pi(\xi)p^{-1/2}F(\xi)$. In Cartesian coordinates
$\partial_j r=\xi_j/r$ and derivatives of $\xi/r$ of order $j$ are
$O(r^{-j})$. The same homogeneity bound holds for the direction-dependent
projector $\Pi$. The product and chain rules give
$|\partial^\alpha W|\le C r^{1-|\alpha|}$ for $r\le1$,
$|\alpha|\le2$. The same bounds, uniformly in $s$, hold with
$W$ replaced by $m_s W$. Both sets of derivatives decay faster than any
inverse power for $r\ge1$, uniformly in $s$ for the cut profiles.

The Cartesian differential expression between the two half-powers is
$(2R)^{-1}(R^2p^2+r^2\Delta_\xi+2\xi\cdot\nabla_\xi)$.
Its result on $W$ or $m_s W$ is $O(r)$ for $r\le1$:
the three terms are respectively $O(r^3), O(r), O(r)$.
The final projector is bounded and the remaining $p^{-1/2}$ gives
$O(r^{1/2})$. At infinity the full expressions are $O(r^{-N})$ for
arbitrary fixed $N$. Thus a single envelope, a constant times
$r^{1/2}\mathbf{1}_{r\le1}+r^{-3}\mathbf{1}_{r>1}$, dominates the uncut
image, each cut image and their differences (after increasing the
constant). It is square integrable in three dimensions.

The small-shell commutator estimate follows too. The commutator is
supported on the two transition shells. Its inner-shell pointwise bound
is $O(s^{-1/2})$, and that shell has volume $O(s^{-3})$, so its
**squared** L² norm there is $O(s^{-4})$. The outer shell contributes a
quantity tending to zero by rapid decay. Dominated convergence also
handles the part of the error coming from multiplying the uncut image
by $m_s-1$.

The cutoff derivative estimates and the implication from Cartesian
weighted-jet rates to graph convergence are formalized in
[`FourierCutoffBounds.lean`](FourierCutoffBounds.lean). The E/B formula and endpoint jet bounds are formalized in
[`CurvatureSmearing.lean`](CurvatureSmearing.lean), using
[`CurvatureCone.lean`](CurvatureCone.lean). [`CurvatureSpacetimeIntegral.lean`](CurvatureSpacetimeIntegral.lean) proves
the spacetime integration identity, including the Fourier sign and the
Lebesgue measure normalization. The local pairing with the conformal
generator remains separate.

## From spacetime curvature tests to the jet hypotheses (paper argument)

Use the paper's electric and magnetic equal-time smearing formulas and
the positive time translation $e^{itD}$. For compactly supported smooth
spacetime electric and magnetic tests $f,g$, denote their full Fourier
transforms by $\widehat f,\widehat g$ in the convention with negative
Fourier exponent. Put $q(\xi)=(-|\xi|,\xi)$, $\omega=\xi/|\xi|$, and let
$C(\omega)$ be the curl symbol divided by $p$. Time integration in the
equal-time formulas gives
$$
F(\xi)=p^{3/2}\bigl[
\Pi(\omega)\widehat f(q(\xi))
+i C(\omega)\Pi(\omega)\widehat g(q(\xi))\bigr].
$$
The negative sign in the temporal argument is from $e^{itD}$; reversing
the time-Fourier convention reverses that sign and leaves the estimate
unchanged. Here $f,g$ are the electric and magnetic component tests of the
curvature smear. The contraction and the curl symbol act on tensor
components, not on the frequency argument $q(\xi)$.

The full transforms are Schwartz. The first derivatives of $q$ are
bounded and its diagonal second derivatives are $O(r^{-1})$; also
$|q(\xi)|=\sqrt{2}\,r$ in the Euclidean norm (and $r$ in the
product sup norm used in Lean). The chain rule gives, for each restricted Schwartz
factor, bounded values and first derivatives at zero and second
derivatives $O(r^{-1})$. All three decay rapidly at infinity. Projectors
and the normalized curl are smooth functions of $\omega$, with first
and second Cartesian derivatives $O(r^{-1})$ and $O(r^{-2})$.
Multiplying by $p$ for $W$ gives the endpoint rates used by
`WeightedJet`: $O(r)$ at zero and, in particular, $O(r^{-2})$ at
infinity. The uncut input $F$ is square integrable by its $O(r^{3/2})$
behavior and its rapid decay. Finite complex linear combinations preserve
these estimates. The Lean cone theorem uses spacetime Fourier Schwartz
tensors as inputs and proves the endpoint estimates for this explicit E/B formula. The
separate graph theorem still takes the input L² and TT membership as
hypotheses.
