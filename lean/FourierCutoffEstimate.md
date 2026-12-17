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

Completing the bound in Lean requires formalizing these estimates and
deriving the polar-profile hypotheses from the actual compactly supported
spacetime curvature smearing. The local pairing with the
given generator is a separate operator-identification step.
