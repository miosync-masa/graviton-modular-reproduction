import OneParticleCore

/-! Completion of Lemma 6.1 on the real phase space. Position-space reality
is represented in Fourier space by the Hermitian condition F(−ξ) = conj F(ξ). -/

noncomputable section

open scoped SchwartzMap FourierTransform RealInnerProductSpace ComplexConjugate
open Complex Graviton.Axis MeasureTheory

namespace Graviton.SchwartzFourier

/-- Reality of the position-space Schwartz function. -/
def RealSchwartz (f : SMap) : Prop := ∀ u, conj (f u) = f u

/-- Reality of every position-space tensor component. -/
def RealTensor (T : CoreTensor) : Prop := ∀ i j, RealSchwartz (T i j).val

theorem realSchwartz_iff_ft (f : SMap) :
    RealSchwartz f ↔ ∀ ξ, conj (ft f (-ξ)) = ft f ξ := by
  constructor
  · intro h ξ
    have hc : (fun u => conj (f u)) = (f : Space → ℂ) := funext h
    have hs := ft_conj_swap (f : Space → ℂ) ξ
    rw [hc, Real.fourierIntegralInv_eq_fourierIntegral_neg] at hs
    exact hs.symm
  · intro h u
    let F := ft f
    have hf : 𝓕⁻ (F : Space → ℂ) u = f u :=
      f.integrable.fourier_inversion F.integrable f.continuous.continuousAt
    have hs := ft_conj_swap (F : Space → ℂ) u
    rw [hf] at hs
    have hc : (fun ξ => conj (F ξ)) = ((F : Space → ℂ) ∘ Neg.neg) := by
      funext ξ
      simpa only [neg_neg] using h (-ξ)
    rw [hc] at hs
    change 𝓕 (fun ξ => F (-ξ)) u = conj (f u) at hs
    rw [← Real.fourierIntegralInv_eq_fourierIntegral_comp_neg, hf] at hs
    exact hs.symm

theorem dPower_real (a : ℝ) (f : V) (hf : RealSchwartz f.val) :
    RealSchwartz (dPower a f).val := by
  apply (realSchwartz_iff_ft _).2
  intro ξ
  rw [ft_dPower, ft_dPower, map_mul, (realSchwartz_iff_ft _).1 hf ξ]
  simp [powerSymbol, kNorm]

theorem tensorPower_real (a : ℝ) (T : CoreTensor) (hT : RealTensor T) :
    RealTensor (tensorPower a T) := fun i j => dPower_real a (T i j) (hT i j)

private theorem partial_real (i : Axis) (f : SMap) (hf : RealSchwartz f) :
    RealSchwartz (partialD i f) := by
  intro u
  have hc : ((conjCLE : ℂ →L[ℝ] ℂ) ∘ (f : Space → ℂ)) = f := funext hf
  have hd := (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp u (f.differentiable u).hasFDerivAt
  rw [hc] at hd
  exact (congrArg (fun A : Space →L[ℝ] ℂ => A (basis i)) hd.fderiv).symm

private theorem lapse_real (R : ℝ) (hR : R ≠ 0) (f : SMap) (hf : RealSchwartz f) :
    RealSchwartz (lapseMul R f) := by
  intro u
  rw [lapseMul_radial R hR]
  simp [map_mul, hf u, map_ofNat]

theorem metricLin_real (R : ℝ) (hR : R ≠ 0) (f : V) (hf : RealSchwartz f.val) :
    RealSchwartz (metricLin R hR f).val := by
  have h (i : Axis) := partial_real i _ (lapse_real R hR _ (partial_real i _ hf))
  intro u
  change conj (-(partialD x (lapseMul R (partialD x f.val)) +
    partialD y (lapseMul R (partialD y f.val)) +
    partialD z (lapseMul R (partialD z f.val))) u) = _
  change _ = (- (partialD x (lapseMul R (partialD x f.val)) +
    partialD y (lapseMul R (partialD y f.val)) +
    partialD z (lapseMul R (partialD z f.val)))) u
  simp only [SchwartzMap.neg_apply, SchwartzMap.add_apply, map_neg, map_add, h x u, h y u, h z u]

private theorem project_neg_dir (n : Vec ℂ) (S : Tensor ℂ) (i j : Axis) :
    project (fun a => -n a) S i j = project n S i j := by
  simp only [project, tr, scalar, col, row, dot, sum3]
  ring

private theorem project_conj (n : Vec ℂ) (S : Tensor ℂ) (hn : ∀ a, conj (n a) = n a) (i j : Axis) :
    conj (project n S i j) = project n (fun a b => conj (S a b)) i j := by
  have hd : conj (delta (K := ℂ) i j) = delta i j := by
    unfold delta
    split <;> simp
  simp only [project, tr, scalar, col, row, dot, sum3, map_add, map_sub, map_mul, map_div₀,
    map_ofNat, hn, hd]

theorem ballProjector_real (T : CoreTensor) (hT : RealTensor T) :
    RealTensor (ballProjector T) := by
  intro i j
  apply (realSchwartz_iff_ft _).2
  intro ξ
  rw [modeProject_core, modeProject_core]
  have hn (a : Axis) : conj (unitDirection (-ξ) a) = unitDirection (-ξ) a := by
    simp [unitDirection]
  rw [project_conj _ _ hn]
  have ht (a b : Axis) : conj (ft (T a b).val (-ξ)) = ft (T a b).val ξ :=
    (realSchwartz_iff_ft _).1 (hT a b) ξ
  simp only [ht]
  have hnd : unitDirection (-ξ) = fun a => -unitDirection ξ a := by
    funext a
    simp [unitDirection, neg_div]
  rw [hnd, project_neg_dir]

theorem kCore_real (R : ℝ) (hR : R ≠ 0) (T : CoreTensor) (hT : RealTensor T) :
    RealTensor (kCore R hR T) := by
  unfold kCore
  apply tensorPower_real
  apply ballProjector_real
  intro i j
  exact metricLin_real R hR _
    (ballProjector_real _ (tensorPower_real _ T hT) i j)

private theorem vpair_add_r (f g h : V) : vpair f (g + h) = vpair f g + vpair f h :=
  pairing_add_right _ _ _
private theorem vpair_add_l (f g h : V) : vpair (f + g) h = vpair f h + vpair g h :=
  pairing_add_left _ _ _

private theorem vpair_smul_I (f g : V) : vpair (I • f) (I • g) = vpair f g := by
  unfold vpair
  rw [pairing_integral, pairing_integral]
  apply integral_congr_ae
  filter_upwards [] with u
  change ⟪(I • f.val) u, (I • g.val) u⟫ = ⟪f.val u, g.val u⟫
  simp only [Complex.inner, SchwartzMap.smul_apply, smul_eq_mul, map_mul, Complex.conj_I]
  congr 1
  linear_combination (-g.val u * conj (f.val u)) * Complex.I_sq

private theorem vpair_I_of_real (f g : V) (hf : RealSchwartz f.val) (hg : RealSchwartz g.val) :
    vpair f (I • g) = 0 := by
  unfold vpair
  rw [pairing_integral]
  change (∫ u, ⟪f.val u, (I • g.val) u⟫) = 0
  have hh (u : Space) : ((I • g.val) u * conj (f.val u)).re = 0 := by
    have gr : (g.val u).im = 0 := by
      have h := congrArg Complex.im (hg u)
      simp only [Complex.conj_im] at h
      linarith
    have fr : (f.val u).im = 0 := by
      have h := congrArg Complex.im (hf u)
      simp only [Complex.conj_im] at h
      linarith
    simp [SchwartzMap.smul_apply, smul_eq_mul, hf u, Complex.mul_re, Complex.mul_im, gr, fr]
  simp only [Complex.inner, hh, integral_zero]

private theorem vpair_I_left_of_real (f g : V)
    (hf : RealSchwartz f.val) (hg : RealSchwartz g.val) : vpair (I • f) g = 0 :=
  (pairing_comm _ _).trans (vpair_I_of_real g f hg hf)

private theorem vpair_real_scale_both (c : ℝ) (f g : V) :
    vpair ((c : ℂ) • f) ((c : ℂ) • g) = c^2 * vpair f g := by
  have hs (u v : V) : vpair u v = vpair v u := pairing_comm _ _
  rw [vpair_real_smul, hs ((c : ℂ) • f) g, vpair_real_smul, hs g f]
  ring

private theorem vpair_real_scale_left (c : ℝ) (f g : V) :
    vpair ((c : ℂ) • f) g = c * vpair f g := by
  have hs (u v : V) : vpair u v = vpair v u := pairing_comm _ _
  rw [hs ((c : ℂ) • f) g, vpair_real_smul, hs g f]

/-- The diagonal and mixed parts are compared in the actual real L² pairing.
For real A,B and real KA,KB the imaginary cross terms vanish exactly. -/
private theorem pair_real_imag (c : ℝ) (A B KA KB : CoreTensor)
    (hA : RealTensor A) (hB : RealTensor B) (hKA : RealTensor KA) (hKB : RealTensor KB) :
    tensorPair ((c : ℂ) • A + I • B) ((c : ℂ) • KA + I • KB) =
      c^2 * tensorPair A KA + tensorPair B KB := by
  have hx (i j : Axis) := vpair_I_of_real (A i j) (KB i j) (hA i j) (hKB i j)
  have hy (i j : Axis) := vpair_I_left_of_real (B i j) (KA i j) (hB i j) (hKA i j)
  simp only [tensorPair, Pi.add_apply, Pi.smul_apply, vpair_add_r, vpair_add_l,
    vpair_real_scale_left, vpair_real_smul, hx, hy, vpair_smul_I,
    Graviton51.sum3]
  ring

/-- The one-particle energy is the classical Hamiltonian in the coordinate u. -/
theorem oneParticle_energy (R : ℝ) (hR : R ≠ 0) (κ : ℝ) (h P : CoreTensor)
    (hh : TT (pack h).val) (hP : TT (pack P).val) (hrh : RealTensor h) (hrP : RealTensor P) :
    κ * tensorPair (oneParticleCoordinate h P) (kCore R hR (oneParticleCoordinate h P)) =
      quadraticEnergy R hR κ h P := by
  let A := tensorPower (1 / 2) h
  let B := tensorPower (-1 / 2) P
  have hA : RealTensor A := tensorPower_real _ h hrh
  have hB : RealTensor B := tensorPower_real _ P hrP
  have hKA := kCore_real R hR A hA
  have hKB := kCore_real R hR B hB
  have hc : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
  have hp := pair_real_imag (1 / 2) A B _ _ hA hB hKA hKB
  rw [hc, show (1 / 2 : ℝ)^2 = 1 / 4 by norm_num] at hp
  change κ * tensorPair ((1 / 2 : ℂ) • A + I • B)
    (kCoreLinear R hR ((1 / 2 : ℂ) • A + I • B)) = _
  rw [map_add, map_smul, map_smul]
  change κ * tensorPair ((1 / 2 : ℂ) • A + I • B)
    ((1 / 2 : ℂ) • kCore R hR A + I • kCore R hR B) = _
  rw [hp]
  exact oneParticle_diagonal_energy R hR κ h P hh hP

/-- The same equality after u is scaled by √(κ/ħ), as in the paper. -/
theorem oneParticle_energy_normalized (R : ℝ) (hR : R ≠ 0) (κ ℏ : ℝ)
    (hκ : 0 ≤ κ) (hℏ : 0 < ℏ) (h P : CoreTensor)
    (hh : TT (pack h).val) (hP : TT (pack P).val) (hrh : RealTensor h) (hrP : RealTensor P) :
    let u := ((Real.sqrt (κ / ℏ) : ℝ) : ℂ) • oneParticleCoordinate h P
    ℏ * tensorPair u (kCore R hR u) = quadraticEnergy R hR κ h P := by
  let c := Real.sqrt (κ / ℏ)
  let u := oneParticleCoordinate h P
  change ℏ * tensorPair ((c : ℂ) • u) (kCoreLinear R hR ((c : ℂ) • u)) = _
  rw [map_smul]
  have he (T U : CoreTensor) : tensorPair ((c : ℂ) • T) ((c : ℂ) • U) =
      c^2 * tensorPair T U := by
    simp only [tensorPair, Pi.smul_apply, vpair_real_scale_both, Graviton51.sum3]
    ring
  rw [he, ← mul_assoc]
  have hs : ℏ * c^2 = κ := by
    dsimp only [c]
    rw [Real.sq_sqrt (div_nonneg hκ hℏ.le), mul_div_cancel₀ _ hℏ.ne']
  rw [hs]
  exact oneParticle_energy R hR κ h P hh hP hrh hrP

/-- The complex L² pairing, with the conjugate-linear slot first. -/
def tensorPairC (T U : CoreTensor) : ℂ :=
  Graviton51.sum3 (fun i => Graviton51.sum3 (fun j =>
    inner ℂ (intoL2 (T i j).val) (intoL2 (U i j).val)))

private theorem vpair_re (f g : V) :
    vpair f g = (inner ℂ (intoL2 f.val) (intoL2 g.val)).re := by
  unfold vpair pairing
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  exact Complex.reCLM.integral_comp_comm
    (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (intoL2 f.val) (intoL2 g.val))

theorem tensorPairC_re (T U : CoreTensor) : (tensorPairC T U).re = tensorPair T U := by
  simp only [tensorPairC, tensorPair, Graviton51.sum3, Complex.add_re, vpair_re]

private theorem tensorPairC_re_I (T U : CoreTensor) :
    (tensorPairC T (I • U)).re = -(tensorPairC T U).im := by
  simp only [tensorPairC, Graviton51.sum3, Pi.smul_apply]
  have h (f g : V) : inner ℂ (intoL2 f.val) (intoL2 ((I • g : V).val)) =
      I * inner ℂ (intoL2 f.val) (intoL2 g.val) := by
    change inner ℂ (intoL2 f.val) (intoL2 (I • g.val)) = _
    rw [map_smul, inner_smul_right]
  simp only [h, Complex.add_re, Complex.add_im, Complex.mul_re, I_re, I_im, zero_mul, one_mul,
    zero_sub]
  ring

private theorem tt_scalar (c : ℂ) (T : CoreTensor) (hT : TT (pack T).val) :
    TT (pack (c • T)).val := by
  change TT (fun i j => c • (T i j).val)
  refine ⟨fun i j => congrArg (fun f : SMap => c • f) (hT.1 i j), ?_, ?_⟩
  · intro j
    simp only [divergence, map_smul, ← smul_add]
    change c • divergence (pack T).val j = _
    rw [hT.2.1, smul_zero]
  · simp only [stressTrace, ← smul_add]
    change c • stressTrace (pack T).val = _
    rw [hT.2.2, smul_zero]

/-- Symmetry in the complex Hilbert pairing, not only its real part. -/
theorem kCore_complex_symmetric (R : ℝ) (hR : R ≠ 0) (T U : CoreTensor)
    (hT : TT (pack T).val) (hU : TT (pack U).val) :
    tensorPairC T (kCore R hR U) = tensorPairC (kCore R hR T) U := by
  apply Complex.ext
  · rw [tensorPairC_re, tensorPairC_re]
    exact kCore_symmetric R hR T U hT hU
  · have hU' := tt_scalar I U hU
    have h := kCore_symmetric R hR T (I • U) hT hU'
    have hk : kCore R hR (I • U) = I • kCore R hR U := map_smul (kCoreLinear R hR) I U
    rw [hk, ← tensorPairC_re, ← tensorPairC_re, tensorPairC_re_I, tensorPairC_re_I] at h
    linarith

theorem tensorPairC_conj (T U : CoreTensor) : conj (tensorPairC T U) = tensorPairC U T := by
  simp only [tensorPairC, Graviton51.sum3, map_add, inner_conj_symm]

private theorem tt_coordinate (R : ℝ) (hR : R ≠ 0) (h P : CoreTensor)
    (hh : TT (pack h).val) (hP : TT (pack P).val) :
    TT (pack (oneParticleCoordinate h P)).val := by
  let A : CoreTensor := (1 / 2 : ℂ) • tensorPower (1 / 2) h
  let B : CoreTensor := I • tensorPower (-1 / 2) P
  have ha := (pack_TT R hR A).mpr (tt_scalar (1 / 2) _ (tensorPower_TT _ _ hh))
  have hb := (pack_TT R hR (-B)).mpr (by
    rw [← neg_one_smul ℂ B]
    exact tt_scalar (-1) B (tt_scalar I _ (tensorPower_TT _ _ hP)))
  apply (pack_TT R hR _).mp
  change Graviton51.IsTT (ballOps R hR) (A + B)
  rw [← sub_neg_eq_add]
  exact tt_sub R hR _ _ ha hb

/-- The exact complex inner-product version of the unscaled energy equality. -/
theorem oneParticle_energy_complex (R : ℝ) (hR : R ≠ 0) (κ : ℝ) (h P : CoreTensor)
    (hh : TT (pack h).val) (hP : TT (pack P).val) (hrh : RealTensor h) (hrP : RealTensor P) :
    let u := oneParticleCoordinate h P
    (κ : ℂ) * tensorPairC u (kCore R hR u) = (quadraticEnergy R hR κ h P : ℂ) := by
  let u := oneParticleCoordinate h P
  have hu := tt_coordinate R hR h P hh hP
  have hc : conj (tensorPairC u (kCore R hR u)) = tensorPairC u (kCore R hR u) :=
    (tensorPairC_conj _ _).trans (kCore_complex_symmetric R hR u u hu hu).symm
  have hi : (tensorPairC u (kCore R hR u)).im = 0 := by
    have h := congrArg Complex.im hc
    simp only [Complex.conj_im] at h
    linarith
  apply Complex.ext
  · simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      tensorPairC_re] using oneParticle_energy R hR κ h P hh hP hrh hrP
  · change ((κ : ℂ) * tensorPairC u (kCore R hR u)).im = _
    simp [Complex.mul_im, hi]

#print axioms kCore_real
#print axioms oneParticle_energy
#print axioms oneParticle_energy_normalized
#print axioms oneParticle_energy_complex

end Graviton.SchwartzFourier
