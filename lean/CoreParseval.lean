import Variation

/-! Parseval on Schwartz functions from Fourier inversion and the bilinear
Fourier-integral flip. No Plancherel theorem on a completed space is assumed. -/
noncomputable section

open scoped SchwartzMap FourierTransform RealInnerProductSpace ComplexConjugate
open MeasureTheory Filter Complex

namespace Graviton.SchwartzFourier

private theorem ft_conj_swap (f : Space → ℂ) (ξ : Space) :
    𝓕 (fun x => conj (f x)) ξ = conj (𝓕⁻ f ξ) := by
  rw [Real.fourierIntegral_eq', Real.fourierIntegralInv_eq', ← integral_conj]
  apply integral_congr_ae
  filter_upwards [] with x
  simp [smul_eq_mul, ← Complex.exp_conj, map_mul, map_ofNat, Complex.conj_I, mul_neg]

private theorem integrable_prod_conj (f g : SMap) :
    Integrable (fun x : Space => g x * conj (f x)) volume := by
  refine (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (intoL2 f) (intoL2 g)).congr ?_
  filter_upwards [f.coeFn_toLp 2 volume, g.coeFn_toLp 2 volume] with x hf hg
  change inner ℂ (intoL2 f x) (intoL2 g x) = _
  rw [show intoL2 f x = f x from hf, show intoL2 g x = g x from hg, RCLike.inner_apply]

/-- Fourier preserves the actual real L² pairing on Schwartz functions. -/
theorem pairing_ft (f g : SMap) : pairing (ft f) (ft g) = pairing f g := by
  let j : Space → ℂ := fun x => conj (ft f x)
  have hj : Integrable j := Complex.conjCLE.toContinuousLinearMap.integrable_comp (ft f).integrable
  have hflip : (innerₗ Space).flip = innerₗ Space := by
    ext x y
    exact real_inner_comm x y
  have hbij : Continuous (fun p : Space × Space => innerₗ Space p.1 p.2) := by
    change Continuous (fun p : Space × Space => ⟪p.1, p.2⟫)
    fun_prop
  have hF := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := innerₗ Space) (μ := (volume : Measure Space)) (ν := (volume : Measure Space)) Real.continuous_fourierChar hbij
      g.integrable hj
  rw [hflip] at hF
  change (∫ x : Space, ft g x * conj (ft f x)) = (∫ x : Space, g x * (𝓕 j) x) at hF
  have hconv (x : Space) : 𝓕 j x = conj (f x) := by
    rw [show j = (fun y => conj (ft f y)) from rfl, ft_conj_swap]
    have hfi : Integrable (𝓕 (f : Space → ℂ)) := (ft f).integrable
    change conj (𝓕⁻ (𝓕 (f : Space → ℂ)) x) = _
    rw [f.integrable.fourier_inversion hfi f.continuous.continuousAt]
  simp only [hconv] at hF
  simp only [pairing_integral, Complex.inner]
  calc
    _ = Complex.reCLM (∫ x : Space, ft g x * conj (ft f x)) :=
      Complex.reCLM.integral_comp_comm (integrable_prod_conj (ft f) (ft g))
    _ = Complex.reCLM (∫ x : Space, g x * conj (f x)) := congrArg Complex.reCLM hF
    _ = _ := (Complex.reCLM.integral_comp_comm (integrable_prod_conj f g)).symm

#print axioms pairing_ft


private def contraction (A S : Tensor ℂ) : ℂ :=
  sum3 (fun i => sum3 (fun j => S i j * A i j))

private theorem contraction_project (A S : Tensor ℂ) (n : Vec ℂ)
    (hr : ∀ i, row A n i = 0) (hc : ∀ j, col A n j = 0) (ht : tr A = 0) :
    contraction A (project n S) = contraction A S := by
  have he : contraction A (project n S) =
      contraction A S - sum3 (fun j => col A n j * col S n j)
        - sum3 (fun i => row A n i * row S n i)
        + scalar A n * scalar S n
        - (tr A - scalar A n) * (tr S - scalar S n) / 2 := by
    simp [contraction, project, sum3, scalar, row, col, dot, tr, delta]
    ring
  have hz : scalar A n = 0 := by simp [scalar, dot, sum3, hr]
  rw [he]
  simp [hr, hc, ht, hz, sum3]

private theorem conjVecTT (A : Tensor ℂ) (n : Vec ℂ)
    (hn : ∀ i, conj (n i) = n i)
    (hr : ∀ i, row A n i = 0) (hc : ∀ j, col A n j = 0) (ht : tr A = 0) :
    (∀ i, row (fun i j => conj (A i j)) n i = 0) ∧
    (∀ j, col (fun i j => conj (A i j)) n j = 0) ∧
    tr (fun i j => conj (A i j)) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    simpa only [row, dot, sum3, map_add, map_mul, hn, map_zero] using congrArg conj (hr i)
  · intro j
    simpa only [col, dot, sum3, map_add, map_mul, hn, map_zero] using congrArg conj (hc j)
  · simpa only [tr, sum3, map_add, map_zero] using congrArg conj ht

private theorem integral_sum3 (f : Axis → Space → ℝ) (hf : ∀ i, Integrable (f i)) :
    (∫ x, sum3 (fun i => f i x)) = sum3 (fun i => ∫ x, f i x) := by
  simp only [sum3]
  change (∫ x, (f .x + f .y) x + f .z x) = _
  rw [integral_add ((hf .x).add (hf .y)) (hf .z)]
  exact congrArg (fun a => a + ∫ x, f .z x) (integral_add (hf .x) (hf .y))

private theorem integrable_real_inner (f g : SMap) :
    Integrable (fun x : Space => ⟪f x, g x⟫) := by
  simp only [Complex.inner]
  exact Complex.reCLM.integrable_comp (integrable_prod_conj f g)

theorem tensorPair_fourier_integral (T U : CoreTensor) :
    tensorPair T U = ∫ ξ, sum3 (fun i => sum3 (fun j =>
      ⟪ftTensor (pack T).val ξ i j, ftTensor (pack U).val ξ i j⟫)) := by
  let f (i j : Axis) (ξ : Space) := ⟪ft (T i j).val ξ, ft (U i j).val ξ⟫
  have hInt (i j : Axis) : Integrable (f i j) :=
    integrable_real_inner (ft (T i j).val) (ft (U i j).val)
  have hf (i j : Axis) : (∫ x, f i j x) = vpair (T i j) (U i j) :=
    (pairing_integral _ _).symm.trans (pairing_ft _ _)
  have hsum (i : Axis) : Integrable (fun x => sum3 (fun j => f i j x)) := by
    unfold sum3
    exact ((hInt i .x).add (hInt i .y)).add (hInt i .z)
  rw [show (fun ξ => sum3 (fun i => sum3 (fun j =>
      ⟪ftTensor (pack T).val ξ i j, ftTensor (pack U).val ξ i j⟫))) =
      (fun ξ => sum3 (fun i => sum3 (fun j => f i j ξ))) from rfl]
  rw [integral_sum3 (fun i x => sum3 (fun j => f i j x)) hsum]
  have he (i : Axis) : (∫ x, sum3 (fun j => f i j x)) =
      sum3 (fun j => vpair (T i j) (U i j)) := by rw [integral_sum3 (f i) (hInt i)]; simp only [hf]
  simp only [he]
  rfl

/-- The TT projector can be removed from the second slot when the first slot
is TT. This is actual spatial L² orthogonality, not a mode-only interface. -/
theorem tensorPair_projector (T U : CoreTensor) (hT : TT (pack T).val) :
    tensorPair T (ballProjector U) = tensorPair T U := by
  rw [tensorPair_fourier_integral, tensorPair_fourier_integral]
  apply integral_congr_ae
  filter_upwards [] with ξ
  have hproj (i j : Axis) : ftTensor (pack (ballProjector U)).val ξ i j =
      project (unitDirection ξ) (ftTensor (pack U).val ξ) i j := by
    unfold ballProjector
    rw [pack_unpack, projectPosition_symbol]
  simp only [hproj]
  by_cases hξ : ξ = 0
  · subst ξ
    have hz (i j : Axis) : ftTensor (pack T).val 0 i j = 0 :=
      ftV_zero_at_origin (T i j)
    simp only [hz, inner_zero_left, sum3, add_zero]
  · let A := ftTensor (pack T).val ξ
    let S := ftTensor (pack U).val ξ
    let n := unitDirection ξ
    obtain ⟨_, hr, hc, ht⟩ := ft_TT (pack T).val ξ n (frequencyScale ξ)
      (frequencyScale_ne_zero ξ hξ) (normalized_symbol ξ hξ) hT
    have hn (i : Axis) : conj (n i) = n i := by simp [n, unitDirection]
    obtain ⟨hr', hc', ht'⟩ := conjVecTT A n hn hr hc ht
    have he := congrArg Complex.re (contraction_project (fun i j => conj (A i j)) S n hr' hc' ht')
    change sum3 (fun i => sum3 (fun j => ⟪A i j, project n S i j⟫)) =
      sum3 (fun i => sum3 (fun j => ⟪A i j, S i j⟫))
    simpa only [contraction, sum3, Complex.add_re, Complex.inner] using he

theorem tensorPair_projector_left (T U : CoreTensor) (hT : TT (pack T).val) :
    tensorPair (ballProjector U) T = tensorPair U T := by
  have hsym (A B : CoreTensor) : tensorPair A B = tensorPair B A := by
    have hh (i j : Axis) : vpair (A i j) (B i j) = vpair (B i j) (A i j) :=
      pairing_comm _ _
    simp only [tensorPair, hh]
  rw [hsym (ballProjector U) T, tensorPair_projector T U hT, hsym T U]

#print axioms tensorPair_projector

end Graviton.SchwartzFourier
