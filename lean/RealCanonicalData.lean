import AnnularPhysicalOperator
import OneParticleReality

/-! Every complex annular TT datum has real canonical position and momentum
representatives. Conjugation reflects the annular Fourier support. -/
noncomputable section
open scoped SchwartzMap FourierTransform ComplexConjugate ContDiff
open Set Complex Graviton.Axis
namespace Graviton.SchwartzFourier

set_option maxHeartbeats 600000

private def reflectedConj (f : V) : SMap := by
  have hs : HasCompactSupport (fun ξ : Space => conj (ft f.val (-ξ))) := by
    obtain ⟨K,hK,_,hF⟩ := f.2
    apply ((hK.image continuous_neg).of_isClosed_subset isClosed_closure)
    apply closure_minimal _ (hK.image continuous_neg).isClosed
    intro ξ hξ
    by_contra ho
    exact hξ (by
      change conj (ft f.val (-ξ)) = 0
      rw [hF _ (fun h => ho ⟨-ξ,h,neg_neg ξ⟩), map_zero])
  exact hs.toSchwartzMap (Complex.conjCLE.toContinuousLinearMap.contDiff.comp
    ((ft f.val).smooth'.comp (contDiff_id.neg)))

def conjCore (f : V) : V := by
  let F := reflectedConj f
  refine ⟨(SchwartzMap.fourierTransformCLE ℂ).symm F, ?_⟩
  obtain ⟨K,hK,h0,hf⟩ := f.2
  refine ⟨Neg.neg '' K,hK.image continuous_neg, ?_, ?_⟩
  · rintro ⟨x,hx,he⟩
    exact h0 (by simpa [(neg_eq_zero.mp he)] using hx)
  · intro ξ hξ
    change ft ((SchwartzMap.fourierTransformCLE ℂ).symm F) ξ = _
    rw [show ft ((SchwartzMap.fourierTransformCLE ℂ).symm F) = F from
      (SchwartzMap.fourierTransformCLE ℂ).apply_symm_apply F]
    change conj (ft f.val (-ξ)) = 0
    rw [hf _ (fun h => hξ ⟨-ξ,h,neg_neg ξ⟩),map_zero]

theorem conjCore_apply (f : V) (q : Space) : (conjCore f).val q = conj (f.val q) := by
  change ((SchwartzMap.fourierTransformCLE ℂ).symm (reflectedConj f)) q = _
  rw [SchwartzMap.fourierTransformCLE_symm_apply]
  change 𝓕⁻ (fun ξ => conj (ft f.val (-ξ))) q = _
  rw [Real.fourierIntegralInv_eq_fourierIntegral_comp_neg]
  simp only [neg_neg]
  rw [ft_conj_swap]
  have hi : 𝓕⁻ (ft f.val : Space → ℂ) q = f.val q :=
    f.val.integrable.fourier_inversion (ft f.val).integrable f.val.continuous.continuousAt
  exact congrArg (fun z : ℂ => conj z) hi

private theorem conjCore_partial (f : V) (a : Axis) (q : Space) :
    (partialD a (conjCore f).val) q = conj ((partialD a f.val) q) := by
  have hh := (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp q (f.val.differentiable q).hasFDerivAt
  have he : ((conjCLE : ℂ →L[ℝ] ℂ) : ℂ → ℂ) ∘ (f.val : Space → ℂ) = ((conjCore f).val : Space → ℂ) :=
    (funext (conjCore_apply f)).symm
  rw [he] at hh
  simp only [partialD, directional, SchwartzMap.pderivCLM_apply, hh.fderiv,
    ContinuousLinearMap.comp_apply]
  rfl

def conjCoreTensor (u : CoreTensor) : CoreTensor := fun i j => conjCore (u i j)

theorem conjCoreTensor_TT (u : CoreTensor) (hu : TT (pack u).val) :
    TT (pack (conjCoreTensor u)).val := by
  refine ⟨?_,?_,?_⟩
  · intro i j
    ext q
    change (conjCore (u i j)).val q = (conjCore (u j i)).val q
    rw [conjCore_apply,conjCore_apply]
    exact congrArg (fun f : SMap => conj (f q)) (hu.1 i j)
  · intro j
    ext q
    change ((partialD x (conjCore (u x j)).val + partialD y (conjCore (u y j)).val +
      partialD z (conjCore (u z j)).val) : SMap) q = 0
    simp only [SchwartzMap.add_apply, conjCore_partial, ← map_add]
    change conj (divergence (pack u).val j q) = 0
    rw [hu.2.1]
    simp
  · ext q
    change ((conjCore (u x x)).val + (conjCore (u y y)).val + (conjCore (u z z)).val) q = 0
    simp only [SchwartzMap.add_apply, conjCore_apply, ← map_add]
    change conj (stressTrace (pack u).val q) = 0
    rw [hu.2.2]
    simp

def realCorePart (u : CoreTensor) : CoreTensor := (1/2 : ℂ) • (u + conjCoreTensor u)
def imagCorePart (u : CoreTensor) : CoreTensor := (-I/2 : ℂ) • (u - conjCoreTensor u)

private theorem realCorePart_real (u : CoreTensor) : RealTensor (realCorePart u) := by
  intro i j q
  change conj ((1/2 : ℂ) * ((u i j).val q + (conjCore (u i j)).val q)) =
    (1/2 : ℂ) * ((u i j).val q + (conjCore (u i j)).val q)
  simp [conjCore_apply, map_add, map_mul, map_ofNat]
  ring
private theorem imagCorePart_real (u : CoreTensor) : RealTensor (imagCorePart u) := by
  intro i j q
  change conj ((-I/2 : ℂ) * ((u i j).val q - (conjCore (u i j)).val q)) =
    (-I/2 : ℂ) * ((u i j).val q - (conjCore (u i j)).val q)
  simp [conjCore_apply, map_sub, map_mul, map_ofNat]
  ring

theorem real_imag_CoreTensor (u : CoreTensor) :
    realCorePart u + I • imagCorePart u = u := by
  funext i j
  apply Subtype.ext
  ext q
  change (1/2 : ℂ) * ((u i j).val q + (conjCore (u i j)).val q) +
    I * ((-I/2 : ℂ) * ((u i j).val q - (conjCore (u i j)).val q)) = _
  ring_nf
  simp [Complex.I_sq]
  ring

theorem exists_realCanonicalData (u : CoreTensor) (hu : TT (pack u).val) :
    ∃ h P : CoreTensor, TT (pack h).val ∧ TT (pack P).val ∧
      RealTensor h ∧ RealTensor P ∧ oneParticleCoordinate h P = u := by
  have hRe : TT (pack (realCorePart u)).val :=
    TT_pack_smul _ _ (annularTT.add_mem hu (conjCoreTensor_TT u hu))
  have hIm : TT (pack (imagCorePart u)).val :=
    TT_pack_smul _ _ (annularTT.sub_mem hu (conjCoreTensor_TT u hu))
  let h := tensorPower (-1/2) ((2 : ℂ) • realCorePart u)
  let P := tensorPower (1/2) (imagCorePart u)
  refine ⟨h,P,tensorPower_TT _ _ (TT_pack_smul (2 : ℂ) _ hRe),tensorPower_TT _ _ hIm,?_,
    tensorPower_real _ _ (imagCorePart_real u),?_⟩
  · apply tensorPower_real
    intro i j q
    change conj ((2 : ℂ) * (realCorePart u i j).val q) = _
    rw [map_mul, realCorePart_real u i j q, map_ofNat]
    rfl
  · change (1/2 : ℂ) • tensorPower (1/2) (tensorPower (-1/2) ((2 : ℂ) • realCorePart u)) +
        I • tensorPower (-1/2) (tensorPower (1/2) (imagCorePart u)) = u
    rw [tensorPower_composition, tensorPower_composition,
      show (1/2 : ℝ) + -1/2 = 0 by norm_num, show (-1/2 : ℝ) + 1/2 = 0 by norm_num,
      tensorPower_zero, tensorPower_zero, smul_smul]
    simpa only [show (1/2 : ℂ) * 2 = 1 by norm_num,one_smul] using real_imag_CoreTensor u

#print axioms exists_realCanonicalData

end Graviton.SchwartzFourier
