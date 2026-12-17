import Lemma51Core

/-! The genuine inverse of the negative Laplacian on the scalar annular core.
The multiplier's singularity at zero is harmless because every input has
Fourier transform identically zero on a neighborhood of zero. -/

noncomputable section

open scoped SchwartzMap ContDiff Topology
open Graviton.Axis Filter Set

namespace Graviton.SchwartzFourier

def negativeLapV (f : V) : V := -(dV .x (dV .x f) + dV .y (dV .y f) + dV .z (dV .z f))

theorem ft_negativeLapV (f : V) (ξ : Space) :
    ft (negativeLapV f).val ξ = waveNumberSq ξ * ft f.val ξ := by
  let T : STensor := fun _ _ => f.val
  exact ft_negativeLap T ξ .x .x

theorem ftV_injective : Function.Injective (fun f : V => ft f.val) := by
  intro f g h
  exact Subtype.ext ((SchwartzMap.fourierTransformCLE ℂ).injective h)

theorem ftV_zero_at_origin (f : V) : ft f.val 0 = 0 := by
  obtain ⟨K, _, hzero, hf⟩ := f.property
  exact hf 0 hzero

def inverseSymbol (ξ : Space) : ℂ := (waveNumberSq ξ)⁻¹

private theorem waveNumberSq_ne_zero (ξ : Space) (hξ : ξ ≠ 0) : waveNumberSq ξ ≠ 0 := by
  rw [waveNumberSq_norm]
  exact mul_ne_zero
    (pow_ne_zero 2 (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
    (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hξ)))

private theorem inverseSymbol_smooth (ξ : Space) (hξ : ξ ≠ 0) :
    ContDiffAt ℝ ∞ inverseSymbol ξ := by
  let s := fun x : Space => (2 * Real.pi)^2 * ‖x‖^2
  have hs : ContDiff ℝ ∞ s := by
    unfold s
    exact contDiff_const.mul (contDiff_norm_sq ℝ)
  have hne : s ξ ≠ 0 := mul_ne_zero
    (pow_ne_zero 2 (mul_ne_zero two_ne_zero Real.pi_ne_zero))
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ))
  have hi : ContDiffAt ℝ ∞ (fun x => (s x)⁻¹) ξ := hs.contDiffAt.inv hne
  have hc : ContDiffAt ℝ ∞ (fun x => ((s x)⁻¹ : ℝ)) ξ := hi
  have hh := Complex.ofRealCLM.contDiff.contDiffAt.comp ξ hc
  have he : inverseSymbol = fun x => (((s x)⁻¹ : ℝ) : ℂ) := by
    funext x
    simp [inverseSymbol, waveNumberSq_norm, s]
  rwa [he]

private def inverseFrequencyFun (f : V) (ξ : Space) :=
  inverseSymbol ξ * ft f.val ξ

private theorem inverseFrequency_smooth (f : V) :
    ContDiff ℝ ∞ (inverseFrequencyFun f) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  by_cases h : ξ = 0
  · subst ξ
    obtain ⟨K, hk, hz, hf⟩ := f.property
    have hnear : ∀ᶠ ξ : Space in 𝓝 0, ξ ∉ K :=
      hk.isClosed.isOpen_compl.mem_nhds hz
    have he : inverseFrequencyFun f =ᶠ[𝓝 0] fun _ => (0 : ℂ) := by
      filter_upwards [hnear] with ξ hξ
      simp only [inverseFrequencyFun, hf ξ hξ, mul_zero]
    exact contDiffAt_const.congr_of_eventuallyEq he
  · exact (inverseSymbol_smooth ξ h).mul ((ft f.val).smooth ⊤).contDiffAt

private theorem inverseFrequency_compact (f : V) :
    HasCompactSupport (inverseFrequencyFun f) := by
  obtain ⟨K, hk, _, hf⟩ := f.property
  apply hk.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hk.isClosed
  intro ξ hξ
  by_contra hn
  exact hξ (by simp only [inverseFrequencyFun, hf ξ hn, mul_zero])

def inverseFrequency (f : V) : SMap :=
  (inverseFrequency_compact f).toSchwartzMap (inverseFrequency_smooth f)

def inverseNegativeLap (f : V) : V := by
  let g := (SchwartzMap.fourierTransformCLE ℂ).symm (inverseFrequency f)
  have he : ft g = inverseFrequency f :=
    (SchwartzMap.fourierTransformCLE ℂ).apply_symm_apply _
  refine ⟨g, ?_⟩
  obtain ⟨K, hk, hzero, hf⟩ := f.property
  refine ⟨K, hk, hzero, fun ξ hξ => ?_⟩
  change ft g ξ = 0
  rw [he]
  change inverseSymbol ξ * ft f.val ξ = 0
  rw [hf ξ hξ, mul_zero]

theorem ft_inverseNegativeLap (f : V) (ξ : Space) :
    ft (inverseNegativeLap f).val ξ = inverseSymbol ξ * ft f.val ξ := by
  change ft ((SchwartzMap.fourierTransformCLE ℂ).symm (inverseFrequency f)) ξ = _
  have he : ft ((SchwartzMap.fourierTransformCLE ℂ).symm (inverseFrequency f)) =
    inverseFrequency f := (SchwartzMap.fourierTransformCLE ℂ).apply_symm_apply _
  rw [he]
  rfl

@[simp] theorem negativeLapV_inverse (f : V) : negativeLapV (inverseNegativeLap f) = f := by
  apply ftV_injective
  apply SchwartzMap.ext
  intro ξ
  rw [ft_negativeLapV, ft_inverseNegativeLap]
  by_cases hξ : ξ = 0
  · subst ξ
    rw [ftV_zero_at_origin f, mul_zero, mul_zero]
  · rw [inverseSymbol, ← mul_assoc, mul_inv_cancel₀ (waveNumberSq_ne_zero ξ hξ), one_mul]

@[simp] theorem inverse_negativeLapV (f : V) : inverseNegativeLap (negativeLapV f) = f := by
  apply ftV_injective
  apply SchwartzMap.ext
  intro ξ
  rw [ft_inverseNegativeLap, ft_negativeLapV]
  by_cases hξ : ξ = 0
  · subst ξ
    rw [ftV_zero_at_origin f, mul_zero, mul_zero]
  · rw [inverseSymbol, ← mul_assoc, inv_mul_cancel₀ (waveNumberSq_ne_zero ξ hξ), one_mul]

theorem negativeLapV_injective : Function.Injective negativeLapV :=
  Function.LeftInverse.injective inverse_negativeLapV

theorem ft_dV (i : Axis) (f : V) (ξ : Space) :
    ft (dV i f).val ξ = symbol (basis i) ξ * ft f.val ξ :=
  ft_directional f.val (basis i) ξ

theorem inverseNegativeLap_dV (i : Axis) (f : V) :
    inverseNegativeLap (dV i f) = dV i (inverseNegativeLap f) := by
  apply ftV_injective
  apply SchwartzMap.ext
  intro ξ
  rw [ft_inverseNegativeLap, ft_dV, ft_dV, ft_inverseNegativeLap]
  ring

def negativeLapLin : V →ₗ[ℂ] V where
  toFun := negativeLapV
  map_add' := by
    intro f g
    apply ftV_injective
    apply SchwartzMap.ext
    intro ξ
    rw [ft_negativeLapV]
    change waveNumberSq ξ * ft (f.val + g.val) ξ =
      ft ((negativeLapV f).val + (negativeLapV g).val) ξ
    simp only [map_add, SchwartzMap.add_apply, ft_negativeLapV]
    ring
  map_smul' := by
    intro c f
    apply ftV_injective
    apply SchwartzMap.ext
    intro ξ
    rw [ft_negativeLapV]
    change waveNumberSq ξ * ft (c • f.val) ξ = ft (c • (negativeLapV f).val) ξ
    simp only [map_smul, SchwartzMap.smul_apply, ft_negativeLapV, smul_eq_mul]
    ring

#print axioms negativeLapV_inverse
#print axioms inverse_negativeLapV
#print axioms inverseNegativeLap_dV


@[simp] theorem inverseNegativeLap_zero : inverseNegativeLap (0 : V) = 0 := by
  apply negativeLapV_injective
  rw [negativeLapV_inverse]
  exact (map_zero negativeLapLin).symm

theorem inverseNegativeLap_add (f g : V) :
    inverseNegativeLap (f + g) = inverseNegativeLap f + inverseNegativeLap g := by
  apply negativeLapV_injective
  change negativeLapV (inverseNegativeLap (f + g)) =
    negativeLapLin (inverseNegativeLap f + inverseNegativeLap g)
  rw [negativeLapV_inverse, map_add]
  change f + g = negativeLapV (inverseNegativeLap f) + negativeLapV (inverseNegativeLap g)
  simp only [negativeLapV_inverse]

/-- The inverse correction can be taken within TT, not just in the ambient core. -/
theorem inverseNegativeLap_TT (R : ℝ) (hR : R ≠ 0) (T : Graviton51.Tensor V)
    (hT : Graviton51.IsTT (ballOps R hR) T) :
    Graviton51.IsTT (ballOps R hR) (fun i j => inverseNegativeLap (T i j)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    rw [hT.symm i j]
  · have h := hT.trace
    simp only [Graviton51.sum3] at h ⊢
    rw [← inverseNegativeLap_add, ← inverseNegativeLap_add, h, inverseNegativeLap_zero]
  · intro j
    have h := hT.div j
    change Graviton51.sum3 (fun i => dV i (T i j)) = 0 at h
    change Graviton51.sum3 (fun i => dV i (inverseNegativeLap (T i j))) = 0
    simp only [Graviton51.sum3] at h ⊢
    rw [← inverseNegativeLap_dV, ← inverseNegativeLap_dV, ← inverseNegativeLap_dV,
      ← inverseNegativeLap_add, ← inverseNegativeLap_add, h, inverseNegativeLap_zero]

#print axioms inverseNegativeLap_TT

end Graviton.SchwartzFourier
