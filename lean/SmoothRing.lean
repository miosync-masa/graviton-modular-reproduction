import Core
import Differential
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Realize the differential-ring interface by smooth complex-valued functions
on Euclidean three-space. Derivatives commute by the symmetry of the second
Fréchet derivative. This ring contains Schwartz functions as well as the
polynomial lapse, whose multiplication need not be Schwartz itself. -/

noncomputable section

open scoped SchwartzMap ContDiff
namespace Graviton.SchwartzFourier

def smoothRing : Subring (Space → ℂ) where
  carrier := {f | ContDiff ℝ ∞ f}
  zero_mem' := show ContDiff ℝ ∞ (fun _ : Space => (0 : ℂ)) from contDiff_const
  one_mem' := show ContDiff ℝ ∞ (fun _ : Space => (1 : ℂ)) from contDiff_const
  add_mem' {f g} hf hg := (show ContDiff ℝ ∞ f from hf).add (show ContDiff ℝ ∞ g from hg)
  neg_mem' {f} hf := (show ContDiff ℝ ∞ f from hf).neg
  mul_mem' {f g} hf hg := (show ContDiff ℝ ∞ f from hf).mul (show ContDiff ℝ ∞ g from hg)

abbrev Smooth := smoothRing

def smoothConst (c : ℂ) : Smooth := ⟨fun _ => c, show ContDiff ℝ ∞ (fun _ : Space => c) from contDiff_const⟩
theorem smooth_prop (f : Smooth) : ContDiff ℝ ∞ f.val := f.property

def embed (f : SMap) : Smooth := ⟨f, f.smooth ⊤⟩

@[simp] theorem smoothConst_apply (c : ℂ) (x : Space) : (smoothConst c).val x = c := rfl
@[simp] theorem embed_apply (f : SMap) (x : Space) : (embed f).val x = f x := rfl

theorem embed_injective : Function.Injective embed := by
  intro f g h
  apply SchwartzMap.ext
  intro x
  exact congrArg (fun u : Smooth => u.val x) h

@[simp] theorem embed_zero : embed 0 = 0 := rfl
@[simp] theorem embed_add (f g : SMap) : embed (f + g) = embed f + embed g := rfl
@[simp] theorem embed_neg (f : SMap) : embed (-f) = -embed f := rfl

def smoothDeriv (i : Axis) (f : Smooth) : Smooth := by
  refine ⟨fun x => fderiv ℝ f.val x (basis i), ?_⟩
  have h := (smooth_prop f).contDiff_fderiv_apply (m := (∞ : WithTop ℕ∞)) (by simp)
  exact h.comp (contDiff_id.prodMk contDiff_const)

@[simp] theorem smoothDeriv_apply (i : Axis) (f : Smooth) (x : Space) :
    (smoothDeriv i f).val x = fderiv ℝ f.val x (basis i) := rfl

@[simp] theorem embed_partial (i : Axis) (f : SMap) :
    embed (partialD i f) = smoothDeriv i (embed f) := rfl

private theorem diff_one (f : Smooth) : Differentiable ℝ f.val :=
  (smooth_prop f).differentiable (by simp)

private theorem diff_fderiv (f : Smooth) : Differentiable ℝ (fderiv ℝ f.val) :=
  ((smooth_prop f).fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).differentiable (by simp)

def smoothDerivatives : Differential.Derivatives Smooth where
  d := smoothDeriv
  add := by
    intro i f g
    apply Subtype.ext
    funext x
    change fderiv ℝ (f.val + g.val) x (basis i) =
      fderiv ℝ f.val x (basis i) + fderiv ℝ g.val x (basis i)
    rw [fderiv_add (diff_one f x) (diff_one g x), ContinuousLinearMap.add_apply]
  mul := by
    intro i f g
    apply Subtype.ext
    funext x
    change fderiv ℝ (fun y => f.val y * g.val y) x (basis i) =
      fderiv ℝ f.val x (basis i) * g.val x + f.val x * fderiv ℝ g.val x (basis i)
    rw [fderiv_fun_mul (diff_one f x) (diff_one g x)]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  commute := by
    intro i j f
    apply Subtype.ext
    funext x
    change fderiv ℝ (fun y => fderiv ℝ f.val y (basis j)) x (basis i) =
      fderiv ℝ (fun y => fderiv ℝ f.val y (basis i)) x (basis j)
    rw [fderiv_clm_apply (diff_fderiv f x) (differentiableAt_const (basis j)),
      fderiv_clm_apply (diff_fderiv f x) (differentiableAt_const (basis i))]
    have hconst (v : Space) : fderiv ℝ (fun _ : Space => v) x = 0 := by simp
    simp only [hconst, ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
    exact (smooth_prop f).contDiffAt.isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)) (basis i) (basis j)

@[simp] theorem smoothDeriv_const (i : Axis) (c : ℂ) : smoothDeriv i (smoothConst c) = 0 := by
  apply Subtype.ext
  funext x
  change fderiv ℝ (fun _ : Space => c) x (basis i) = 0
  simp

def embedTensor (T : STensor) : Tensor Smooth := fun i j => embed (T i j)
def embedVec (w : Vec SMap) : Vec Smooth := fun i => embed (w i)

theorem embedTensorTT (T : STensor) :
    Differential.TT smoothDerivatives (embedTensor T) ↔ TT T := by
  constructor
  · rintro ⟨hs, hd, ht⟩
    refine ⟨fun i j => embed_injective (hs i j), ?_, ?_⟩
    · intro j
      exact embed_injective (hd j)
    · exact embed_injective ht
  · rintro ⟨hs, hd, ht⟩
    refine ⟨fun i j => congrArg embed (hs i j), ?_, ?_⟩
    · intro j
      exact congrArg embed (hd j)
    · exact congrArg embed ht

theorem embed_negativeLap (T : STensor) (i j : Axis) :
    embed (negativeLap T i j) = -(Differential.lap smoothDerivatives ((embedTensor T) i j)) := rfl

theorem embed_gradSym (w : Vec SMap) (i j : Axis) :
    embed (gradSym w i j) = Differential.gradSym smoothDerivatives (embedVec w) i j := rfl

#print axioms smoothDerivatives
#print axioms embedTensorTT

end Graviton.SchwartzFourier
