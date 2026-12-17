import Lemma51
import BallElectric

/-! Instantiate the additive proof of Lemma 5.1 with the actual Schwartz core.
The component space is a submodule, not a ring. The smooth ring is used only
to prove the operator commutation relations for the concrete multipliers. -/

noncomputable section

open scoped SchwartzMap
open Graviton.Axis Set

namespace Graviton.SchwartzFourier

def scalarCore : Submodule ℂ SMap where
  carrier := {f | ∃ K : Set Space, IsCompact K ∧ 0 ∉ K ∧ FourierSupported K f}
  zero_mem' := ⟨∅, isCompact_empty, Set.notMem_empty _, fun ξ _ => by simp⟩
  add_mem' := by
    rintro f g ⟨K, hk, hz, hf⟩ ⟨L, hl, hw, hg⟩
    refine ⟨K ∪ L, hk.union hl, fun h => h.elim hz hw, ?_⟩
    intro ξ hξ
    rw [map_add, SchwartzMap.add_apply, hf ξ (fun h => hξ (Or.inl h)),
      hg ξ (fun h => hξ (Or.inr h)), add_zero]
  smul_mem' := by
    rintro c f ⟨K, hk, hz, hf⟩
    exact ⟨K, hk, hz, supported_smul hf c⟩

abbrev V := ↥scalarCore

private def liftV (op : SMap → SMap)
    (h : ∀ K : Set Space, IsClosed K → ∀ f, FourierSupported K f → FourierSupported K (op f))
    (f : V) : V := by
  refine ⟨op f.val, ?_⟩
  obtain ⟨K, hk, hzero, hf⟩ := f.property
  exact ⟨K, hk, hzero, h K hk.isClosed _ hf⟩

def dV (i : Axis) (f : V) : V :=
  liftV (partialD i) (fun _ _ _ h => supported_partial h i) f

def nV (R : ℝ) (f : V) : V :=
  liftV (lapseMul R) (fun _ hk _ h => supported_lapseMul hk h R) f

def aV (R : ℝ) (i : Axis) (f : V) : V :=
  liftV (fun g => (-(1 / (R : ℂ))) • coordMul i g)
    (fun _ hk _ h => supported_smul (supported_coordMul hk h i) _) f

def cV (R : ℝ) (f : V) : V := (1 / (R : ℂ)) • f

private def embedV (f : V) : Smooth := embed f.val

private theorem embedV_injective : Function.Injective embedV := by
  intro f g h
  exact Subtype.ext (embed_injective h)

@[simp] private theorem embedV_add (f g : V) :
    embedV (f + g) = embedV f + embedV g := rfl
@[simp] private theorem embedV_neg (f : V) : embedV (-f) = -embedV f := rfl
@[simp] private theorem embedV_d (i : Axis) (f : V) :
    embedV (dV i f) = smoothDerivatives.d i (embedV f) := rfl
@[simp] private theorem embedV_n (R : ℝ) (f : V) :
    embedV (nV R f) = smoothLapse R * embedV f := embed_lapseMul R f.val
@[simp] private theorem embedV_a (R : ℝ) (i : Axis) (f : V) :
    embedV (aV R i f) = smoothLapseGradient R i * embedV f := by
  apply Subtype.ext
  funext x
  change ((-(1 / (R : ℂ))) • coordMul i f.val) x =
    ((smoothLapseGradient R i).val x) * f.val x
  simp [smoothLapseGradient, smoothCoord, Subring.coe_mul, smul_eq_mul]
  ring
@[simp] private theorem embedV_c (R : ℝ) (f : V) :
    embedV (cV R f) = smoothInverseRadius R * embedV f := rfl

/-- Derivatives and the concrete ball-lapse multipliers on the scalar core.
Only the additive laws and the verified commutators are exposed. -/
def ballOps (R : ℝ) (hR : R ≠ 0) : Graviton51.Ops V where
  d := dV
  a := aV R
  n := nV R
  c := cV R
  d_add := by intro i f g; exact Subtype.ext (map_add (partialD i) f.val g.val)
  d_neg := by intro i f; exact Subtype.ext (map_neg (partialD i) f.val)
  a_add := by intro i f g; apply embedV_injective; simp only [embedV_add, embedV_a]; ring
  a_neg := by intro i f; apply embedV_injective; simp only [embedV_neg, embedV_a]; ring
  n_add := by intro f g; apply embedV_injective; simp only [embedV_add, embedV_n]; ring
  n_neg := by intro f; apply embedV_injective; simp only [embedV_neg, embedV_n]; ring
  c_add := by intro f g; apply embedV_injective; simp only [embedV_add, embedV_c]; ring
  c_neg := by intro f; apply embedV_injective; simp only [embedV_neg, embedV_c]; ring
  d_comm := by
    intro i j f
    apply embedV_injective
    simp only [embedV_d]
    exact smoothDerivatives.commute i j _
  d_n := by
    intro i f
    apply embedV_injective
    simp only [embedV_d, embedV_n, embedV_add, embedV_a]
    rw [smoothDerivatives.mul, smoothDerivative_lapse R hR]
  d_a_same := by
    intro i f
    apply embedV_injective
    simp only [embedV_d, embedV_a, embedV_add, embedV_neg, embedV_c]
    rw [smoothDerivatives.mul, smoothDerivative_hessian R i i]
    simp [Differential.δ, neg_mul]
  d_a_ne := by
    intro i j f hij
    apply embedV_injective
    simp only [embedV_d, embedV_a]
    rw [smoothDerivatives.mul, smoothDerivative_hessian R i j]
    simp [Differential.δ, hij]
  d_c := by
    intro i f
    apply embedV_injective
    simp only [embedV_d, embedV_c]
    rw [smoothDerivatives.mul]
    change smoothDeriv i (smoothConst (1 / (R : ℂ))) * _ + _ = _
    rw [smoothDeriv_const, zero_mul, zero_add]

#print axioms ballOps


local instance : Fintype Axis :=
  Fintype.ofList [.x, .y, .z] (by intro i; cases i <;> simp)

def pack (T : Graviton51.Tensor V) : PositionCore := by
  refine ⟨fun i j => (T i j).val, ?_⟩
  choose K hk hz hT using (fun i j => (T i j).property)
  refine ⟨⋃ i, ⋃ j, K i j, isCompact_iUnion (fun i => isCompact_iUnion (hk i)), ?_, ?_⟩
  · simpa only [mem_iUnion, not_exists] using hz
  · intro i j ξ hξ
    exact hT i j ξ (fun hx => hξ (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, hx⟩⟩))

def unpack (T : PositionCore) (i j : Axis) : V := by
  refine ⟨T.val i j, ?_⟩
  obtain ⟨K, hk, hz, hT⟩ := T.property
  exact ⟨K, hk, hz, hT i j⟩

@[simp] theorem unpack_pack (T : Graviton51.Tensor V) : unpack (pack T) = T := by
  funext i j
  exact Subtype.ext rfl

@[simp] theorem pack_unpack (T : PositionCore) : pack (unpack T) = T := Subtype.ext rfl

theorem pack_TT (R : ℝ) (hR : R ≠ 0) (T : Graviton51.Tensor V) :
    Graviton51.IsTT (ballOps R hR) T ↔ TT (pack T).val := by
  constructor
  · intro h
    exact ⟨fun i j => congrArg Subtype.val (h.symm i j),
      fun j => congrArg Subtype.val (h.div j), congrArg Subtype.val h.trace⟩
  · rintro ⟨hs, hd, ht⟩
    exact ⟨fun i j => Subtype.ext (hs i j), Subtype.ext ht, fun j => Subtype.ext (hd j)⟩

def ballProjector (T : Graviton51.Tensor V) : Graviton51.Tensor V :=
  unpack (projectPosition (pack T))

theorem ballProjector_laws (R : ℝ) (hR : R ≠ 0) :
    Graviton51.IsProjector (ballOps R hR) ballProjector where
  add := by
    intro S T
    let A : ↥positionSubmodule := pack S
    let B : ↥positionSubmodule := pack T
    have hp : pack (fun i j => S i j + T i j) = (A + B : ↥positionSubmodule) :=
      Subtype.ext rfl
    change unpack (projectPosition (pack (fun i j => S i j + T i j))) = _
    rw [hp]
    have h := map_add projectPositionLinear A B
    change projectPosition (A + B : ↥positionSubmodule) =
      (projectPositionLinear A + projectPositionLinear B : ↥positionSubmodule) at h
    rw [h]
    rfl
  fixes := by
    intro T h
    unfold ballProjector
    rw [projectPosition_fixes _ ((pack_TT R hR T).mp h), unpack_pack]
  kills := by
    intro u
    let W := pack ((ballOps R hR).symGrad u)
    let w : Vec SMap := fun i => (u i).val
    have hW : W.val = gradSym w := rfl
    have hw : Annular (fourierComponents (gradSym w)) := by rw [← hW]; exact W.property
    have he : W = ⟨gradSym w, hw⟩ := Subtype.ext hW
    unfold ballProjector
    change unpack (projectPosition W) = _
    rw [he]
    funext i j
    exact Subtype.ext (congrFun (congrFun (projectPosition_killsGrad w hw) i) j)
  lap := by
    intro T
    have he : pack (fun i j => -((ballOps R hR).lap (T i j))) =
        coreNegativeLap (pack T) := Subtype.ext rfl
    unfold ballProjector
    rw [he, projectPosition_negativeLap]
    rfl

/-- Lemma 5.1, equations (5.2)–(5.5) on the actual annular Schwartz core.
The only hypotheses are nonzero radius and TT input. The operators and
projector in the statement are the concrete ball-lapse constructions. -/
theorem ball_lemma_5_1 (R : ℝ) (hR : R ≠ 0) (T : Graviton51.Tensor V)
    (h : TT (pack T).val) :
    let O := ballOps R hR
    (ballProjector (fun i j => O.LN (T i j)) = fun i j => O.LN (T i j) + O.symGrad (O.w T) i j) ∧
    ((fun i j => -(O.lap (ballProjector (fun p q => O.n (T p q)) i j))) =
      fun i j => O.M T i j + O.c (T i j)) ∧
    ((fun i j => O.n (O.curl (O.curl T) i j)
        + (O.across (O.curl T) i j + O.across (O.curl T) j i)) = O.M T) ∧
    (O.curl (ballProjector (fun i j => O.LN (T i j))) = O.M (O.curl T)) :=
  Graviton51.lemma_5_1 (ballOps R hR) (ballProjector_laws R hR) ((pack_TT R hR T).mpr h)

#print axioms ballProjector_laws
#print axioms ball_lemma_5_1

end Graviton.SchwartzFourier
