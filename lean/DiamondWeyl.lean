import DiamondLorentz

/-! The six-coordinate Weyl pullback of the normalized boost. -/
noncomputable section
open Matrix Complex Graviton.Axis Graviton.ConformalVariation
namespace Graviton.SchwartzFourier

set_option maxHeartbeats 2200000

abbrev BivectorIndex := Bool × Axis

/-- Time-space pairs followed by oriented spatial pairs 23, 31, 12. -/
def bivectorPair : BivectorIndex → Fin 4 × Fin 4
  | (false,x) => (0,1) | (false,y) => (0,2) | (false,z) => (0,3)
  | (true,x) => (2,3) | (true,y) => (3,1) | (true,z) => (1,2)

def wedgeEntry (L : Matrix (Fin 4) (Fin 4) ℝ) (p q : BivectorIndex) : ℝ :=
  let (i,j) := bivectorPair p
  let (k,l) := bivectorPair q
  L i k * L j l - L i l * L j k

def radialVec (u v w : ℝ) : Vec ℝ
  | x => u | y => v | z => w

def realSpinEven (a d : ℝ) (v : Vec ℝ) (i j : Axis) : ℝ :=
  ((a^2 + sum3 (fun k => v k ^ 2))*delta i j - 2*v i*v j) / d

def realSpinOdd (a d : ℝ) (v : Vec ℝ) (i j : Axis) : ℝ :=
  (2*a*sum3 (fun k => eps i k j * v k)) / d

def boostBivector (A K : Tensor ℝ) : BivectorIndex → BivectorIndex → ℝ
  | (false,i), (false,j) | (true,i), (true,j) => A i j
  | (false,i), (true,j) => K i j
  | (true,i), (false,j) => -K i j

theorem wedge_boostMatrix (a u v w : ℝ) (hd : boostNorm a u v w ≠ 0)
    (p q : BivectorIndex) :
    wedgeEntry (boostMatrix a u v w) p q =
      boostBivector (realSpinEven a (boostNorm a u v w) (radialVec u v w))
        (realSpinOdd a (boostNorm a u v w) (radialVec u v w)) p q := by
  rcases p with ⟨f,i⟩
  rcases q with ⟨g,j⟩
  cases f <;> cases g <;> cases i <;> cases j <;>
    simp [wedgeEntry, boostMatrix, boostMatrixNum, bivectorPair, boostBivector,
      realSpinEven, realSpinOdd, radialVec, delta, eps, sum3] <;>
    field_simp [hd] <;> unfold boostNorm <;> ring

theorem realSpinEven_symmetric (a d : ℝ) (v : Vec ℝ) (i j : Axis) :
    realSpinEven a d v i j = realSpinEven a d v j i := by
  cases i <;> cases j <;> simp [realSpinEven, delta] <;> ring

theorem realSpinOdd_skew (a d : ℝ) (v : Vec ℝ) (i j : Axis) :
    realSpinOdd a d v i j = -realSpinOdd a d v j i := by
  cases i <;> cases j <;> simp [realSpinOdd, eps, sum3] <;> ring

/-- Block matrix of the covariant Weyl tensor in the oriented two-form basis,
for symmetric electric and magnetic tensors. -/
def weylBlocks (E B : Tensor ℝ) : BivectorIndex → BivectorIndex → ℝ
  | (false,i), (false,j) => E i j
  | (false,i), (true,j) | (true,i), (false,j) => -B i j
  | (true,i), (true,j) => -E i j

def sumBivector (f : BivectorIndex → ℝ) : ℝ :=
  sum3 (fun i => f (false,i)) + sum3 (fun i => f (true,i))

/-- Column-action convention: the pullback of the covariant matrix is Hᵀ C H. -/
def pullBivector (H C : BivectorIndex → BivectorIndex → ℝ)
    (p q : BivectorIndex) : ℝ :=
  sumBivector (fun i => sumBivector (fun j => H i p * C i j * H j q))

theorem weylBlocks_from_components (B E : Tensor ℝ)
    (hB : ∀ i j, B i j = B j i) (i j : Axis) :
    weylBlocks E B (false,i) (true,j) =
      (match j with | x => mixed B i y z | y => mixed B i z x | z => mixed B i x y) := by
  cases j <;> simp [weylBlocks, mixed, eps, sum3, hB]

theorem weylBlocks_spatial_from_components (E B : Tensor ℝ) (i j : Axis) :
    weylBlocks E B (true,i) (true,j) =
      (match i, j with
      | x,x => spatial E y z y z | x,y => spatial E y z z x | x,z => spatial E y z x y
      | y,x => spatial E z x y z | y,y => spatial E z x z x | y,z => spatial E z x x y
      | z,x => spatial E x y y z | z,y => spatial E x y z x | z,z => spatial E x y x y) := by
  cases i <;> cases j <;> simp [weylBlocks, spatial, eps, sum3]

theorem selfDual_pullBivector (A K E B : Tensor ℝ)
    (hA : ∀ i j, A i j = A j i) (hK : ∀ i j, K i j = -K j i) (i j : Axis) :
    let C := pullBivector (boostBivector A K) (weylBlocks E B)
    (C (false,i) (false,j) : ℂ) - I*(C (false,i) (true,j) : ℂ) =
      spinTensor (fun a b => A a b + I*K a b) (selfDual E B) i j := by
  apply Complex.ext <;>
    simp [pullBivector, sumBivector, sum3, boostBivector, weylBlocks, spinTensor, selfDual,
      Complex.mul_re, Complex.mul_im, hA x i, hA y i, hA z i, hA x j, hA y j, hA z j,
      hK x i, hK y i, hK z i, hK x j, hK y j, hK z j] <;> ring

end Graviton.SchwartzFourier
