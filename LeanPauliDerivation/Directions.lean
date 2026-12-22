import LeanPauliDerivation.Basic

/-! Real combinations of the existing cubical generators. -/

noncomputable section
namespace C19Pauli
open LeanDirac C19Heisenberg
open Complex (I)
open scoped ComplexConjugate

structure Direction where
  x : ℝ
  y : ℝ
  z : ℝ

def Direction.dot (u v : Direction) : ℝ := u.x*v.x + u.y*v.y + u.z*v.z

def Direction.cross (u v : Direction) : Direction :=
  ⟨u.y*v.z-u.z*v.y, u.z*v.x-u.x*v.z, u.x*v.y-u.y*v.x⟩

def axisDir : Axis → Direction
  | 0 => ⟨1,0,0⟩
  | 1 => ⟨0,1,0⟩
  | _ => ⟨0,0,1⟩

def along (u : Direction) (z : CubicalCell4) : CubicalCell4 := fun j =>
  u.x * standardCubicalSpin 0 z j + u.y * standardCubicalSpin 1 z j +
    u.z * standardCubicalSpin 2 z j

theorem along_axis (a : Axis) (z : CubicalCell4) :
    along (axisDir a) z = standardCubicalSpin a z := by
  funext j
  fin_cases a <;> simp [axisDir, along]

/-- The actual two identical blocks in the imported coordinate convention. -/
def block (u : Direction) (q : UniformCell2) : UniformCell2
  | 0 => (-u.x * q 0 + (u.z - I * u.y) * q 1) / 2
  | _ => ((u.z + I * u.y) * q 0 + u.x * q 1) / 2

def top (z : CubicalCell4) : UniformCell2 := fun j => z (Fin.castAdd 2 j)
def bot (z : CubicalCell4) : UniformCell2 := fun j => z (Fin.natAdd 2 j)

/-- The block entries are computed from transport generators. -/
theorem along_blocks (u : Direction) (z : CubicalCell4) :
    top (along u z) = block u (top z) ∧ bot (along u z) = block u (bot z) := by
  constructor <;> funext j <;> fin_cases j <;>
    simp [top, bot, along, block, standardCubicalSpin, standardCubicalPlaneBivector,
      standardCubicalGamma, cubicalStandardAlphaX, cubicalStandardAlphaY, cubicalStandardAlphaZ] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

theorem along_linear (u : Direction) (c d : ℂ) (z w : CubicalCell4) :
    along u (fun j => c*z j + d*w j) = fun j => c*along u z j + d*along u w j := by
  funext j
  fin_cases j <;>
    simp [along, standardCubicalSpin, standardCubicalPlaneBivector, standardCubicalGamma,
      cubicalStandardAlphaX, cubicalStandardAlphaY, cubicalStandardAlphaZ] <;> ring

theorem along_adjoint (u : Direction) (z w : CubicalCell4) :
    cubicalCell4Inner (along u z) w = cubicalCell4Inner z (along u w) := by
  have expand (v : CubicalCell4) (f : Fin 4 → ℂ) :
      (∑ j, f j * along u v j) =
      u.x * (∑ j, f j * standardCubicalSpin 0 v j) +
      u.y * (∑ j, f j * standardCubicalSpin 1 v j) +
      u.z * (∑ j, f j * standardCubicalSpin 2 v j) := by
    simp only [along, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring
    · apply Finset.sum_congr rfl
      intros
      ring
  unfold cubicalCell4Inner
  rw [expand]
  have h := standard_cubical_spin_is_hermitian
  unfold cubicalCell4Inner at h
  rw [h, h, h]
  simp only [along, Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

set_option maxHeartbeats 1200000 in
theorem along_product (u v : Direction) (z : CubicalCell4) :
    along u (along v z) = fun j =>
      (u.dot v : ℂ) / 4 * z j + I / 2 * along (u.cross v) z j := by
  funext j
  fin_cases j <;> simp [along, Direction.dot, Direction.cross, standardCubicalSpin,
    standardCubicalPlaneBivector, standardCubicalGamma, cubicalStandardAlphaX,
    cubicalStandardAlphaY, cubicalStandardAlphaZ] <;>
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

theorem along_square (u : Direction) (z : CubicalCell4) :
    along u (along u z) = fun j => (u.dot u : ℂ) / 4 * z j := by
  rw [along_product]
  simp [along, Direction.cross, mul_comm]

end C19Pauli
