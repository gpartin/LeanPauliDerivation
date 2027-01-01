/-
Copyright (c) 2027 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-LeanPool.
Authors: G. D. Partin
-/
import LeanPauliDerivation.Native
import Physlib.QuantumMechanics.HilbertSpaces.Qubit.Gates.Pauli

/-!
# Comparison with Physlib qubit operators

The independent Pauli gates act in Physlib's own finite Hilbert space.
The native cubical generator basis is rotated relative to the conventional
Pauli coordinates: (u.x,u.y,u.z) maps to (u.z,u.y,-u.x).
The comparison checks both blocks of the actual four-component spinor and
the spectral projection weights. It is a free spin readout comparison,
not a physical detector or particle claim.
-/

noncomputable section
namespace C19Pauli.PhyslibComparison
open LeanDirac Complex Matrix
open QuantumMechanics

def encode (v : UniformCell2) : Qubit := ⟨WithLp.toLp 2 v⟩

theorem encode_add (v w : UniformCell2) :
    encode (fun j => v j + w j) = encode v + encode w := rfl

theorem encode_sub (v w : UniformCell2) :
    encode (fun j => v j - w j) = encode v - encode w := rfl

theorem encode_smul (c : ℂ) (v : UniformCell2) :
    encode (fun j => c * v j) = c • encode v := rfl

theorem encode_injective : Function.Injective encode := by
  intro v w h
  funext j
  exact congrArg (fun q : Qubit => q.val j) h

theorem encode_norm_sq (v : UniformCell2) :
    ‖encode v‖ ^ 2 = uniformCell2Density v := by
  rw [FiniteHilbertSpace.norm_eq_val, EuclideanSpace.norm_sq_eq]
  change ∑ i : Fin 2, ‖v i‖ ^ 2 = _
  simp only [Complex.sq_norm, uniformCell2Density]

theorem matrix_operator_readout (M : Matrix (Fin 2) (Fin 2) ℂ)
    (v : UniformCell2) :
    FiniteHilbertSpace.toOperator M (encode v) = encode (M.mulVec v) := by
  rfl

theorem pauli_x_readout (v : UniformCell2) :
    Qubit.pauli 1 (encode v) = encode (fun j => if j = 0 then v 1 else v 0) := by
  rw [Qubit.pauli_one, matrix_operator_readout]
  congr 1
  funext j
  fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem pauli_y_readout (v : UniformCell2) :
    Qubit.pauli 2 (encode v) =
      encode (fun j => if j = 0 then -I * v 1 else I * v 0) := by
  rw [Qubit.pauli_two, matrix_operator_readout]
  congr 1
  funext j
  fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem pauli_z_readout (v : UniformCell2) :
    Qubit.pauli 3 (encode v) =
      encode (fun j => if j = 0 then v 0 else -v 1) := by
  rw [Qubit.pauli_three, matrix_operator_readout]
  congr 1
  funext j
  fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The direction is expressed in the actual imported Pauli coordinates,
including their permutation and orientation relative to the cube. -/
def spin (u : Direction) : Qubit →L[ℂ] Qubit :=
  ((u.z / 2 : ℝ) : ℂ) • Qubit.pauli 1 +
    ((u.y / 2 : ℝ) : ℂ) • Qubit.pauli 2 -
    ((u.x / 2 : ℝ) : ℂ) • Qubit.pauli 3

theorem spin_readout (u : Direction) (v : UniformCell2) :
    spin u (encode v) = encode (block u v) := by
  unfold spin
  change ((u.z / 2 : ℝ) : ℂ) • Qubit.pauli 1 (encode v) +
    ((u.y / 2 : ℝ) : ℂ) • Qubit.pauli 2 (encode v) -
    ((u.x / 2 : ℝ) : ℂ) • Qubit.pauli 3 (encode v) = _
  rw [pauli_x_readout, pauli_y_readout, pauli_z_readout]
  rw [← encode_smul, ← encode_smul, ← encode_smul, ← encode_add, ← encode_sub]
  congr 1
  funext j
  fin_cases j <;> simp [block] <;> ring

/-- The actual imported Hilbert operator, not a new definition of the
native filter. -/
def spectralProjection (u : Direction) (r : ℝ) : Qubit →L[ℂ] Qubit :=
  (1 / 2 : ℂ) • (1 : Qubit →L[ℂ] Qubit) + (r : ℂ) • spin u

theorem projected_readout (u : Direction) (r : ℝ) (v : UniformCell2) :
    spectralProjection u r (encode v) = encode (filter2 u r v) := by
  unfold spectralProjection
  change (1 / 2 : ℂ) • encode v + (r : ℂ) • spin u (encode v) = _
  rw [spin_readout]
  rw [← encode_smul, ← encode_smul, ← encode_add]
  rfl

/-- Both cubical blocks are represented by the same imported spin operator,
without postulating an independent spin axis or changing the cubical action. -/
theorem both_native_blocks (u : Direction) (z : CubicalCell4) :
    spin u (encode (top z)) = encode (top (along u z)) ∧
      spin u (encode (bot z)) = encode (bot (along u z)) := by
  obtain ⟨ht,hb⟩ := along_blocks u z
  rw [ht,hb,spin_readout,spin_readout]
  exact ⟨rfl,rfl⟩

theorem both_native_projections (u : Direction) (r : ℝ) (z : CubicalCell4) :
    spectralProjection u r (encode (top z)) = encode (top (projectSpin u r z)) ∧
      spectralProjection u r (encode (bot z)) = encode (bot (projectSpin u r z)) := by
  obtain ⟨ht,hb⟩ := projected_blocks u r z
  rw [ht,hb,projected_readout,projected_readout]
  exact ⟨rfl,rfl⟩

theorem projection_norms (u : Direction) (r : ℝ) (v : UniformCell2) :
    ‖spectralProjection u r (encode v)‖ ^ 2 =
      uniformCell2Density (filter2 u r v) := by
  rw [projected_readout, encode_norm_sq]

/-- The native positive-frequency spinor projection weight comes from the
two imported Hilbert operator norms on its actual transverse readout.
This applies to arbitrary real directions and sign choices of the native
projection formula, with the physical spin projection requiring a unit
direction and r squared equal to one. -/
theorem spectral_weight_eq (u : Direction) (r m E x y z : ℝ) (q : UniformCell2) :
    nativeWeight u r m E x y z q =
      positiveFrequencyScale m E ^ 2 * ‖spectralProjection u r (encode q)‖ ^ 2 +
      positiveFrequencyRatio m E ^ 2 *
        ‖spectralProjection u r (encode (positivePauliSpatial x y z q))‖ ^ 2 := by
  simp only [projection_norms, nativeWeight]

theorem complementary_pair (u : Direction) (v : UniformCell2) :
    spectralProjection u 1 (encode v) + spectralProjection u (-1) (encode v) =
      encode v := by
  rw [projected_readout, projected_readout, ← encode_add]
  congr 1
  funext j
  simp [filter2]
  ring

/-- Nontrivial crossed-axis input: each imported projector retains exactly
half the original transverse norm. There are two nonzero output vectors,
not an exclusive detector record. -/
theorem transverse_basis_witness :
    ‖spectralProjection (axisDir 2) 1 (encode (basis 0))‖ ^ 2 = 1 / 2 ∧
      ‖spectralProjection (axisDir 2) (-1) (encode (basis 0))‖ ^ 2 = 1 / 2 := by
  rw [projection_norms, projection_norms]
  constructor <;>
    norm_num [uniformCell2Density, Fin.sum_univ_two, filter2, axisDir, block,
      basis, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]

end C19Pauli.PhyslibComparison
