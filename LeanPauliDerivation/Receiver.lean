import LeanPauliDerivation.Measured
import C19Core.Extensions.Incident

/-! The first transverse response of a site, using the native infinite-lattice
Euler step. The third matter component can already be populated. -/

noncomputable section
namespace C19Pauli.Receiver
open LeanEinstein LeanEinstein.Stage1 LeanEinstein.V37Substrate
open Stage1Native.SharedAction
open Stage1Native (c3Line c3RealPair c3Add c3ScaleReal scalarC19Laplacian)
open LeanDirac (UniformCell2 uniformCell2Density)
open Complex (I)
open scoped ComplexConjugate

def axial : C3 := fun j => if j = 2 then 19 else 0

def transverse (p : C3) : UniformCell2 := fun j => p (Fin.castAdd 1 j)

def area (q : State CubicSite) (x : CubicSite) (j : Fin 3) : ℂ :=
  scalarC19Laplacian infiniteGeometry (fun y => wedge (q.chi y) (q.psi y) j) x

theorem projected_step {h : ℝ} {p q r : State CubicSite}
    (hf : EulerStepForSitePotential (incidentPotential infiniteGeometry) 1 h p q r)
    (x : CubicSite) (hp : transverse (p.psi x) = 0)
    (hq : transverse (q.psi x) = 0) (hc : q.chi x = axial)
    (j : Fin 2) (b : ℂ) :
    (transverse (r.psi x) j * conj b).re =
      h^2 * (2/19) * (area q x j.succ * conj b).re := by
  let u : C3 := fun k => if k = Fin.castAdd 1 j then b else 0
  have p0 : p.psi x 0 = 0 := congrFun hp 0
  have p1 : p.psi x 1 = 0 := congrFun hp 1
  have q0 : q.psi x 0 = 0 := congrFun hq 0
  have q1 : q.psi x 1 = 0 := congrFun hq 1
  have zero (v : C3) : c3RealPair v 0 = 0 := by simp [c3RealPair]
  have line (v : C3) (t : ℝ) : c3Line v 0 t = v := by
    funext k
    simp [c3Line, c3Add, c3ScaleReal]
  have dh := v37_site_slope 19 q x u 0
  dsimp only at dh
  have de := dh.add_const (FlatClock.well 19 (density (q.chi x)))
  obtain ⟨grad,hd,he⟩ := hf x u 0
  simp_rw [← incident_is_native, FlatClock.incident, line] at hd
  simp_rw [line] at de
  rw [hd.unique de, zero] at he
  have ortho : c3RealPair (q.psi x) u = 0 := by
    fin_cases j <;> simp [u, c3RealPair, Fin.sum_univ_succ, q0, q1]
  have sp : chiSpatialIncidentVariation infiniteGeometry q.chi x 0 = 0 := by
    simp [chiSpatialIncidentVariation, zero]
  have km : c3RealPair (fun k => r.psi x k - 2*q.psi x k + p.psi x k) u =
      (transverse (r.psi x) j * conj b).re := by
    fin_cases j <;> simp [c3RealPair, transverse, u, Fin.sum_univ_succ, p0, p1, q0, q1]
  have wa : c3RealPair (area q x)
      (c3Add (wedge 0 (q.psi x)) (wedge (q.chi x) u)) =
        -19 * (area q x j.succ * conj b).re := by
    rw [hc]
    fin_cases j <;>
      norm_num [axial, c3Add, u, wedge, c3RealPair, Fin.sum_univ_succ, Complex.star_def,
        Complex.mul_re, Complex.mul_im] <;> ring
  unfold area at wa ⊢
  rw [km, ortho, zero, wa, sp] at he
  linarith

theorem next_transverse {h : ℝ} {p q r : State CubicSite}
    (hf : EulerStepForSitePotential (incidentPotential infiniteGeometry) 1 h p q r)
    (x : CubicSite) (hp : transverse (p.psi x) = 0)
    (hq : transverse (q.psi x) = 0) (hc : q.chi x = axial) (j : Fin 2) :
    transverse (r.psi x) j = ((h^2*(2/19) : ℝ) : ℂ) * area q x j.succ := by
  apply Complex.ext
  · rw [Complex.re_ofReal_mul]
    simpa using projected_step hf x hp hq hc j 1
  · rw [Complex.im_ofReal_mul]
    simpa [Complex.mul_re] using projected_step hf x hp hq hc j I

/-- The incoming amplitudes can have different phases on each face and edge. -/
def inputSum (z : C19Neighbor → ℂ) := ∑ n, (c19Weight n : ℂ) * z n

theorem arrival_area (q : State CubicSite) (x : CubicSite) (i : Fin 2) (z : C19Neighbor → ℂ)
    (hq : transverse (q.psi x) = 0) (hc : q.chi x = axial)
    (hs : ∀ n, let y := infiniteGeometry.neighbor x n
               q.chi y = axial ∧ transverse (q.psi y) = fun k => z n * basis i k) (j : Fin 2) :
    area q x j.succ = 19 * inputSum z * basis i j := by
  have wed (p : C3) : wedge axial p j.succ = -19 * transverse p j := by
    fin_cases j <;> norm_num [wedge, axial, transverse]
  unfold area scalarC19Laplacian inputSum
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro n _
  dsimp only
  rw [hc, wed, hq, (hs n).1, wed, (hs n).2]
  simp only [Pi.zero_apply]
  ring

/-- The existing side projection assigns equal weight to either sign. -/
theorem side_power (i : Fin 2) (d : ℂ) (r : ℝ) (hr : r^2 = 1) :
    uniformCell2Density (filter2 (axisDir 2) r (fun j => d * basis i j)) =
      Complex.normSq d / 2 := by
  fin_cases i <;> norm_num [uniformCell2Density, Fin.sum_univ_succ, filter2, block,
    axisDir, basis, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_div] <;>
    ring_nf <;> rw [hr] <;> ring

/-- At the first arrival after two transverse-quiet layers the receiver
inherits the waveform coherently. No branch selection is assumed. -/
theorem first_response {h : ℝ} {q : ℕ → State CubicSite} (hf : FreelyEvolves h q)
    (n : ℕ) (x : CubicSite) (i : Fin 2) (z : C19Neighbor → ℂ)
    (hp : transverse ((q n).psi x) = 0) (hq : transverse ((q (n+1)).psi x) = 0)
    (hc : (q (n+1)).chi x = axial)
    (hs : ∀ k, let y := infiniteGeometry.neighbor x k
               (q (n+1)).chi y = axial ∧ transverse ((q (n+1)).psi y) = fun j => z k * basis i j) :
    let d := 2 * (h : ℂ)^2 * inputSum z
    let v := transverse ((q (n+2)).psi x)
    v = (fun j => d * basis i j) ∧
    (∀ r : ℝ, r^2 = 1 → uniformCell2Density (filter2 (axisDir 2) r v) =
        Complex.normSq d / 2) ∧
    (d ≠ 0 → 0 < uniformCell2Density (filter2 (axisDir 2) 1 v) ∧
      0 < uniformCell2Density (filter2 (axisDir 2) (-1) v)) := by
  intro d v
  have e : v = fun j => d * basis i j := by
    funext j
    unfold v d
    rw [next_transverse (hf n) x hp hq hc j, arrival_area _ x i z hq hc hs j]
    push_cast
    ring
  refine ⟨e, ?_, ?_⟩
  · rw [e]
    exact side_power i d
  · intro hd
    rw [e, side_power i d 1 (by norm_num), side_power i d (-1) (by norm_num)]
    exact ⟨half_pos (Complex.normSq_pos.mpr hd), half_pos (Complex.normSq_pos.mpr hd)⟩

end C19Pauli.Receiver
