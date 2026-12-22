import LeanPauliDerivation.Phase

/-! What an adjacent coherent reference can distinguish. This compares
local potential energies and their slopes, without a click prescription. -/
noncomputable section
namespace C19Pauli.Contact
open LeanEinstein.V37Substrate LeanEinstein.Stage1
open LeanDirac (UniformCell2)
open Complex (I)

variable {S : Type}

/-- The same χ reference as in actionCharge, at the test site only. -/
def vacuum : C3 := fun j => if j = 2 then (chi0 : ℂ) else 0

/-- Two equal-norm transverse preparations. The index says which
component changes sign between the two trials. -/
def reference (i : Fin 2) (r a : ℝ) : UniformCell2 :=
  fun j => if j = i then (r : ℂ) * a else a

/-- The signs are the two eigenchannels of the existing transverse spin
operator. Their overall signs are not selected by the eigenvalue. -/
theorem reference_spin (i : Fin 2) (r a : ℝ) (hr : r^2 = 1) :
    block (axisDir 2) (reference i r a) =
      fun j => (r : ℂ) / 2 * reference i r a j := by
  have h : (r : ℂ)^2 = 1 := by exact_mod_cast hr
  funext j
  fin_cases i <;> fin_cases j <;> simp [block, axisDir, reference] <;>
    ring_nf <;> simp [h]

/-- Rephasing just one reference by a half-turn leaves its spin label intact. -/
theorem reverse_reference (r a : ℝ) (hr : r^2 = 1) :
    reference 0 r a = fun j => (r : ℂ) * reference 1 r a j := by
  have h : (r : ℂ)^2 = 1 := by exact_mod_cast hr
  funext j
  fin_cases j <;> simp [reference]
  ring_nf
  simp [h]

def sample (g : C19Lattice S) (q : State S) (x : S) (i : Fin 2) (r a : ℝ) :=
  incidentPotential g q x (Action.lift2 (reference i r a)) vacuum

/-- Both directed incidences are included by incident_expansion. -/
def drive (g : C19Lattice S) (q : State S) (x : S) (i : Fin 2) : ℝ :=
  ∑ n, c19Weight n * (-(wedge (q.chi (g.neighbor x n))
    (q.psi (g.neighbor x n)) (Fin.succ i)).re / chi0)

private theorem area_difference (i : Fin 2) (a : ℝ) (v : C3) (n : C19Neighbor) :
    c19Weight n / chi0^2 *
      density (difference v (wedge vacuum (Action.lift2 (reference i 1 a)))) -
    c19Weight n / chi0^2 *
      density (difference v (wedge vacuum (Action.lift2 (reference i (-1) a)))) =
    (-4*a) * (c19Weight n * (-(v (Fin.succ i)).re / chi0)) := by
  fin_cases i <;>
    norm_num [density, difference, wedge, vacuum, Action.lift2, reference, chi0,
      Fin.sum_univ_succ, Complex.normSq_apply, Complex.mul_re, Complex.mul_im] <;> ring

/-- Exact signed contrast in the full incident potential, for arbitrary
neighbors with both complex fields live. The onsite terms and χ spring cancel. -/
theorem contrast (g : C19Lattice S) (q : State S) (x : S) (i : Fin 2) (a : ℝ) :
    sample g q x i 1 a - sample g q x i (-1) a = (-4*a) * drive g q x i := by
  have he : density (Action.lift2 (reference i 1 a)) =
      density (Action.lift2 (reference i (-1) a)) := by
    fin_cases i <;> simp [density, Action.lift2, reference, Fin.sum_univ_succ]
  unfold sample
  rw [incident_expansion, incident_expansion, add_sub_add_right_eq_sub]
  unfold onsite
  rw [he, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  unfold drive
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  exact area_difference i a _ n

theorem slope (g : C19Lattice S) (q : State S) (x : S) (i : Fin 2) (a : ℝ) :
    HasDerivAt (fun t => sample g q x i 1 t - sample g q x i (-1) t)
      (-4 * drive g q x i) a := by
  simp_rw [contrast]
  simpa using (((hasDerivAt_id' a).const_mul (-4 : ℝ)).mul_const (drive g q x i))

/-- The incoming field has precisely the two amplitudes used at rest.
Here its complex envelope is free at each of the 18 incident sites. -/
def incoming (i : Fin 2) (z : S → ℂ) : State S :=
  ⟨fun x => Action.lift2 (fun j => z x * basis i j), fun _ => vacuum⟩

theorem incoming_drive (g : C19Lattice S) (x : S) (i j : Fin 2) (z : S → ℂ) :
    drive g (incoming i z) x j =
      if j = i then ∑ n, c19Weight n * (z (g.neighbor x n)).re else 0 := by
  unfold drive
  have term (n : C19Neighbor) :
      -(wedge ((incoming i z).chi (g.neighbor x n)) ((incoming i z).psi (g.neighbor x n))
        (Fin.succ j)).re / chi0 =
      if j = i then (z (g.neighbor x n)).re else 0 := by
    fin_cases i <;> fin_cases j <;>
      norm_num [incoming, Action.lift2, basis, vacuum, wedge, chi0, Complex.mul_re]
  simp_rw [term]
  split <;> simp_all

theorem uniform_contrast (g : C19Lattice S) (x : S) (i j : Fin 2) (z : ℂ) (a : ℝ) :
    let q : State S := incoming i (fun _ => z)
    sample g q x j 1 a - sample g q x j (-1) a =
      if j = i then -96*a*z.re else 0 := by
  have hw : (∑ n : C19Neighbor, c19Weight n) = 24 := by
    norm_num [Fin.sum_univ_succ, c19Weight]
  dsimp only
  rw [contrast, incoming_drive, ← Finset.sum_mul, hw]
  split <;> ring

/-- This is a signed potential difference between two preparations,
not a rule for assigning outcomes. -/
def gap (g : C19Lattice S) (x : S) (i j : Fin 2) (a : ℝ) (z : S → ℂ) :=
  sample g (incoming i z) x j 1 a - sample g (incoming i z) x j (-1) a

theorem reverse_gap (g : C19Lattice S) (x : S) (i j : Fin 2) (a : ℝ) (z : S → ℂ) :
    gap g x i j a (-z) = -gap g x i j a z := by
  unfold gap
  rw [contrast, contrast, incoming_drive, incoming_drive]
  split <;> simp [Finset.sum_neg_distrib]

/-- A counterexample to universal sign selection using just the spin labels.
With the same wave amplitude we can get opposite signs or an exact tie.
The second reference differs by the phase of the minus channel. -/
theorem sign_controls (g : C19Lattice S) (x : S) (a : ℝ) (ha : 0 < a) :
    gap g x 1 1 a (fun _ => 1) < 0 ∧
    0 < gap g x 1 1 a (fun _ => -1) ∧
    gap g x 1 1 a (fun _ => I) = 0 ∧
    gap g x 1 0 a (fun _ => 1) = 0 := by
  unfold gap
  simp only [uniform_contrast]
  norm_num
  exact ha

/-- Equal counts of strict signs follow for a phase-paired set of trials.
Ties are excluded explicitly, so a null response cannot masquerade as a split. -/
theorem paired_counts {T : Type} [Fintype T] [Nonempty T]
    (g : C19Lattice S) (x : S) (i j : Fin 2) (a : ℝ)
    (z : T → S → ℂ) (pair : Equiv.Perm T) (hp : ∀ t, z (pair t) = -z t)
    (hn : ∀ t, gap g x i j a (z t) ≠ 0) :
    let d := fun t => gap g x i j a (z t)
    let pos := (Finset.univ.filter fun t => 0 < d t).card
    let neg := (Finset.univ.filter fun t => d t < 0).card
    0 < pos ∧ pos = neg ∧ 2 * pos = Fintype.card T := by
  let d := fun t => gap g x i j a (z t)
  have flip (t : T) : d (pair t) = -d t := by
    simp only [d, hp, reverse_gap]
  have e : (Finset.univ.filter fun t => 0 < d t).card =
      (Finset.univ.filter fun t => d t < 0).card := by
    apply Finset.card_bij (fun t _ => pair t)
    · intro t ht
      simpa [flip] using ht
    · exact fun _ _ _ _ h => pair.injective h
    · intro t ht
      obtain ⟨w,rfl⟩ := pair.surjective t
      exact ⟨w, by simpa [flip] using ht, rfl⟩
  have f : (Finset.univ.filter fun t => ¬ 0 < d t) =
      (Finset.univ.filter fun t => d t < 0) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => lt_of_le_of_ne (not_lt.mp h) (hn t), fun h => not_lt.mpr h.le⟩
  have total : (Finset.univ.filter fun t => 0 < d t).card +
      (Finset.univ.filter fun t => ¬ 0 < d t).card = (Finset.univ : Finset T).card :=
    Finset.card_filter_add_card_filter_not _
  rw [f, ← e, Finset.card_univ] at total
  have ht := Fintype.card_pos (α := T)
  exact ⟨by change 0 < (Finset.univ.filter fun t => 0 < d t).card; omega, e,
    by rw [two_mul]; exact total⟩

section
open LeanDirac (PeriodicCubicMomentum periodicPositiveNativePosition periodicScalarSynthesis
  periodicQuantizedAddChar periodicQuantizedCharacter)

variable {L : ℕ} [NeZero L]

/-- Synthesis at zero momentum really gives the field used in the local test. -/
theorem same_input (i : Fin 2) (z : ℂ) (x : PeriodicCubicSite L) :
    Action.lift2 (periodicPositiveNativePosition L (rephase (prepared L i) (fun _ => z)) x) =
      (incoming i (fun _ : PeriodicCubicSite L => z)).psi x := by
  have hc : periodicQuantizedAddChar L 0 x = 1 := by
    change periodicQuantizedCharacter L 0 x = 1
    simp [periodicQuantizedCharacter]
  have hf : periodicPositiveNativePosition L (rephase (prepared L i) (fun _ => z)) x =
      fun j => z * basis i j := by
    funext j
    unfold periodicPositiveNativePosition periodicScalarSynthesis
    rw [Finset.sum_eq_single 0]
    · simp [hc, rephase, prepared]
    · intro k _ hk
      simp [rephase, prepared, hk]
    · simp
  rw [hf]
  rfl

/-- The same rest amplitude gives exact halves in both corner channels
and a phase-sensitive contact with a fixed reference. -/
theorem common_input (i : Fin 2) (b : Bool) (x : PeriodicCubicSite L)
    (z : ℂ) (hz : Complex.normSq z = 1) (a : ℝ) :
    let q := rephase (prepared L i) (fun _ => z)
    let env : State (PeriodicCubicSite L) :=
      ⟨fun y => Action.lift2 (periodicPositiveNativePosition L q y), fun _ => vacuum⟩
    let g := periodicC19Geometry L
    (∀ r : ℝ, r^2 = 1 → cornerShare q b (axisDir 2) r = 1/2) ∧
    sample g env x i 1 a - sample g env x i (-1) a = -96*a*z.re := by
  refine ⟨fun r hr => transverse_half i b _ (fun _ => hz) _ (axis_unit 2)
    (by norm_num [Direction.dot, axisDir]) r hr, ?_⟩
  simp_rw [same_input]
  exact (uniform_contrast (periodicC19Geometry L) x i i z a).trans (ite_eq_left rfl)

end
end C19Pauli.Contact
