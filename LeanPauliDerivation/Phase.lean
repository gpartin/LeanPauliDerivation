import LeanPauliDerivation.Measured

/-! Spin channel weights and the distinction between an amplitude and an event. -/

noncomputable section
namespace C19Pauli
open LeanDirac C19Heisenberg

variable {L : ℕ} [NeZero L]

/-- Independent unit phases in the input modes, common to both components of a mode. -/
def rephase (q : PeriodicCubicMomentum L → UniformCell2) (z : PeriodicCubicMomentum L → ℂ)
    (k : PeriodicCubicMomentum L) : UniformCell2 := fun j => z k * q k j

private theorem weight_phase (u : Direction) (r m E x y t : ℝ) (q : UniformCell2)
    (z : ℂ) (hz : Complex.normSq z = 1) :
    nativeWeight u r m E x y t (fun j => z * q j) = nativeWeight u r m E x y t q := by
  have hp : positivePauliSpatial x y t (fun j => z * q j) =
      fun j => z * positivePauliSpatial x y t q j := by
    funext j
    fin_cases j <;> simp [positivePauliSpatial] <;> ring
  unfold nativeWeight
  rw [hp, filter_scale, filter_scale]
  simp [uniformCell2Density, Complex.normSq_mul, hz]

/-- The integrated two-channel response does not see these phases, even if a
packet moves or disperses within the free positive-frequency representation. -/
theorem share_rephase (q : PeriodicCubicMomentum L → UniformCell2)
    (z : PeriodicCubicMomentum L → ℂ) (hz : ∀ k, Complex.normSq (z k) = 1)
    (u : Direction) (r : ℝ) : share (rephase q z) u r = share q u r := by
  have hc : actionCharge (rephase q z) = actionCharge q := by
    rw [action_charge_eq, action_charge_eq]
    unfold charge
    rw [periodic_positive_native_packet_charge, periodic_positive_native_packet_charge]
    simp [uniformCell2Density, rephase, Complex.normSq_mul, hz]
  have hw : raw (rephase q z) u r = raw q u r := by
    unfold raw rephase
    apply Finset.sum_congr rfl
    intro k _
    exact weight_phase u r chi0 (energy k)
      (c19ContinuumSpeed * periodicQuantizedMomentum L k 0)
      (c19ContinuumSpeed * periodicQuantizedMomentum L k 1)
      (c19ContinuumSpeed * periodicQuantizedMomentum L k 2) (q k) (z k) (hz k)
  rw [share, share, hc, measured_weight, measured_weight, hw]

/-- Any sharp axis fixes the full polarization vector. -/
theorem sharp_direction (q : PeriodicCubicMomentum L → UniformCell2)
    (hq : ∃ k, q k ≠ 0) (a : Direction) (ha : a.dot a = 1)
    (h : (reading q a)^2 = 1/4) (u : Direction) (hu : u.dot u = 1) :
    reading q u = reading q a * a.dot u := by
  have hp : 0 < power Finset.univ (modes q) := by rw [native_power]; exact charge_pos q hq
  have hd : ∀ v : Direction, v.dot v = 1 → reading q v = v.dot (polarization q) := by
    intro v hv
    rw [reading_eq q hq v hv, mean_dot, polarization_eq q hq]
  have hb : (polarization q).dot (polarization q) ≤ 1/4 := by
    rw [polarization_eq q hq]
    exact polarization_bound _ _ hp
  have e := hd a ha
  have he : ((polarization q).x - reading q a * a.x)^2 +
      ((polarization q).y - reading q a * a.y)^2 +
      ((polarization q).z - reading q a * a.z)^2 ≤ 0 := by
    unfold Direction.dot at ha hb e
    linear_combination hb + (reading q a)^2 * ha + 2 * reading q a * e - h
  have zero (x y z : ℝ) (h0 : x^2 + y^2 + z^2 ≤ 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
    have hx : x^2 = 0 := by nlinarith [sq_nonneg y, sq_nonneg z]
    have hy : y^2 = 0 := by nlinarith [sq_nonneg z]
    have hz : z^2 = 0 := by nlinarith
    exact ⟨sq_eq_zero_iff.mp hx, sq_eq_zero_iff.mp hy, sq_eq_zero_iff.mp hz⟩
  obtain ⟨hx,hy,hz⟩ := zero _ _ _ he
  rw [hd u hu]
  unfold Direction.dot
  rw [sub_eq_zero.mp hx, sub_eq_zero.mp hy, sub_eq_zero.mp hz]
  ring

/-- The spin-half angular law for the integrated fractions, with no click postulate. -/
theorem angular_share (q : PeriodicCubicMomentum L → UniformCell2)
    (hq : ∃ k, q k ≠ 0) (a : Direction) (ha : a.dot a = 1)
    (h : (reading q a)^2 = 1/4) (u : Direction) (hu : u.dot u = 1)
    (r : ℝ) (hr : r^2 = 1) :
    share q u r = 1/2 + r * (reading q a * a.dot u) := by
  have hp : 0 < power Finset.univ (modes q) := by rw [native_power]; exact charge_pos q hq
  rw [share_eq, spin_fraction _ _ hp u hu r hr, ← reading_eq q hq u hu,
    sharp_direction q hq a ha h u hu]

/-- Every transverse sign receives one half for every phase of either
rest polarization, in either of the two cubical embeddings. -/
theorem transverse_half (i : Fin 2) (b : Bool) (z : PeriodicCubicMomentum L → ℂ)
    (hz : ∀ k, Complex.normSq (z k) = 1) (u : Direction) (hu : u.dot u = 1)
    (hs : (axisDir 0).dot u = 0) (r : ℝ) (hr : r^2 = 1) :
    cornerShare (rephase (prepared L i) z) b u r = 1/2 := by
  have h : (reading (prepared L i) (axisDir 0))^2 = 1/4 := by
    rw [(action_sharp L i).1]
    split <;> norm_num
  rw [corner_share_eq, share_rephase _ _ hz, angular_share _ (prepared_live L i) _
    (axis_unit 0) h u hu r hr, hs]
  ring

/-- A deterministic decision based solely on these two weights cannot
distinguish any two arrival phases. This does not constrain an extra reference. -/
theorem same_weight_decision (i : Fin 2) (b : Bool) (u : Direction) (hu : u.dot u = 1)
    (hs : (axisDir 0).dot u = 0) (choose : ℝ → ℝ → Bool)
    (z : PeriodicCubicMomentum L → ℂ) (hz : ∀ k, Complex.normSq (z k) = 1) :
    let s := cornerShare (rephase (prepared L i) z) b u
    choose (s 1) (s (-1)) = choose (1/2) (1/2) := by
  dsimp only
  rw [transverse_half i b z hz u hu hs 1 (by norm_num),
    transverse_half i b z hz u hu hs (-1) (by norm_num)]

end C19Pauli
