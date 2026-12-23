import C19Core.Stationarity

/-! Exact phase equivariance for the full, two-layer V3.7 equations. -/
noncomputable section
namespace C19Pauli.Phase
open LeanEinstein.V37Substrate LeanEinstein.Stage1
open Stage1Native (stateLine stateDifferenceVelocity purePsiDirection pureChiDirection
  centeredSecondDifference psiMomentumPair chiMomentumPair psiEulerLagrangeForce
  chiEulerLagrangeForce c19Bond c3Line c3Add c3ScaleReal c3Zero)

variable {S : Type}

def turn (z : ℂ) (q : State S) : State S :=
  ⟨fun i j => z * q.psi i j, q.chi⟩

theorem norm_turn (z : ℂ) (hz : Complex.normSq z = 1) (v : C3) :
    density (fun j => z * v j) = density v := by
  simp [density, Complex.normSq_mul, hz]

private theorem area_turn (z : ℂ) (c v : C3) :
    wedge c (fun j => z * v j) = fun j => z * wedge c v j := by
  funext j
  fin_cases j <;> simp [wedge] <;> ring

private theorem delta_turn (z : ℂ) (u v : C3) :
    difference (fun j => z * u j) (fun j => z * v j) =
      fun j => z * difference u v j := by
  funext j
  simp [difference, mul_sub]

variable [Fintype S] (g : C19Lattice S) (h : ℝ)

theorem phase_potential (z : ℂ) (hz : Complex.normSq z = 1) (q : State S) :
    potential g (turn z q) = potential g q := by
  simp only [potential, turn, norm_turn z hz, area_turn, delta_turn]

theorem phase_step (z : ℂ) (hz : Complex.normSq z = 1) (p q r : State S) :
    twoStepAction g h (turn z p) (turn z q) (turn z r) = twoStepAction g h p q r := by
  have hk (a b : State S) : kinetic (stateDifferenceVelocity h (turn z a) (turn z b)) =
      kinetic (stateDifferenceVelocity h a b) := by
    have e (i : S) : (stateDifferenceVelocity h (turn z a) (turn z b)).psiDot i =
        fun j => z * (stateDifferenceVelocity h a b).psiDot i j := by
      funext j
      dsimp [stateDifferenceVelocity, turn]
      ring
    simp only [kinetic, e, norm_turn z hz]
    rfl
  simp only [twoStepAction, action, hk, phase_potential g z hz]

/-- Both original force laws, tested against every direction. -/
def FreeStep (p q r : State S) : Prop :=
  ∀ e : S → C3,
    psiMomentumPair (centeredSecondDifference h p q r) e =
      psiEulerLagrangeForce chi0 q (c19Bond g) e - LeanEinstein.FlatClock.variationDelta g q (purePsiDirection e) ∧
    chiMomentumPair 1 (centeredSecondDifference h p q r) e =
      chiEulerLagrangeForce chi0 q (c19Bond g) e - LeanEinstein.FlatClock.variationDelta g q (pureChiDirection e)

/-- One common phase on *all* Ψ sites, including apparatus matter, and
on all three layers preserves the complete nonlinear equations. -/
theorem free_turn (hh : h ≠ 0) (z : ℂ) (hz : Complex.normSq z = 1)
    (p q r : State S) (hf : FreeStep g h p q r) :
    FreeStep g h (turn z p) (turn z q) (turn z r) := by
  have hn : z ≠ 0 := by
    intro he
    simp [he] at hz
  have hs := (equations_of_motion g h hh p q r).mpr hf
  apply (equations_of_motion g h hh (turn z p) (turn z q) (turn z r)).mp
  intro e
  let d : S → C3 := fun i j => e i j / z
  have ep (t : ℝ) : stateLine (turn z q) (purePsiDirection e) t =
      turn z (stateLine q (purePsiDirection d) t) := by
    simp only [stateLine, purePsiDirection, turn, State.mk.injEq]
    refine ⟨?_,trivial⟩
    funext i j
    dsimp [c3Line, c3Add, c3ScaleReal, d]
    field_simp
  have ec (t : ℝ) : stateLine (turn z q) (pureChiDirection e) t =
      turn z (stateLine q (pureChiDirection e) t) := by
    simp [stateLine, pureChiDirection, turn, c3Line]
  simp only [ep, ec, phase_step g h z hz]
  exact ⟨(hs d).1, (hs e).2⟩

theorem history_turn (hh : h ≠ 0) (z : ℂ) (hz : Complex.normSq z = 1)
    (q : ℕ → State S) (hf : ∀ n, FreeStep g h (q n) (q (n+1)) (q (n+2))) :
    ∀ n, FreeStep g h (turn z (q n)) (turn z (q (n+1))) (turn z (q (n+2))) ∧
      ∀ i, density ((turn z (q n)).psi i) = density ((q n).psi i) ∧
        (turn z (q n)).chi i = (q n).chi i :=
  fun n => ⟨free_turn g h hh z hz _ _ _ (hf n), fun i => ⟨norm_turn z hz ((q n).psi i), rfl⟩⟩

end C19Pauli.Phase
