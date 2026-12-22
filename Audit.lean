import LeanPauliDerivation
import Mathlib.Util.AssertNoSorry

open Lean Elab Command
open C19Pauli

#check LeanDirac.substrate_action
#check LeanEinstein.Stage1.equations_of_motion
#check LeanDirac.native_cubical_spin_scale_eq_half
#check LeanDirac.cubical_spin_intertwines_plus
#check LeanDirac.cubical_spin_intertwines_minus
#check LeanDirac.standard_cubical_spin_is_hermitian
#check C19Heisenberg.Packet.dot_bound
#check C19Heisenberg.dirac_uncertainty
#check joint_packet
#check both_spins
#check optimal_factor

run_cmd do
  let env ← getEnv
  for h : idx in *...env.header.moduleNames.size do
    let mod := env.header.moduleNames[idx]
    if (`LeanPauliDerivation).isPrefixOf mod then
      let decls := env.header.moduleData[idx]!.constNames
      for n in decls do
        unless (env.find? n).isSome do throwError "missing declaration {n}"
        for ax in (← Lean.collectAxioms n) do
          unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
            throwError "{n} depends on unapproved axiom {ax}"
      logInfo m!"AUDITED_MODULE {mod}"

#print axioms C19Pauli.commutator
#print axioms component_square
#print axioms variance
#print axioms uncertainty
#print axioms transverse
#print axioms both_spins
#print axioms maximum_spread
#print axioms optimal_factor
#print axioms joint_packet

/- Reject a regression to an assumed commutator, an independent normalization
or a second spectral state. Inspect proof and type dependencies together. -/
run_cmd do
  let env ← getEnv
  for (root, required) in [(``joint_packet, [``LeanDirac.cubical_spin_commutator_01,
      ``LeanDirac.cubical_spin_commutator_12, ``LeanDirac.cubical_spin_commutator_20,
      ``LeanDirac.cubical_spin_intertwines_minus, ``LeanDirac.cubical_spin_intertwines_plus,
      ``LeanDirac.cubical_spin_component_square, ``LeanDirac.standard_cubical_spin_is_hermitian,
      ``C19Heisenberg.Packet.dot_bound, ``C19Heisenberg.dirac_uncertainty,
      ``LeanDirac.finiteSpectralDiracField]),
      (``optimal_factor, [``both_spins, ``LeanDirac.native_cubical_spin_scale_eq_half,
        ``C19Heisenberg.rest_eq, ``C19Heisenberg.spinor_readings])] do
    let mut todo := [root]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let n := todo.head!
      todo := todo.tail!
      if seen.contains n then continue
      seen := seen.insert n
      if let some ci := env.find? n then
        for d in ci.getUsedConstantsAsSet do
          if !seen.contains d then todo := d :: todo
    for k in required do
      unless seen.contains k do throwError "{root} no longer uses {k}"
    logInfo m!"Verified dependencies of {root} ({required.length} required links)"
