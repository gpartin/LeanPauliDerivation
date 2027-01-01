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
#print axioms copies_orthogonal
#print axioms spread8_embed
#print axioms corner_fractions
#print axioms covariance_gap
#print axioms sharp_sum
#print axioms both_attain_sum
#print axioms measured_weight
#print axioms native_variance_sum
#print axioms action_charge_eq
#print axioms exhaust_action
#print axioms action_uncertainty
#print axioms action_gap
#print axioms action_sum
#print axioms action_sharp
#print axioms corner_sum
#print axioms transverse_half
#print axioms same_weight_decision
#print axioms Phase.history_turn
#print axioms Contact.reference_spin
#print axioms Contact.reverse_reference
#print axioms Contact.slope
#print axioms Contact.sign_controls
#print axioms Contact.paired_counts
#print axioms Contact.common_input
#print axioms Receiver.first_response

/- Reject a regression to an assumed commutator, an independent normalization
or a second spectral state. Inspect proof and type dependencies together. -/
run_cmd do
  let env ← getEnv
  -- Review now uses the shared directional product in joint_packet. Audit
  -- the native corner commutator/intertwining chain independently.
  for (root, required) in [(``C19Pauli.commutator, [``LeanDirac.cubical_spin_commutator_01,
      ``LeanDirac.cubical_spin_commutator_12, ``LeanDirac.cubical_spin_commutator_20,
      ``LeanDirac.cubical_spin_intertwines_minus]),
      (``C19Pauli.both_copies, [``LeanDirac.cubical_spin_intertwines_minus,
        ``LeanDirac.cubical_spin_intertwines_plus]),
      (``C19Pauli.component_square, [``LeanDirac.standard_spin_component_square]),
      (``joint_packet, [``block_product, ``along_blocks, ``directional_product,
        ``covariance_gap, ``LeanDirac.standard_cubical_spin_is_hermitian,
      ``C19Heisenberg.Packet.dot_bound, ``C19Heisenberg.dirac_uncertainty,
      ``LeanDirac.finiteSpectralDiracField]),
      (``optimal_factor, [``both_spins, ``LeanDirac.native_cubical_spin_scale_eq_half,
         ``C19Heisenberg.rest_eq, ``C19Heisenberg.spinor_readings]),
      (``corner_fractions, [``embed_pair, ``embed_spin, ``both_copies, ``projection_density]),
      (``action_uncertainty, [``LeanEinstein.V37Substrate.action, ``Action.action_odd,
        ``LeanDirac.periodic_integrated_positive_packet_charge_bridge,
        ``LeanDirac.periodic_cell4_synthesis_real_pair, ``LeanDirac.canonical_spectral_readout_positive_phase,
        ``C19Heisenberg.shell_square, ``along_blocks, ``native_filter, ``directional_product,
        ``covariance_gap, ``polarization_bound]),
      (``action_sharp, [``prepared_eigen, ``action_charge_eq, ``total_equality]),
      (``same_weight_decision, [``transverse_half, ``share_rephase, ``sharp_direction,
        ``action_charge_eq, ``embed_pair, ``polarization_bound]),
      (``Phase.history_turn, [``Phase.phase_potential, ``LeanEinstein.Stage1.equations_of_motion,
        ``LeanEinstein.V37Substrate.action]),
      (``Contact.common_input, [``Contact.same_input, ``transverse_half, ``Contact.uniform_contrast,
        ``LeanEinstein.Stage1.incident_expansion, ``LeanEinstein.Stage1.bond_reciprocal]),
      (``Receiver.first_response, [``Receiver.next_transverse, ``Receiver.projected_step,
        ``LeanEinstein.v37_site_slope, ``LeanEinstein.Stage1.incident_is_native,
        ``LeanEinstein.Stage1.FreelyEvolves, ``Receiver.side_power, ``filter2]),
      (``Contact.paired_counts, [``Contact.reverse_gap, ``Contact.contrast]),
      (``corner_sum, [``embed_pair, ``embed_spin, ``both_copies, ``action_charge_eq,
        ``measured_weight, ``native_filter, ``total_bound])] do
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

#check C19Pauli.PhyslibComparison.spectral_weight_eq
#print axioms C19Pauli.PhyslibComparison.spectral_weight_eq
#check C19Pauli.PhyslibComparison.transverse_basis_witness
#print axioms C19Pauli.PhyslibComparison.transverse_basis_witness

#check C19Pauli.TauCetiComparison.generator_eq
#print axioms C19Pauli.TauCetiComparison.generator_eq
#check C19Pauli.TauCetiComparison.both_native_blocks
#print axioms C19Pauli.TauCetiComparison.both_native_blocks
#check C19Pauli.TauCetiComparison.native_product
#print axioms C19Pauli.TauCetiComparison.native_product
#check C19Pauli.TauCetiComparison.native_commutator
#print axioms C19Pauli.TauCetiComparison.native_commutator
#check C19Pauli.TauCetiComparison.native_determinant
#print axioms C19Pauli.TauCetiComparison.native_determinant
#check C19Pauli.TauCetiComparison.native_range
#print axioms C19Pauli.TauCetiComparison.native_range
#check C19Pauli.TauCetiComparison.both_native_projections
#print axioms C19Pauli.TauCetiComparison.both_native_projections
#check C19Pauli.TauCetiComparison.projected_weight
#print axioms C19Pauli.TauCetiComparison.projected_weight
#check C19Pauli.TauCetiComparison.crossed_axis_witness
#print axioms C19Pauli.TauCetiComparison.crossed_axis_witness

run_cmd do
  let env ← getEnv
  for (root, required) in [(``C19Pauli.TauCetiComparison.both_native_blocks, [``C19Pauli.along_blocks, ``TauCeti.pauli]),
      (``C19Pauli.TauCetiComparison.native_product, [``C19Pauli.TauCetiComparison.nativeGenerator, ``C19Pauli.TauCetiComparison.generator_eq, ``TauCeti.pauli_mul_pauli]),
      (``C19Pauli.TauCetiComparison.native_commutator, [``TauCeti.pauli_mul_sub_mul_pauli]),
      (``C19Pauli.TauCetiComparison.native_determinant, [``TauCeti.det_pauli]),
      (``C19Pauli.TauCetiComparison.native_range, [``TauCeti.exists_pauli_eq_iff]),
      (``C19Pauli.TauCetiComparison.projected_weight, [``C19Pauli.nativeWeight, ``TauCeti.pauli])] do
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
    logInfo m!"Verified independent target dependencies of {root}"

#check C19Pauli.MathlibHilbertComparison.independent_pauli_adjoint
#print axioms C19Pauli.MathlibHilbertComparison.independent_pauli_adjoint
#check C19Pauli.MathlibHilbertComparison.operator_readout
#print axioms C19Pauli.MathlibHilbertComparison.operator_readout
#check C19Pauli.MathlibHilbertComparison.both_hilbert_projections
#print axioms C19Pauli.MathlibHilbertComparison.both_hilbert_projections
#check C19Pauli.MathlibHilbertComparison.hilbert_operator_weights
#print axioms C19Pauli.MathlibHilbertComparison.hilbert_operator_weights
#check C19Pauli.MathlibHilbertComparison.hilbert_complementary_pair
#print axioms C19Pauli.MathlibHilbertComparison.hilbert_complementary_pair
#check C19Pauli.MathlibHilbertComparison.hilbert_nonzero_projection_witness
#print axioms C19Pauli.MathlibHilbertComparison.hilbert_nonzero_projection_witness

run_cmd do
  let env ← getEnv
  for (root, required) in [(``C19Pauli.MathlibHilbertComparison.independent_pauli_adjoint, [``Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ``TauCeti.isHermitian_pauli]),
      (``C19Pauli.MathlibHilbertComparison.operator_readout, [``C19Pauli.TauCetiComparison.spin_readout]),
      (``C19Pauli.MathlibHilbertComparison.both_hilbert_projections, [``C19Pauli.projected_blocks]),
      (``C19Pauli.MathlibHilbertComparison.hilbert_operator_weights, [``C19Pauli.nativeWeight, ``C19Pauli.MathlibHilbertComparison.hilbert_projection_norm]),
      (``C19Pauli.MathlibHilbertComparison.hilbert_complementary_pair, [``C19Pauli.MathlibHilbertComparison.projection_operator_readout]),
      (``C19Pauli.MathlibHilbertComparison.hilbert_nonzero_projection_witness, [``C19Pauli.TauCetiComparison.crossed_axis_witness])] do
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
    logInfo m!"Verified independent operator dependencies of {root}"

#check C19Pauli.MathlibHilbertComparison.both_hilbert_blocks
#print axioms C19Pauli.MathlibHilbertComparison.both_hilbert_blocks
