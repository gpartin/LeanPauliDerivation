# Spin extension plan · v1.1.0

Preserve LeanPauliDerivation f636dce3a4db38aabe84a502b57b552209236105 as Basic.
Import unchanged C19Core 256162ba4119650411258c4776638458ad21a481 and its stationarity interface.
Use the V3.7 free sector with complex triples, χ₀ = 19, B = 1, C19 face and edge weights 2 and 1, ℏ = 1.
Import LeanDiracDerivation 3dea633b9ffa47e35a7635211b951ea493977ada and leanheisenbergderivation 2a47943df4a08d96b7f576be3936fb00bf2bd116.
The existing corner spin intertwiners, periodic_integrated_positive_packet_charge_bridge,
periodic_cell4_synthesis_real_pair, canonical_spectral_readout_positive_phase, rest_eq and Packet.dot_bound
remain provider results. No extra force, spin register or evolution law.

1. Prove the exact inner product scale and mutual orthogonality of the two embeddings. Transport spin means,
spreads and both spectral weights. Use the inherited axis order (αz, −αy, −αx).
2. Pull the two projected weights back to the same transverse Fourier amplitudes on a finite torus.
Respect positive_packet_pointwise_native_density_is_not_dirac_density. Only the integrated identification is intended.
Keep the continuum shell in the free readout distinct from finite-spacing evolution.
3. Derive the arbitrary-axis covariance relation and sharp variance sum on finite data. Link to the original
window, saturating preparations and the periodic native result. Exact proofs, no numerics or claim about detector outcomes.

Compute the velocity pairing directly from the V3.7 action at the pinned revision. Compare against periodic_positive_native_packet_charge on that same positive shell. Do not identify arbitrary negative-frequency or local densities.
