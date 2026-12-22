# Pauli spin uncertainty · proof plan

Target a snapshot of the V3.7 free cubical spinor sector in lattice units with ℏ = 1. The C19 stencil has six faces of weight 2 and twelve edges of weight 1. χ₀ = 19 and B = 1. No extra field, spin update, force, time limit or probability postulate is introduced.

## Provider decisions

* Import C19Core at `256162ba4119650411258c4776638458ad21a481`. Check `LeanDirac.substrate_action` and `LeanEinstein.Stage1.equations_of_motion` for the finite-lattice stationarity interface. Its nonzero time step and two field equations remain unchanged. The result below concerns observables, so it requires no time integration.
* Import LeanDiracDerivation at `3dea633b9ffa47e35a7635211b951ea493977ada`. Use `native_cubical_spin_scale_eq_half`, `cubical_spin_commutator_01` and its cyclic versions, `cubical_spin_component_square`, both `cubical_spin_intertwines` maps and `standard_cubical_spin_is_hermitian`. The rotation convention selects the nonzero scale by closure. Keep the two embeddings distinct.
* Import leanheisenbergderivation at `2a47943df4a08d96b7f576be3936fb00bf2bd116`. Reuse `SpinField`, `intensity_eq`, `Packet.dot_bound` and `dirac_uncertainty`. Generalize centering to operators that mix components. The existing componentwise position and momentum operators alone do not implement spin. A phase charge and spinor norm need not agree pointwise under interference.

## Stages verified in Lean 4.36.0

1. Transfer the three corner commutators and the component square to the four-component representation by injectivity. Check both embeddings. No Pauli matrices are entered as data.
2. Build the spin means and variances from amplitudes in one finite window on ℤ³. Prove the quarter second moment and the identity for the imaginary part of a centered overlap. Centering must leave that imaginary part unchanged.
3. Apply the packet norm inequality across all four components to obtain the cyclic spin uncertainty inequalities. Show that vanishing spread on one axis forces both other spreads to equal one half. Exhibit sharp, nonzero witnesses for both signs.
4. Instantiate the result on the very same finite spectral Dirac packet as the Heisenberg theorem, including interference and its full halo. Verify all local declarations using only standard Lean axioms. Keep the exact finite-spacing position correction.

The finite packet is spatial data at one instant. Localization need not preserve pure positive energy. A physical detector model, a particle interpretation of the density and nonlinear time evolution lie outside these claims.

## Strengthening the same results

The [extension plan](EXTENSIONS.md) records the provider decisions. The direct imports are unchanged at the package level. The original file is preserved in LeanPauliDerivation/Basic.lean.

1. `embed_pair`, `copies_orthogonal`, `mean8_embed`, `spread8_embed` and `corner_fractions` compare both eight-corner copies to the windowed four-component measurements.
2. `mode_weight` and `measured_weight` compute the two weights using native transverse modes. `action_charge_eq` and `exhaust_action` identify their sum with an action variation. `corner_action` compares both sector readings with this very same normalization. This uses a nonzero positive-frequency preparation on a finite periodic lattice.
3. `covariance_gap` and `directional_uncertainty` give the exact excess and bound for arbitrary directions. `action_uncertainty` uses arbitrary unit measurement axes. `sharp_sum`, `corner_sum` and `action_sharp` establish the three-axis bound and sharpness. Zero momentum supports both equality cases for every nonzero torus side length.

The rotation normalization and choice of squared-amplitude observables remain explicit. V3.7 supplies the total normalization via its kinetic term. The potential is identical at the two velocity arguments. No dynamical selection of spin measurements is claimed.
