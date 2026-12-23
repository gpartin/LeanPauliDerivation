# Spin, phase and first contact · v1.2.0

**The amplitudes split equally. Nothing here selects one recorded outcome.**
A common turn of the entire system is unobservable in the quantities tested.
A phase difference between neighboring preparations can change the energy.
The following are distinct statements, with distinct hypotheses.

| Check | What Lean establishes |
| --- | --- |
| [P1 · integrated spin](LeanPauliDerivation/Phase.lean) | For sharp spin on any unit axis a, the fraction in sign r on axis u is ½ + r ⟨Sₐ⟩ (a · u). Both signs have weight ½ for u perpendicular to a. Independent phase factors per Fourier mode preserve integrated weights when common to both components of each mode. Both cubical embeddings of either rest polarization satisfy the result. A function of those weights alone gives the same answer at every such phase. |
| [P2 · global phase](LeanPauliDerivation/PhaseSymmetry.lean) | Multiplying every Ψ site and time layer by the same unit complex number while retaining χ gives another solution of both full force equations for every nonzero step on a finite C19 lattice. Every site's Ψ density and χ agree throughout the history. This transformation includes the apparatus. It is distinct from shifting one object relative to another. |
| [P3 · relative phase](LeanPauliDerivation/Contact.lean) | At one site compare the two reference preparations along axis 2. They have the same norm and opposite spin. For the same rephased rest input in all neighboring sites the signed difference in incident potential is −96 a Re(z) in the matched reference convention. Here a is the real reference amplitude per component and z is the complex phase of the input. The factor is 4 times the sum of the 18 weights, with both bond orientations included. Opposite phases reverse the sign. A quarter turn gives a tie. Reversing the minus reference while retaining its spin label can also produce a tie. The two preparations are separate trials. |
| [P4 · receiver update](LeanPauliDerivation/Receiver.lean) | In any free infinite-grid history, take a receiver with both transverse Ψ components initially zero for two layers. Its third component may carry energy. At the contact layer χ is axial with magnitude 19 at the receiver and all 18 neighbors. The neighbor transverse waves share either rest basis vector i and have arbitrary complex amplitudes zₙ. Their third components are unrestricted. The next transverse field is d times basis i, with d = 2 h² Σₙ wₙ zₙ. Applying the existing transverse spin filters for axis 2 gives squared norms |d|²/2 in **both** channels. A zero sum gives no transverse response. This is a necessary one-step law, conditional on the stated input. It does not construct a full experimental history or identify a local density with the integrated action charge. |
| [P5 · counts](LeanPauliDerivation/Contact.lean) | For any nonempty finite set of trials paired by negation of the incoming wave, with all reference settings fixed and no ties, exactly half the energy contrasts are positive and half are negative. Pairing is a hypothesis. The result counts signs of energy differences between preparations. |

P3 and P4 probe different apparatus configurations. The pair of cubical embeddings
in the Dirac proof represents two copies of the spin algebra. The proof does
not identify them with two localized objects moving around opposite faces.
A displacement of a localized carrier can change its overlap with an apparatus.

The [Stern–Gerlach spin example](https://bingweb.binghamton.edu/~suzuki/QuantumMechanicsFiles/1-1_Stern-Gerlach_experiment_with_S%3Dhalf.pdf)
motivates this comparison. The [Born rule](https://quantum.cloud.ibm.com/learning/en/courses/basics-of-quantum-information/single-systems/quantum-information)
connects squared amplitudes to outcome probabilities. These proofs use no probability postulate.

## Open question and failure analysis

**Issue** — A deterministic single outcome and an unconditional 50/50 histogram are unresolved.

**Why it matters** — A split field can occupy both channels in each trial.

**Symptoms** — P1 is invariant and P4 excites both channels together. P3's sign can flip or vanish while the spin weights stay fixed.

**Expected symptoms** — The same physical apparatus would evolve into one of two distinguishable stable records per trial, with relative frequencies following from independently specified preparations.

**Root cause** — No binary record has been identified in this receiver. The reference-energy contrast compares two initial conditions. Neither its sign nor phase pairing is a proven record-selection mechanism.

**Corrective action** — Specify two symmetric material outputs within the same evolving Ψ–χ history. Prove exclusive persistent records, then derive their frequencies from preparation symmetries and compare the angular law away from 90 degrees. Avoid adding a threshold or pairing arrivals to obtain the target.

## Reproduction and proof discovery

Run `python -X utf8 verify.py` with the pinned dependencies. The audit checks the local modules and selected dependency paths. Exact algebra only. No simulations, tolerances or fitted coefficients.

Start from LeanPauliDerivation 4c0db710ca5829745667ab531051e2e2903c5713.
Use its prepared_mean, spin_fraction, corner_action, action_charge_eq and
polarization_bound. Extend the transverse result to an arbitrary direction
and to rephased input, keeping both corner copies. Import the existing
C19Heisenberg.spinor and basis at 2a47943df4a08d96b7f576be3936fb00bf2bd116
and the LeanDirac rotation generators and spectral bridge at
3dea633b9ffa47e35a7635211b951ea493977ada. The pointwise native density
counterexample excludes interpreting an integrated weight as a local click.

Import C19Core 256162ba4119650411258c4776638458ad21a481 without changes.
Use Stage1.equations_of_motion to test a common phase change of all Ψ
at every time layer, then Stage1.incident_expansion to test a fixed
neighbor reference. The latter is a local comparison of initial data.
Use V3.7 complex triples, χ₀ = 19, B = 1, face/edge weights 2/1 and ℏ = 1.
Keep the free mass-19 positive-frequency periodic readout separate from
stationarity on a finite C19 lattice at arbitrary nonzero time spacing.
Neither a detector click nor a distribution of arrival phases is an input.
Audit the assumptions required for any counts. No new dynamics or random seed.

For the actual first update use the same pinned C19Core's
LeanEinstein.Stage1.FreelyEvolves and incident_is_native, together with
LeanEinstein.v37_site_slope. Compute the two transverse components at an
initially transverse-quiet receiver on the infinite lattice. Allow a nonzero
longitudinal Ψ there and leave the next χ unconstrained except by the native
equations. Check exact dependence on the neighbor wave, without replacing
a local field with an integrated spin density. Local phase changes need not
preserve potential energy (LeanGauge.potential_gap). No unchanged-χ history
or persistent transverse isolation is assumed.
