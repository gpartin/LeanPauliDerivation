# LeanPauliDerivation

**The three spin uncertainty inequalities hold exactly for the cubical Dirac readout on every nonzero finite packet.** Either polarization of a localized rest spinor attains equality for the perpendicular pair. All results use natural units with $\hbar=1$.

[Proof](LeanPauliDerivation/Basic.lean) · [Stages and pins](STAGES.md) · [Audit](Audit.lean)

## What the bound says

Let $S_a$ be the spin generator on one of the three coordinate axes. For any cyclic ordering $(a,b,c)$, Lean proves

$$
\Delta S_a\,\Delta S_b \geq \frac{|\langle S_c\rangle|}{2},
\qquad
(\Delta S_a)^2+\langle S_a\rangle^2=\frac14 .
$$

If spin along one axis has zero spread, its mean is either $+1/2$ or $-1/2$. Each other axis then has zero mean and spread $1/2$, the largest possible value. The perpendicular product is $1/4$. The right side depends on the state. There is no universal positive lower bound for every pair on every state.

| Stage | Lean result | What establishes it |
| --- | --- | --- |
| 1 | [Corner algebra](LeanPauliDerivation/Basic.lean#L23) | The minus embedding transfers the cyclic rotation commutators. The plus embedding transfers the spin square. Both represent the same generator. |
| 2 | [Packet moments](LeanPauliDerivation/Basic.lean#L70) | A common four-component norm, Hermitian spin operators and centering give the exact variance and preserve the imaginary part of the overlap. |
| 3 | [Bound and sharpness](LeanPauliDerivation/Basic.lean#L197) | The imported Heisenberg packet estimate bounds the overlap. Both rest polarizations attain equality on every normalized finite envelope. No larger coefficient works. |
| 4 | [Same packet](LeanPauliDerivation/Basic.lean#L298) | The existing C19 position–momentum inequality and the three spin bounds apply together to one localized finite spectral sum with nonzero intensity. |

## Stronger results in v1.1.0

The [arbitrary-direction proof](LeanPauliDerivation/Moments.lean) keeps the covariance as well as the commutator. Write $m$ for the vector of the three spin means. For any real directions $u,v$, Lean proves the exact identity

$$
V_u V_v - C_{uv}^2 - ((u\times v)\cdot m)^2/4
= |u\times v|^2(1-4|m|^2)/16 .
$$

Here $V$ is variance and $C$ is the real centered overlap divided by the common intensity. Positivity in direction $m$ forces $|m|^2 \le 1/4$. Thus the three variances sum to $3/4-|m|^2 \ge 1/2$, even when every individual product lower bound vanishes. The bound is sharp for both signs.

* [Corners](LeanPauliDerivation/Corners.lean) derives two orthogonal eigenspaces and the pair of projections from spin squared. The two independent embeddings are mutually orthogonal and each doubles the squared norm. This factor cancels in the normalized mean, spread and projected fractions. The transport basis in standard coordinates is $(\alpha_z,-\alpha_y,-\alpha_x)$.
* [Native amplitudes](LeanPauliDerivation/Native.lean) computes both projected weights directly from two complex transverse amplitudes per momentum. Fourier orthogonality identifies these weights with the totals of the projected synthesized field over a finite periodic lattice. The two signs sum to the positive phase charge.
* [Action](LeanPauliDerivation/Action.lean) extracts that charge from the V3.7 Lagrangian by taking its odd part under a velocity change in the phase direction. This is an exact identity for a quadratic kinetic energy. Nothing is evolved under a modified law. The potential cancels at fixed fields.
* [Measured bounds](LeanPauliDerivation/Measured.lean) proves the directional uncertainty relation and the exact covariance gap using the two projected fractions normalized by that action pairing. Both rest polarizations attain the three-axis minimum for every positive periodic side length.

The periodic theorem requires a nonzero set of positive-frequency amplitudes on the free mass-19 shell. The shell energy comes from the pinned Heisenberg readout. The periodic comparison is integrated, since interference can change the pointwise density. These assumptions differ from the arbitrary finite-window inequality. Neither a finite-step dispersion identity nor a probability law for a detector follows from the velocity pairing.

## What comes from the framework

The [V3.7 action and equations](https://github.com/gpartin/C19Core/tree/256162ba4119650411258c4776638458ad21a481) enter through the pinned C19Core library. [LeanDiracDerivation](https://github.com/gpartin/LeanDiracDerivation/blob/3dea633b9ffa47e35a7635211b951ea493977ada/LeanDirac/LorentzSpin.lean) supplies the rotation generators built from signed corner flips, the nonzero scale selected by rotation closure, and their action on both four-component copies. [LeanHeisenbergDerivation](https://github.com/gpartin/leanheisenbergderivation/tree/2a47943df4a08d96b7f576be3936fb00bf2bd116) supplies the finite packet, spinor norm, spectral construction and scalar Cauchy bound.

There are two appearances of one half. The spin eigenvalues come from the normalized rotation algebra. The factor multiplying the third mean comes from taking the imaginary part of a centered inner product. The proof checks that this coefficient is optimal. No new matrices, fitted coefficients or changes to the substrate are needed.

The general spin inequality is kinematic. Once the cubical representation is available, the proof uses its algebra and normalized squared amplitudes. It does not use a particular time evolution, require a uniform background for the inequality, or deduce a detector law from the action. The spectral example uses the free mass-19 reference sector. A finite envelope can mix frequencies. The result makes no assertion of nonlinear stability, persistent localization, or an experimental Born rule.

## Spin, phase and first contact in v1.2.0

[Phase and receiver results](PHASE.md) give the sharp-state angular law, the global phase symmetry of both V3.7 equations and the response of a receiver over one free update. Both transverse side weights are equal for either rest polarization. A separate coherent reference can distinguish relative phases. Counting the signs of that contrast requires explicit hypotheses, and individual detector outcomes remain open.

## Verification

With Lean 4.37.0 and Python installed, run the following from the repository root.

```sh
lake exe cache get
python -X utf8 verify.py
```

The verifier builds the library, rejects unapproved axioms in local declarations and checks that the selected endpoint proofs depend on the intended imports. It checks use of the V3.7 action by the normalized periodic result. The equations of motion are inspected separately. The algebraic checks cover finite windows and finite periodic lattices. There is no random seed or numerical tolerance.

The workspace registry can verify the same revision with `python -X utf8 c19.py verify LeanPauliDerivation`. LeanPool is not a dependency.

The verification harness adapts the [MIT-licensed Heisenberg harness](https://github.com/gpartin/leanheisenbergderivation/blob/2a47943df4a08d96b7f576be3936fb00bf2bd116/verify.py). The original notice is retained in [LICENSE](LICENSE).


## Reviewed LeanPool parity

The main proof library incorporates the reviewed directional covariance and embedding refactors from [LeanPool #1488](https://github.com/LeanPool/lean-pool/pull/1488) and the shared block product used by #1497. The original public phase-response branch is preserved in full, including the distinction between analog weights and exclusive receiver records. The compiled audit independently checks the corner commutator chain and the shared directional proof dependencies.

## Research manuscript

Greg Partin (2026), **Exact Spin Uncertainty and Sharp Covariance Bounds in the Cubical Dirac Readout**.
[Read the paper (PDF)](paper/paper.pdf) · [LaTeX source](paper/paper.tex) ·
[Paper citation and license](paper/README.md).
Published preprint: [DOI 10.5281/zenodo.25642137](https://doi.org/10.5281/zenodo.25642137).
The manuscript is licensed under CC BY-NC-ND 4.0; the existing code license is unchanged.

[Support independent mathematical research](https://emergentphysicslab.com/sponsor)

## Independent TauCeti target

The independent TauCeti Pauli matrix map is compared to the actual native spin generator read from the two component basis inputs. The rotation to conventional coordinates, both native blocks, product, commutator, determinant, traceless Hermitian range and projected weights have explicit theorem endpoints. A crossed-axis input gives two nonzero weights. This is a finite free-spin mathematical readout, not a detector or occupation result. The pinned library is [TauCeti 8da081f](https://github.com/TauCetiProject/TauCeti/tree/8da081f38942c3b2b4930ac863f772106d6ef9d8). See [`TauCetiComparison.lean`](LeanPauliDerivation/TauCetiComparison.lean). The earlier Physlib comparison remains unchanged.

## Independent Mathlib Hilbert operator comparison

The independent TauCeti matrix comparison additionally recovers the finite Hilbert operator via Mathlib’s `Matrix.toEuclideanLin` and its adjoint theorem. Both spinor blocks, matrix filter operators, the native norm-squared weights and complementary outcome sum are explicit. This establishes equivalent mathematical readouts to the earlier Physlib qubit API, not the same library type or any physical measurement result. See [`MathlibHilbertComparison.lean`](LeanPauliDerivation/MathlibHilbertComparison.lean).

The independent matrix and Hilbert operators compare actual native filter readouts for arbitrary direction and real filter parameter; no general idempotence or orthogonal-projection claim is made. For a unit direction and a sign satisfying `r^2 = 1`, the existing native `project_eigen` and `project_twice` prove the eigenvalue and idempotence properties. The opposite unit-direction projections are orthogonal by `project_orthogonal`. The independent Pauli generator is Hermitian under Mathlib's actual adjoint by `independent_pauli_adjoint`. These precise scopes match [LeanPool cleanup #1825](https://github.com/LeanPool/lean-pool/pull/1825) and its [accepted project card](https://github.com/LeanPool/lean-pool/blob/174604ded865ba82bccac6dccf348b375d045255/LeanPool/projects/c19-pauli.yaml). LeanPool acceptance is not a physical measurement claim or scientific peer review.
