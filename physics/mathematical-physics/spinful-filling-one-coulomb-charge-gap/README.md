[Research](../../../README.md) / [Mathematical physics](../README.md) · [All papers](../../../catalog/index.md)

# Uniform charge gap of the spinful filling-one Coulomb lowest Landau level

Felix Dongting Fei · December 17, 2026

[**Paper**](proof.pdf) · [LaTeX](proof.tex) · [Proof](proof.md) · [BibTeX](citation.bib)

At filling one and zero Zeeman energy, the combined energy cost of adding and removing an electron stays bounded away from zero as the magnetic flux grows. The bound holds after minimization over **all spin sectors**.

[Sondhi and collaborators (1993)](https://doi.org/10.1103/PhysRevB.47.16419) described charged spin textures in a long-wavelength model. The microscopic estimate here requires no assumption about the spin texture of a lowest-energy charged excitation.

Let $E_M(n)$ denote the ground energy of $n$ electrons in the lowest Landau level on the square torus of area $2\pi M$, with two spin states, zero twists and zero Zeeman energy. For the zero-mean periodic Coulomb interaction there is a constant $c>0$ such that, for all sufficiently large integer fluxes $M$,

$$
E_M(M+1)+E_M(M-1)-2E_M(M)\ge c.
$$

The [neutral excitation gap for a Laughlin contact parent](../laughlin-gap-slow-positive-magnetic-fields/README.md) concerns a different interaction and a fixed particle number.

## Proof

A weighted sum of integer occupation deviations detects a change in particle number. Averaging its square over magnetic translations permits comparison with the positive Coulomb form. The same argument gives a lower bound linear in the deviation from filling one for the shifted form in a fixed relative window.

<!-- proof packages -->

## Lean

The [complete original physical theorem](lean-full-paper/README.md) proves the actual full magnetic eigenbasis, unrestricted spin/tensor sector, original charge activation and linear doping bounds, without an external spectral-basis assumption (36 new verified native Lean modules /92 audit events). The earlier [square-torus theorem](lean-entire-physical-square-LLL/README.md) used the complete Landau basis of Périce as classical spectral input.

<details>
<summary>6 proof packages</summary>

- [Finite integer-occupation detector](lean/README.md)
- [The full square-torus physical LLL sector](lean-entire-physical-square-LLL/README.md)
- [Spinful filling-one LLL: finite projected Fourier model](lean-finite-fourier-charge-gap/README.md)
- [Complete physical spinful filling-one Coulomb lowest-Landau-level charge-gap theorem](lean-full-paper/README.md)
- [Torus heat detector: Weyl expansion and Coulomb comparison](lean-torus-heat-coulomb/README.md)
- [Explicit torus theta compression and distinct-particle Fourier form](lean-torus-theta-compression/README.md)

</details>

<!-- /proof packages -->
