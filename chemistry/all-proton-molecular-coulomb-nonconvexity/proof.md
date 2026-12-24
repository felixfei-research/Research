# A negative-hydrogen-dimer construction for molecular Coulomb energy nonconvexity

**Felix Dongting Fei**  
December 24, 2026 (revised; original manuscript December 17)

**Abstract.** We give a negative-hydrogen-dimer construction of electron-number nonconvexity for eighteen fixed coplanar protons: \(2E(27)>E(26)+E(28)\) for the exact nonrelativistic electronic ground energies, with each of the three sectors strictly bound. The construction uses six negative hydrogen dimers to implement the site energies in the six-site example of Di Marino, Lewin and Nenna. Integer-charge nonconvexity, including strictly bound negative ions, was already obtained in Paliwal's public proof draft; earlier separated-proton results also imply the particle counts considered here. We retain the different construction, without a priority or first-resolution claim.

## Statement

Use atomic units, with electron kinetic energy \(-\Delta/2\), and write \(E(N)\) for the ground energy of \(N\) spin-\(1/2\) fermionic electrons in the field of the fixed nuclei, including nuclear repulsion.

**Theorem.** There are eighteen distinct coplanar nuclear positions, all of charge \(+1\), for which
\[
 2E(27)>E(26)+E(28),\qquad E(n)<E(n-1)\quad(n=26,27,28).
\]
By the HVZ theorem, these three ground energies lie strictly below their respective ionization thresholds. The same second difference is obtained if the nuclear repulsion is omitted. The theorem concerns clamped nuclei, not a stable equilibrium geometry.

The underlying six-site instance is due to Di Marino, Lewin and Nenna [1, Eqs. (22), (27)]. Their continuum construction has fractional individual nuclear charges, and their Section 6 asks about integer charges. Martínez González and Ayers [2] give related discrete examples and propose integer-charge molecular candidates; Gould, Burgess, O'Regan and Kronik [3] give further planar electronic-structure evidence. Here every nucleus is a proton and the conclusion is for exact continuum energies.

Paliwal [7, core Theorem 1.1 and §7; extension Theorem 2.1, Lemma 5.1] gave an earlier all-proton negative-ion example with all three compared sectors strictly bound. Goel [8, §4.4 and Proposition 4.1] provides related positive-ion constructions and publicly cited Paliwal's fixed proof revision by December 13, 2026. Our original version was publicly available by December 18, 2026, 00:39:57 UTC ([fixed version](https://github.com/felixfei-research/Research/blob/735eca52d3fca7bf2aca922e17e0525fa29aa1f5/chemistry/all-proton-molecular-coulomb-nonconvexity/proof.pdf)).

Jiang and Liu [9, Theorem 1.1, Proposition 3.1 and Corollary 6.1] independently gave an explicit nine-proton positive-ion example, established the separated-proton expansion on both sides of neutrality (including a negative-ion violation at fifteen electrons), and programmed arbitrary discrete local prices for positive-ion vacancies by polarization in widely separated proton pairs. Their first public version is dated December 14, 2026; the December 16 revision records an author-name spelling correction. Their positive-ion programming is prior art, not a claim of this work. The different fixed negative-dimer mechanism below is retained only as an alternative construction of the stated example.

Indeed, the earlier separated-proton estimate also implies the exact eighteen-proton and 26–28-electron existence statement above. Starting from Paliwal's ten-point configuration, append six shadow points as in his Lemma 5.1, preserving the discrete minima \(C_6,C_7,C_8\). Append two further, mutually distant sites far from these sixteen sites, in the same plane. For the enlarged configuration the discrete minima \(C'_k\) tend to \(C_{k-2}\) for \(k=8,9,10\): a minimizing subset contains at most two distant sites, the old minima are nondecreasing in cardinality, and taking both distant sites gives the reverse limiting bound. The strict negative second difference survives at finite separation. Theorem 2.1 of the extension then gives \(E_L(18+k)=18e_1-Ik+C'_k/L+O(L^{-4/3})\), using our convention including nuclear repulsion. Thus the three bound sectors and the nonconvexity follow. The present note instead illustrates how fixed negative hydrogen dimers can pin occupancies and program repulsive effective site prices. No first-resolution claim is made, either for integer nuclear charges or for these particular electron counts.

## Atomic input

Let \(e_n\) be the energy of one proton with \(n\) electrons. Then \(e_0=0\), \(e_1=-1/2\) and \(e_2=-1/2-I\) with \(0<I<1/2\). Binding of \(\mathrm H^-\) follows, for example, from the classical symmetrized two-exponential variational trial [4]. The attained two-electron spatial ground state is positive, rotation invariant and exchange symmetric by positivity improvement, so it is compatible with singlet spin. Positive electron repulsion gives \(e_2>-1\). Lieb's bound \(N<2Z+1\) for strict binding [5], HVZ, and monotonicity under free-electron escape yield \(e_n=e_2\) for every \(n\ge3\). Consequently \(e_n+In\) has precisely the minimizers \(n=1,2\). Every bound atomic state used below decays exponentially by the usual Agmon estimate below the first ionization threshold.

## A negative hydrogen dimer with pinned occupancy

Let \(f_n(R)\) denote the energy for two fixed protons separated by \(R\), with nuclear repulsion \(+1/R\). For neutral hydrogen the spinful van der Waals law of Anapolitanos–Sigal [10, Theorem 1.2] and Anapolitanos–Lewin–Roth [11, Theorems 2 and 5, Remark 7] gives \(f_2(R)=2e_1+O(R^{-6})\) after the kinetic-unit conversion \(f_2(R)=2f_2^{(-\Delta)}(2R)\). The charge-transfer condition for the two hydrogen atoms holds since \(e_2+e_0>2e_1\); the latter reference explicitly covers the physical two-spin molecule. Anapolitanos's remainder estimate [6] is spinless and is not used as the spinful lower bound. Only the lower bound is needed. We first prove
\[
 f_3(R)\le e_2+e_1-cR^{-4}\qquad(R\text{ sufficiently large})
\]
for some \(c>0\). Put the bound singlet \(\mathrm H^-\) at the first proton, cut it off smoothly and radially in each electron coordinate at radius \(R^\theta\), \(1/2<\theta<1\), and normalize. Its total charge, including its proton, is \(-1\), and its charge density is spherical. Outside this support its electrostatic potential equals \(-1/d\) at distance \(d\), by Newton's theorem. Thus all cross interactions with the other proton at \(R\mathbf e\) and its electron at \(R\mathbf e+y\) give the external one-electron perturbation
\[
 W_R(y)=|R\mathbf e+y|^{-1}-R^{-1}.
\]
Let \(\phi_R\) be the normalized radial cutoff of the hydrogen \(1s\) state \(\phi\) at radius \(R^\theta\). Perturb it to the normalization of \(\phi_R+t\eta\), where \(\eta\) is a real, compactly supported odd function with \(d=\langle\eta,(\mathbf e\cdot y)\phi\rangle>0\). One has \(\langle\phi_R,W_R\phi_R\rangle=0\) by Newton's theorem. The off-diagonal matrix element is \(-dR^{-2}+O(R^{-3})\) up to exponentially small cutoff error. Put \(A=\langle\eta,(H_{\mathrm H}-e_1)\eta\rangle>0\) by oddness and isolation of the hydrogen ground state. The unperturbed cross term is zero by parity, and the \(\eta\)-diagonal of \(W_R\) is \(O(R^{-2})\). With \(t=(d/A)R^{-2}\), the energy gain is \(-d^2A^{-1}R^{-4}+o(R^{-4})\). The localized clusters occupy disjoint support balls. The normalized antisymmetrized product has exactly the same expectation as the direct product, because distinct permuted assignments have disjoint supports and the Hamiltonian is permutation invariant. This proves the estimate. In particular, \(f_3(R)+3I<f_2(R)+2I\) for large \(R\); hence \(f_3(R)<f_2(R)\) and the dimer has a bound three-electron ground state.

To compare all other occupations, localize by the product IMS identity with two core balls of radius \(R^\theta\) and their exterior. Exterior kinetic and repulsive terms can be discarded, exterior attractions cost at most \(C_nR^{-\theta}\), the cross terms between the cores are \(O(R^{-1})\), and the IMS error is \(O(R^{-2\theta})\). Each localized wavefunction is antisymmetric within an assignment group, so conditional slicing gives \(e_a,e_b\) as its fermionic intra-core lower bounds. For fixed \(n\) this implies
\[
 \liminf_{R\to\infty} f_n(R)\ge \min_{\substack{a,b\ge0\\a+b\le n}}(e_a+e_b).
\]
For \(n=4\), exactly the \((2,2)\) allocation attains \(2e_2\); all other allocations have a fixed positive gap. The \((2,2)\) cross energy including nuclear repulsion is \(+R^{-1}+O(R^{\theta-2})\), by replacing cross distances by \(R\) and noting that both net charges are \(-1\). The product of two cut-off bound \(\mathrm H^-\) states matches the lower bound, giving \(f_4(R)=2e_2+R^{-1}+o(R^{-1})\). Thus \(f_4(R)+4I>f_3(R)+3I\) for large \(R\). For \(5\le n\le28\), the leading lower bound suffices: the limiting lower gap is at least \((n-4)I>0\). For \(n=0,1\), the leading bounds are \(0,e_1\); the gaps are positive because \(f_3+3I\le2e_1+2I\) and \(I<1/2\). Fix \(R\) so large that the unique minimum of \(f_n(R)+In\) on \(0\le n\le28\) is \(n=3\), with a positive margin. No binding at occupations above three was assumed.

## Discrete instance and repulsive shifts

Take the planar positions \(P_i\) from [1], in the order
\[
 (-0.7,0),\ (0.7,0),\ (1.7,0),\ (-1.7,0),\
 (0,\sqrt{0.51}),\ (0,-\sqrt{0.51}),
\]
and \(v=(-2.1665,-2.1665,-1.4109,-1.4109,-1.9934,-1.9934)\). Define
\[
 F_k(v)=\min_{|S|=k}\left(\sum_{i\in S}v_i+
               \sum_{\substack{i<j\\i,j\in S}}|P_i-P_j|^{-1}\right).
\]
The squared distances have the form \(n/100\) with \(n\in\{100,196,204,340,576,1156\}\). Lower integer numerators on scale \(10^4\) for \(10/\sqrt n\), in the same order, are \(10000,7142,7001,5423,4166,2941\), as certified by \(k^2n\le10^{10}<(k+1)^2n\). The upper numerators are \(k+1\). For the triples the minimum integer lower total is \(-36131\); it is obtained by enumerating the 64 membership masks and retaining those with three bits, adding the three lower pair numerators to the three site numerators. For size two use test set \(\{1,2\}\), giving upper \(-36187/10^4\). For size four use \(\{3,4,5,6\}\), giving upper \(-36446/10^4\). Thus
\[
 2F_3(v)-F_2(v)-F_4(v)\ge371/10^4>0 .
\]
The accompanying integer-only script independently checks these inequalities.

Adding a common constant \(W\) to the weights changes \(F_k\) by \(kW\). Choose \(W=10^6\) and set
\[
 \varepsilon_i=\left(W+v_i-\sum_{j\ne i}|P_i-P_j|^{-1}\right)^{-1},
 \qquad Q_i=P_i+\varepsilon_i\mathbf e,
 \qquad w_i=\sum_j |P_i-Q_j|^{-1},
\]
where \(\mathbf e\) is one fixed in-plane unit vector. Different \(P_i\) have distances at least \(1\), so \(0<\varepsilon_i<2\cdot10^{-6}\). For the matched site the shift is exactly \(1/\varepsilon_i\), and for the five other sites the inverse-distance perturbation gives
\[
 \max_i |w_i-W-v_i|
 \le \frac{5\cdot2\cdot10^{-6}}{1-2\cdot10^{-6}}<1.1\cdot10^{-5}.
\]
Since \(|F_k(w)-kW-F_k(v)|\le k\max_i|w_i-W-v_i|\), the positive second difference survives. The shifts are repulsive, from negatively charged spectators.

## Exact large-separation energy

Put the active protons at \(LP_i\) and the spectator protons at \(LQ_i\pm(R/2)\mathbf e\), keeping \(R\) fixed and taking \(L\) large. All eighteen positions are distinct and coplanar. Let \(N=24+k\), \(1\le k\le4\), and add the constant \(IN\) while comparing allocations. The six active atoms minimize their shifted energy at occupations one or two. The six dimers minimize it only at occupation three. An exterior electron costs \(I\) in the shifted comparison. Therefore a fixed gap \(g>0\) separates every excluded allocation from the permitted allocations, which have exactly \(k\) doubly occupied active atoms.

For the exact lower bound use spatial localization to the twelve macro balls of radius \(L^\theta\), and the exterior, in every electron coordinate. Their centers have fixed positive scaled separation. Product IMS costs \(O(L^{-2\theta})\). In each fiber the localized wavefunction is antisymmetric within each assignment group; slicing in the other coordinates gives the corresponding fermionic spectral infima, whether or not they are attained. Dropping exterior kinetic and repulsive energies and bounding exterior attractions below by \(-CL^{-\theta}\) costs \(o(1)\); cross interactions of localized clusters cost \(O(L^{-1})\). The fixed gap \(g\) then excludes wrong allocations and exterior particles from the minimum. For a permitted fiber every intercluster inverse distance can be replaced by the reciprocal of \(L\) times the distance of the centers, with pointwise error \(O(L^{\theta-2})\) (the fixed dimer radius only affects the same bound). Thus the leading contribution is the product of net charges. These errors and IMS are \(o(L^{-1})\). For the upper bound use the antisymmetrized product of the localized exact bound cluster states in any permitted allocation. Exponential decay makes the cutoffs cost \(o(L^{-1})\), and the same pointwise estimate applies to the intercluster interaction.

Consequently, writing \(C_{\mathrm{spec}}=\sum_{i<j}|Q_i-Q_j|^{-1}\), we obtain
\[
 E(24+k;L)=6e_1+6f_3(R)-Ik+
       L^{-1}\bigl(C_{\mathrm{spec}}+F_k(w)\bigr)+o(L^{-1}).
\]
Each spectator and each doubly occupied active atom has charge \(-1\); all remaining active atoms are neutral. This explains the spectator constant, site shifts and pair terms. The constant and affine terms cancel from the second difference, proving the strict reversal for sufficiently large \(L\). The same formula for \(k=1,2,3,4\) gives \(E(n-1)-E(n)=I+o(1)>0\) for \(n=26,27,28\). HVZ completes the strict binding assertion.

## References

1. S. Di Marino, M. Lewin and L. Nenna. [Ground state energy is not always convex in the number of electrons](https://arxiv.org/abs/2409.08632v3), version 3.
2. M. Martínez González and P. W. Ayers. [Counterexamples to the convexity of the energy for Coulomb particles](https://doi.org/10.1021/acs.jpclett.5c03648). J. Phys. Chem. Lett. 17 (2026), 2524–2529.
3. T. Gould, A. C. Burgess, D. D. O'Regan and L. Kronik. [Planar counter-examples to the convexity conjecture of electronic structure theory: A step toward experimental realisation of a surprising phenomenon](https://arxiv.org/abs/2612.19320).
4. S. Chandrasekhar. [Some remarks on the negative hydrogen ion and its absorption coefficient](https://articles.adsabs.harvard.edu/pdf/1944ApJ...100..176C). Astrophys. J. 100 (1944), 176.
5. E. H. Lieb. [Bound on the maximum negative ionization of atoms and molecules](https://doi.org/10.1103/PhysRevA.29.3018). Phys. Rev. A 29 (1984), 3018–3028.
6. I. Anapolitanos. [Remainder estimates for the long range behavior of the van der Waals interaction energy](https://arxiv.org/abs/1308.4808).
7. P. Paliwal. [Integer-charge electron-number convexity counterexamples](https://github.com/betterclever/integer-charge-convexity/tree/6e73e1e76dc929ee550ebf3cdafb677b10bb0fe8), public review proof draft, fixed revision 6e73e1e7, dated August 1, 2026; cited in Goel's public December 13 preprint. Core proof and *Infinite families generated by the ten-proton electron-number-convexity gadget*.
8. D. Goel. [Coulomb Fluctuations Reach √(2N) with Macroscopic Electron Jumps in Positive Ions](https://hexagonmath.org/2612.01736v1), Hexagon 2612.01736v1, December 13, 2026.

9. G. Jiang and X. Liu. [Nonconvexity of the ground-state energy in electron number for nine fixed protons](https://hexagonmath.org/2612.01926v2), Hexagon 2612.01926v2, first public version December 14, 2026; version 2 December 16, 2026.
10. I. Anapolitanos and I. M. Sigal. [Long range behaviour of van der Waals force](https://arxiv.org/abs/1205.4652v2), Comm. Pure Appl. Math. 70 (2017), 1633–1671.
11. I. Anapolitanos, M. Lewin and M. Roth. [Differentiability of the van der Waals interaction between two atoms](https://arxiv.org/abs/1902.06683).
