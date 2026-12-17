# Integer-power asymptotics at the critical charge of a two-electron atom

Felix Dongting Fei · December 17, 2026


The ground-state eigenvalue of the fixed-nucleus two-electron Coulomb atom is smooth to the actual ionization threshold from the bound side. Its expansion there contains only integer powers, with coefficients and remainders controlled by squared factorials. Optimal truncation gives a stretched-exponential remainder. We use a weighted inverse on the complement of the threshold ground state and perturbative quasimodes; no continuation of an unbound resonance is assumed.



In atomic units and after scaling out the nuclear charge, work on the symmetric spatial subspace of $L^2(\mathbb R^6)$ with
$$
 H_g=h(1)+h(2)+gV,\qquad
 h=-\tfrac12\Delta-|x|^{-1},\quad V=|x-y|^{-1},\quad g=1/Z .
$$
The bottom of the essential spectrum is $-1/2$. Let $g_c>1$ be the true binding threshold, and $E(g)=\inf\sigma(H_g)$. The threshold state is an established result [3, 4, 2]; simplicity, continuity of the normalized bound state up to threshold, the slope on the bound side and the flat infimum on the other side are known, for example from [4, Proposition D.1] in its rescaled convention.

Stillinger [6, (23)–(25)] inferred a tentative fractional branch point near $g=1.1184$ from coefficients of the series at $g=0$. This is not the physical threshold. Estienne, Busuttil, Moini and Drake [1] accurately computed the physical threshold near $g_c=1.09766$, and gave numerical evidence regarding a shape resonance below the corresponding charge. Turbiner and López Vieyra [7, (10), v2] fitted a nonzero $3/2$ term at the physical threshold in an early version. The rewritten v3 no longer contains that fit. Turbiner, López Vieyra and Olivares Pilón [8, (8)–(9), v4] numerically found integer powers at the physical $Z_c$ and assigned a fractional branch to a distinct $Z_B$. Our theorem supplies a rigorous bound-side integer-power expansion and quantitative remainder, confirming the physical-threshold numerical behavior without settling the convergence radius at $g=0$ or any continuation. The closest resolvent estimates are Skibsted–Wang [5, §5.2, Theorem 5.38 and Example 5.41], who prove pole-subtracted weighted Gevrey estimates in the *spectral parameter at fixed Hamiltonian*, including a threshold eigenvalue. Here we follow the eigenvalue of the changing operator $H_g$ as $g$ varies.

**Theorem.**
There exist real $e_j$ and constants $C,c_0,\varepsilon_0>0$ such that, for $0<\varepsilon<\varepsilon_0$ and every integer $n\ge1$ with $n^2\varepsilon\le c_0$,
$$
 |e_j|\le C^{j+1}(j!)^2,\qquad
 \left|E(g_c-\varepsilon)+\tfrac12-\sum_{j=1}^n e_j\varepsilon^j\right|
 \le C^{n+1}(n!)^2\varepsilon^{n+1}.
$$
The bound branch is one-sided $C^\infty$, with endpoint derivatives in $\varepsilon$ equal to $j!e_j$. A choice $n\asymp\varepsilon^{-1/2}$ in the allowed range gives a remainder $O(e^{-c/\sqrt\varepsilon})$ for some $c>0$.


The Gevrey convention is specified by the factorials in the statement: the coefficient growth is $(j!)^2$; endpoint derivatives are bounded with $(j!)^3$. No convergence, divergence, optimal Gevrey order, Borel summability, or all-near-endpoint derivative norm bound is asserted.

## Weighted coercivity at threshold
Write $A=H_{g_c}+1/2$, let $\psi$ be its positive normalized ground state, and let $P=|\psi\rangle\langle\psi|$, $Q=1-P$, $B=A+P$. Set $\rho=(1+|x|^2+|y|^2)^{1/2}$ and denote quadratic forms by $q_A,q_B$. The Coulomb forms have common domain $H^1$ in the symmetric subspace. Outside a sufficiently large ball, use an IMS partition into one-far regions, where $|x|\le d|y|$ or the reverse, and a region where both coordinates are comparable and large. Choose $d>0$ with $g_c/(1+d)>1$. In the first region keep $h(1)+1/2\ge0$ and the outer kinetic energy. The remaining potential is at least $(g_c/(1+d)-1)/|y|$. The symmetric region is identical after interchange; in the comparable region the nuclear terms are small and the positive constant $1/2$ absorbs them. Partition gradients cost $O(\rho^{-2})$. These bounds are uniform for $g$ near $g_c$. They give
$$
\tag{1}
 q_A[u]\ge c\lVert \rho^{-1/2}u\rVert^2-C\lVert \chi u\rVert^2,\qquad
 \langle u,Vu\rangle\le C\big(q_A[u]+\lVert \rho^{-1/2}u\rVert^2\big)
$$
for a compactly supported cutoff $\chi$. For the second bound, $V=O(\rho^{-1})$ in each one-far region; in the comparable region retain the positive repulsion in the form. On the compact region use the infinitesimal Hardy form bound, and bound each localized nonnegative $q_A$ by the total plus the IMS error.

The exterior bound applied to the ground equation gives $\lVert e^{a\sqrt\rho}\psi\rVert_{H^1}<\infty$ for small $a>0$; this is also consistent with the sharper threshold decay in [4]. For the estimate, multiply by an exterior cutoff and a capped weight, absorb the weight-gradient cost $O(a^2/\rho)$ in the exterior lower bound, and reduce the weight slightly to absorb the polynomial factor; the same identity and Hardy bound give the gradient. The estimate is uniform for positive normalized bound states $\psi_\varepsilon$ of $H_{g_c-\varepsilon}$, because their energy is at or below $-1/2$ and the exterior bound persists. Thus they converge with chosen positive sign to $\psi$ in $L^2$ by local compactness and non-spreading.

In fact $q_B[u]\ge c_1\lVert \rho^{-1/2}u\rVert^2$. Otherwise take a sequence with weighted norm one and $q_B\to0$. By (1) a compact part retains nonzero norm. Local $H^1$ boundedness follows by the IMS identity and the local Hardy form bound; extract a nonzero limit $u$ strongly in $L^2_{\rm loc}$ and weakly in $L^2(\rho^{-1}dx\,dy)$. Form Cauchy–Schwarz for $A\ge0$ gives $Au=0$ distributionally. The projector term and the weighted decay of $\psi$ give $\langle \psi,u\rangle=0$. For exterior cutoff $\chi_{\rm ext}$ and large-ball cutoff $\chi_L$, test the equation using the multiplier $\chi_{\rm ext}\chi_L\rho^{1/2}$. The exact localization identity gives
$$
 q_A[\chi_{\rm ext}\chi_L\rho^{1/2}u]
 =\tfrac12\int |\nabla(\chi_{\rm ext}\chi_L\rho^{1/2})|^2 |u|^2
 \le C\lVert \rho^{-1/2}u\rVert^2 ;
$$
the derivative of $\chi_L$ on $\rho\asymp L$ gives the same weight, and the other cutoff is fixed. These compact multiplier identities follow by local form approximation. The exterior coercivity yields an unweighted $L^2$ bound uniformly in $L$. An unweighted cutoff test next gives a global $H^1$ bound by Hardy absorption. Hence $u$ is an actual threshold eigenfunction, contradicting simplicity and orthogonality. This proves the claimed weighted lower bound.

In particular $V\le C B$ in form. On $Q$ this gives $A-\varepsilon V\ge(1-C\varepsilon)A$, so there is at most one eigenvalue below zero. The trial $\psi$ gives an eigenvalue at most $-\varepsilon\langle \psi,V\psi\rangle$; the global form comparisons give a lower bound $-C\varepsilon$. The simple ground is therefore at distance at least $c\varepsilon$ from the rest of the spectrum.

## Reduced inverse with explicit weight loss
For small $a$ put $X_a=\{u:e^{a\sqrt\rho}u\in H^1\}$. We use
$$
\tag{2}
 \lVert B^{-1}f\rVert_{X_{a-\delta}}\le C\delta^{-2}\lVert e^{a\sqrt\rho}f\rVert_2,\qquad
 0<\delta<a\le a_0 .
$$
Here the inverse on this source class is a unique decaying $H^1$ solution. To prove this, start with $u_\tau=(B+\tau)^{-1}f$ and $F=b\min(\sqrt\rho,L)$. Testing against $e^{2F}u_\tau$ gives the weight-gradient cost $Cb^2\lVert \rho^{-1/2}e^F u_\tau\rVert^2$. The rank-one commutation error costs at most $Cb$ times the same squared norm, since
$\lVert \rho^{1/2}(e^{\pm F}-1)\psi\rVert\le Cb$ by the threshold decay, uniformly in $L$, and both projector pairings can be expressed in terms of $e^Fu_\tau$. For $b\le a_0$ small, absorb these errors by weighted coercivity. The resulting weighted norm and the square root of the weighted $q_B$ energy are bounded by $C\lVert \rho^{1/2}e^Ff\rVert_2$. Use $b=a-\delta/2$ to absorb $\rho^{1/2}$ on the source at cost $O(\delta^{-1})$, and pass to weight $a-\delta$ for the output $L^2$ norm at a second cost $O(\delta^{-1})$. The energy bound at the output weight plus Coulomb form equivalence controls the gradient. Pass to the limits in the caps and then in $\tau$ by weak compactness and the equation. Uniqueness follows from $\ker B=0$; testing against $\psi$ shows that $B^{-1}$ preserves $Q$ on these sources. Relative-coordinate Hardy gives $\lVert e^{a\sqrt\rho}Vu\rVert_2\le C\lVert u\rVert_{X_a}$.

## Quasimodes and endpoint derivatives
Put $W=-V$, $u_0=\psi$, and for $j\ge1$ set
$$
 e_j=\langle \psi,Wu_{j-1}\rangle,\qquad
 u_j=B^{-1}\Big(-QWu_{j-1}+\sum_{k=1}^{j-1}e_k u_{j-k}\Big).
$$
Then $u_j\perp\psi$, and $A u_j+W u_{j-1}=\sum_{k=1}^j e_k u_{j-k}$. For a fixed truncation $n$, take weights $a_j=a_0(1-j/(2n))$ for $0\le j\le n$. Formula (2) gives loss $Cn^2$ per recursion step, while $|e_k|$ is bounded by $C\lVert u_{k-1}\rVert_{X_{a_{k-1}}}$. Writing $v_j=\lVert u_j\rVert_{X_{a_j}}$, the majorant is
$$
 v_j\le Cn^2\Big(v_{j-1}+\sum_{k=1}^{j-1}v_{k-1}v_{j-k}\Big).
$$
After division by $(Cn^2)^j$, the sequence is majorized termwise by the nonnegative coefficients of the analytic solution $M(z)=v_0+z(M(z)+M(z)^2)$ near zero (the implicit derivative in $M$ is one at $z=0$). Hence $v_j\le C(C'n^2)^j$. Taking $n=j$ and using $j^j\le e^j j!$ gives the coefficient bound.

Let $U_n(z)=\sum_{j=0}^n z^ju_j$ and $\Lambda_n(z)=\sum_{j=1}^n z^je_j$. The matching equations cancel degrees through $n$ in $(A+zW-\Lambda_n(z))U_n(z)$. In degrees $m\ge n+1$ the product terms have bounds $C(C'n^2)^{m-1}|z|^m$, with at most $n$ terms per coefficient, as $e_k$ carries one fewer weight-loss step. The one remaining term $z^{n+1}Wu_n$ has the same bound. Summing geometrically for $n^2|z|\le c_0$ yields an $L^2$ residual bounded by $C^{n+1}(n!)^2|z|^{n+1}$, with factors polynomial in $n$ absorbed in $C$. Also $U_n$ is uniformly close to $\psi$ if $c_0$ is small. Pairing at real $\varepsilon$ with $\psi_\varepsilon$ proves the stated remainder. Stirling's inequality, or decreasing the constant in $n\asymp\varepsilon^{-1/2}$, gives the optimized remainder.

For one-sided differentiability, center a Riesz contour of radius $c\varepsilon$ around the simple eigenvalue of $A+\varepsilon W$, with $c$ below the gap constant. The self-adjoint spectral calculus bounds its resolvent sandwiched by $(A+\varepsilon W+C)^{1/2}$ by $C'/\varepsilon$ uniformly on the contour. The perturbation $W$ is uniformly form bounded in this norm, so a Neumann series gives the rank-one analytic Riesz projection for $|z-\varepsilon|<c'\varepsilon$, uniformly close in operator norm to its value at $\varepsilon$ after decreasing $c'$. Indeed the resolvent difference is $O(|z-\varepsilon|/\varepsilon^2)$ and the contour length is $O(\varepsilon)$. Projecting the residual onto this eigenline preserves its bound up to a constant; the projection of $U_n$ is bounded below by the real overlap and the projection estimate. For each fixed $n$, the local analytic eigenvalue therefore differs from $\Lambda_n(z)$ by $O_n(\varepsilon^{n+1})$ throughout that disk. Cauchy's inequalities give derivative errors $O_{n,k}(\varepsilon^{n+1-k})$. This proves smoothness to the endpoint with the claimed derivatives, without taking any complex disk through the threshold itself.

## References
1.  C. S. Estienne, M. Busuttil, A. Moini and G. W. F. Drake, Critical nuclear charge for two-electron atoms, Phys. Rev. Lett. **112** (2014), 173001. [Article](https://doi.org/10.1103/PhysRevLett.112.173001); [erratum](https://doi.org/10.1103/PhysRevLett.113.039902).
2.  D. K. Gridnev, Bound states at threshold resulting from Coulomb repulsion, [arXiv:1112.1234](https://arxiv.org/abs/1112.1234).
3.  M. Hoffmann-Ostenhof, T. Hoffmann-Ostenhof and B. Simon, A multiparticle Coulomb system with bound state at threshold, J. Phys. A **16** (1983), 1125–1131.
4.  D. Hundertmark, M. Jex and M. Lange, Quantum systems at the brink: helium-type systems, Arch. Ration. Mech. Anal. (2026). [DOI](https://doi.org/10.1007/s00205-026-02167-7).
5.  E. Skibsted and Xue Ping Wang, *Spectral analysis of \(\mathrm{N*\)-body Schrödinger operators at two-cluster thresholds}, [arXiv:2304.11904v1](https://arxiv.org/abs/2304.11904v1), Chapter 5.
6.  F. H. Stillinger, Ground-state energy of two-electron atoms, J. Chem. Phys. **45** (1966), 3623–3631. [Author copy](https://fhstillinger.github.io/FrankStillingerWebsite/fhspapers/fhspaper30.pdf).
7.  A. V. Turbiner and J. C. López Vieyra, On $1/Z$ expansion, critical charge for two-electron system and Reinhardt conjecture, [arXiv:1405.5256v2](https://arxiv.org/abs/1405.5256v2); see the rewritten [v3](https://arxiv.org/abs/1405.5256v3).
8.  A. V. Turbiner, J. C. López Vieyra and H. Olivares Pilón, Three-body quantum Coulomb problem: analytic continuation, Mod. Phys. Lett. A **31** (2016), 1650156. [arXiv:1506.07403v4](https://arxiv.org/abs/1506.07403v4).
