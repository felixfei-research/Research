# The Axilrod–Teller–Muto law for separated hydrogen atoms uniformly in their number

Felix Dongting Fei · December 17, 2026

## Abstract

For clamped unit nuclei with minimum separation \(R\), we subtract the exact isolated hydrogen-pair energy from the neutral Born--Oppenheimer energy of the full array. The leading residual is the signed Axilrod--Teller--Muto triangle term. Its error is \(o(R^{-3}\sum_{i<j}|y_i-y_j|^{-6})\), uniformly over all finite atom counts and configurations, including arrays with arbitrarily different local spacings. The same law holds in each allowed total-spin sector. The upper bound uses a linked expansion of a local unitary trial, and the lower bound keeps the normal dipole term while controlling charge defects by the positive electrostatic energy.




## Statement and notation

In atomic units let \(y_1,\dots,y_N\in\mathbb R^3\) be \(N\ge2\) unit point nuclei, \(r_{ij}=|y_i-y_j|\), \(R=\min_{i<j}r_{ij}\), and \(W=\sum_{i<j}r_{ij}^{-6}\). The energy \(E_N\) is the infimum of the full spin-\(1/2\) fermionic Coulomb Hamiltonian of \(N\) electrons, with kinetic energy \(-\Delta/2\) and nuclear repulsion included. Put \(E_{\mathrm H}=-1/2\), and let \(\varepsilon_2(r)=E_{\mathrm{H}_2,\mathrm{singlet}}(r)-2E_{\mathrm H}\) be the exact isolated singlet increment. Write \(h=-\Delta/2-|x|^{-1}\), \(g=\pi^{-1/2}e^{-|x|}\), and
\[
T_{ij}=-\left.\nabla^2|x|^{-1}\right|_{x=y_i-y_j},\qquad
\alpha(iu)=2\langle x_1g,(h+1/2)[(h+1/2)^2+u^2]^{-1}x_1g\rangle .
\]
The polarizability is independent of the choice of Cartesian coordinate.

**Theorem.**

Uniformly over all finite \(N\) and configurations,
\[
\begin{gathered}
E_N-NE_{\mathrm H}-\sum_{i<j}\varepsilon_2(r_{ij})\\
=\frac1\pi\int_0^\infty\alpha(iu)^3\,du
  \sum_{i<j<k}\operatorname{Tr}(T_{ij}T_{jk}T_{ki})
+o(R^{-3}W)\qquad (R\to\infty).
\end{gathered}
\]
This holds in each allowed total-spin sector. The signed triangle sum can vanish; the error is not divided by it. For triangle angles \(A,B,C\) the trace is
\[
 \frac{3(1+3\cos A\cos B\cos C)}{(r_{ij}r_{jk}r_{ki})^3},
\]
with the same formula in the collinear limit.

No force derivative or thermodynamic phase conclusion is intended.

Barbaroux, Hartig, Hundertmark and Vugalter [1, Theorem 1.4, (1.39), §5] already derive the fixed-count correction, including the inverse-eighth pair term and inverse-tenth remainder under their assumptions; the kinetic convention after their (1.2) includes ordinary \(-\Delta/2\). Here the pair increments are exact and the remainder is uniform without any count, shape or comparability restriction. We use the uniform London charge-sector localization and dipole form estimates of [2].


## Upper bound
Set \(s_i=\min_{j\ne i}r_{ij}\) and \(\ell_i=A\log s_i\), with \(A\) fixed and large. Call an edge short if \(r_{ij}\le\min(s_i,s_j)^3\). Let \(M_s,M_f\) have entries \(r_{ij}^{-3}\) on short and omitted edges, respectively, and zero elsewhere. Write \(W_f=\tfrac12\|M_f\|_{\mathrm{HS}}^2\). Anchor each omitted edge at the endpoint with smaller \(s_i\). The other endpoints at a given anchor are mutually \(s_i\)-separated, and lie outside radius \(s_i^3\). Shell packing gives \(\sum_{j}r_{ij}^{-6}\le C s_i^{-12}\) for these endpoints. Since \(\sum_i s_i^{-6}\le2W\), this proves \(W_f\le CR^{-6}W\). The short absolute row sum is
\[
 J=\sup_i\sum_j M_s(i,j)\le C R^{-3}\log R .
\]
For radii \(r\le R^3\) each dyadic shell costs \(CR^{-3}\) by global packing. For \(r>R^3\) its retained endpoints are mutually \(r^{1/3}\)-separated and the shell costs \(Cr^{-1}\). The absolute far row sum at power four is \(O(R^{-4})\), with squared Hilbert--Schmidt norm at most \(2R^{-2}W_f\). The signed dipole matrix satisfies \(\|T\|\le CR^{-3}\) by the radial smearing form of [2]; the norm of its omitted part is \(O(R^{-3}+J)\). Finally, the sum of absolute triangle weights \((r_{ij}r_{jk}r_{ki})^{-3}\) is \(O(R^{-3}W)\). For a shortest edge of length \(a\), the other edges are comparable and no shorter than \(a\). Sum their inverse-sixth powers about an endpoint, outside radius \(a\), to obtain \(CR^{-3}a^{-3}\); the shortest edge brings another \(a^{-3}\).

### Trial and pair operators
Put one labelled electron in each disjoint ball of radius \(\ell_i\). Let \(g_i,e_i\) be its radial Dirichlet hydrogen ground state and energy, and put
\[
 \Omega=\bigotimes_i g_i,\qquad
 a_i=h_{\ell_i}-e_i,\qquad H_0=\sum_i a_i .
\]
There is a uniform atomic gap, and \(e_i=-1/2+O(e^{-c\ell_i})\). For a pair \(e=\{i,j\}\), write \(V_e\) for the exact interaction of its two proton--electron units. Its average in either angular variable on every sphere is zero by Newton's theorem. Thus \(V_e g_i g_j\) lies in nonzero angular momentum sectors at both sites. Define
\[
 \psi_e=(a_i+a_j)^{-1}V_e g_i g_j,\qquad
 S_e=-|\psi_e\rangle\langle g_i g_j|
       +|g_i g_j\rangle\langle\psi_e|,\qquad
 S=\sum_{e\ {\rm short}}S_e .
\]
The test state is \(e^S\Omega\). The mixed derivative estimate on the two boxes gives
\[
 |V_e(x,y)|\le C r_e^{-3}|x|\,|y|,\qquad
 |V_e(x,y)-x\cdot T_{ij}y|
 \le C r_e^{-4}|x|\,|y|(|x|+|y|).
\]
The operators \(S_e\) and \([H_0,S_e]\) have norm \(O(r_e^{-3})\), also after multiplying on either side by any fixed polynomial weight in either coordinate. Indeed their rank-two vectors are \(g_i g_j,\psi_e\) and \(V_e g_i g_j\). Test the inhomogeneous resolvent equation by a truncated radial exponential weight; the uniform gap in the nonzero angular sectors absorbs the squared weight gradient for small exponent. The fixed hydrogen ground vectors have uniform exponential moments by the same weighted identity or direct atomic comparison. For one multiplicative pair insertion, its endpoint weights commute past operators not involving that endpoint, until the first touching operator or the product ground vector. If the two weights reach the same operator, use its two-coordinate estimate. These bounds give \(r_e^{-3}\) for each dipole-weighted edge, and \(r_e^{-4}\) for one multipole root, without growing powers of \(\ell_i\).

### Linked counting and tails
For symmetric nonnegative edge weights \(M\) with zero diagonal and row sum at most \(J_0\), the connected multigraphs of \(k\) edges and no degree-one vertices have total weight, with multiplicity factorials in the denominator, at most
\[
 C^k J_0^{k-2}\|M\|_{\mathrm{HS}}^2 .
\]
To prove this, mark a simple cycle of length \(l\) (allow a doubled edge), then attach a rooted plane spanning forest to it. The cycle is bounded by \(\operatorname{Tr}(M^l)\le J_0^{l-2}\|M\|_{\mathrm{HS}}^2\); a forest of \(f\) edges costs \(J_0^f\) by successive vertex sums, with at most exponentially many shapes. On the chosen vertices the leftover \(t\) edges cost at most \((kJ_0)^t/t!\le e^kJ_0^t\). Discarding the multiplicity factorials attached to distinguished edges only enlarges the estimate. The same proof with a marked far edge on the cycle uses \(\|M_f\|_{\mathrm{HS}}\|M_s\|_{\mathrm{HS}}\) instead of the squared norm, by trace Cauchy--Schwarz; the other cycle edges are short.

For each finite system expand the conjugations of \(H_0\) and \(V\) by \(S\) using norm-convergent iterated commutators (start the \(H_0\) series with its bounded commutator). A nonzero nested term is connected, because each added pair must meet the accumulated support. Each expected monomial vanishes if a vertex is touched once: \(S_e,[H_0,S_e]\) and \(V_e\) all have zero partial ground compression. The factorial denominators, after collecting orderings, leave the multiplicity factorials up to a factor polynomial in \(k\); the two choices in each commutator cost at most \(2^k\). The short-root remainder of degree at least four is therefore \(O(J^2W)\). A far multipole root is bounded with the same argument using the power-four far matrix. In degrees one and two it vanishes; degree three is a triangle, bounded by \(O(JR^{-1}\sqrt{W_fW})\). Its higher degrees are \(O((J+CR^{-4})^2W)\).

For the omitted dipole terms set \(m_i=\langle e^S\Omega,x_i e^S\Omega\rangle\). Each mean starts at order two; glue two rooted expansions at \(i\) to bound \(\sum_i|m_i|^2\le C J^2W\) by the graph estimate (the glued root has degree at least two). Thus the mean products are bounded using the signed omitted tensor norm, at cost \(O((R^{-3}+J)J^2W)\). In the covariance the terms with disjoint rooted supports cancel by product factorization. Overlap supplies a short path from \(i\) to \(j\), so the marked far edge lies on a cycle. All degree-one vertices still vanish; a zero-degree short root would belong to the canceled disjoint terms. The shortest marked cycle has length at least three. The same factorial count (now with a binomial choice between the two roots) bounds the covariance by \(O(J\sqrt{W_fW})\). Every displayed remainder is \(o(R^{-3}W)\).

### Quadratic and cubic terms
Let \(V_s\) be the short pair interaction, \(B_s\) its pair creation plus adjoint from ground--ground to excited--excited, and \(V_{\rm r}=V_s-B_s\). Then \([H_0,S]=-B_s\) and \(V_{\rm r}\Omega=0\). The quadratic expectation is \(-\sum_{e\ {\rm short}} q_e\), where
\[
 q_{ij}=\langle V_{ij}g_i g_j,(a_i+a_j)^{-1}V_{ij}g_i g_j\rangle .
\]
This follows from the factor \(1/2\) on \([B_s,S]\) and orthogonality of distinct excited pairs. At cubic order the term \(\tfrac13[[B_s,S],S]\) has zero expectation: three pair toggles cannot return to the vacuum (an overlapping distinct pair cannot toggle when only one of its sites is excited). The remaining term is \(\langle\sum_e\psi_e,V_{\rm r}\sum_e\psi_e\rangle\). Equal bra and ket pairs give zero for three pure dipoles by parity, and higher multipoles contribute \(O(\sum r_e^{-10})\). Distinct pairs need a shared site; the interaction joins the remaining two, producing precisely triangles. Replacing one of the three factors by a multipole costs \(O(R^{-4}W)\) by the weighted bounds and the absolute triangle estimate. The atomic cutoff coefficients converge uniformly as \(\min_i\ell_i\to\infty\). For three atomic excitation energies \(a,b,c>0\), the six orderings sum to
\[
\begin{gathered}
 2\left(\frac1{(a+b)(a+c)}+\frac1{(a+b)(b+c)}
               +\frac1{(a+c)(b+c)}\right)\\
 =\frac1\pi\int_0^\infty
       \frac{8abc\,du}{(u^2+a^2)(u^2+b^2)(u^2+c^2)}.
\end{gathered}
\]
The spectral theorem and radial symmetry give the stated \(\alpha^3\) trace. Restoring deleted edges costs at most \(C(R^{-3}+J)\sqrt{W_fW}\) by the tensor trace and Hilbert--Schmidt estimates.

### Exact pair subtraction
The appendix localizes the actual isolated singlet pair in neutral Dirichlet balls of radius \(L=A'\log r\) with error \(O(e^{-cL})\). For this two-site operator the atomic gap is uniform, with \(\|V\|=O(L^2r^{-3})\). Scalar Feshbach expansion through cubic order equals the sum of atomic energies minus \(q_{ij}\) in those balls, with error \(O(r^{-10}+L^8r^{-12})\): the first expectation vanishes by Newton, the pure dipole cubic vanishes by parity, and a cubic multipole gains a factor \(r^{-1}\) using the polynomial moment estimates above.

In the quadratic term expand \(V\) through \(r^{-6}\), with weighted source remainder \(O(r^{-7})\). Simultaneous inversion removes the \(r^{-7}\) and \(r^{-9}\) cross terms; only the \(r^{-6}\) and \(r^{-8}\) coefficients remain through order nine. These coefficients differ from their uncut atomic values by \(O(e^{-c\ell_i}+e^{-c\ell_j})\), both for Dirichlet orbitals and for the IMS shell-perturbed orbitals used below. Indeed the polynomial sources have nonzero angular rank in each variable, and the full-space resolvent solution has exponential moments there by the uniform-gap weighted energy estimate. Cut this solution at fixed fractions of the atomic radii. The cutoff residual is exponentially small in the dual of the atomic form norm; the IMS perturbation is bounded and lies entirely in that tail. Resolving the residual using the same gap and using the exponentially convergent radial orbitals proves the claimed coefficient estimate. Thus
\[
 |q_{ij}+\varepsilon_2(r_{ij})|
 \le C\bigl[(e^{-c\ell_i}+e^{-c\ell_j})r_{ij}^{-6}
                  +r_{ij}^{-10}+(\log r_{ij})^8r_{ij}^{-12}\bigr].
\]
Choose \(A,A'\) large before \(R\), so summing gives \(o(R^{-3}W)\). The omitted exact pair increments cost \(O(W_f)\). The atomic shifts cost \(o(R^{-3}W)\) by \(\sum_i s_i^{-6}\le2W\). Finally antisymmetrize the labelled trial augmented by an arbitrary site-spin vector. The nontrivial assignments have disjoint supports and give no cross terms in the local quadratic form. Since the resulting isometry intertwines global spin, the upper bound holds in every allowed spin sector.

## Lower bound
### Adaptive charge localization
Use the squared radial IMS partition of [2] at radii \(\ell_i=A\log s_i\). Let \(n_i\) count the electrons assigned to site \(i\), and \(n_F\) those outside all half-radii. The neutral sites have \(n_i=1\) and carry Dirichlet operators \(h_i=-\Delta/2-|x|^{-1}-w_i\), where the nonnegative radial IMS cost \(w_i\) is supported outside the half-radius and is \(O(\ell_i^{-2})\). Their normalized radial ground states, energies and excited operators are \(g_i,e_i,a_i\); the gap is at least a fixed \(g_*>0\). Local antisymmetry within each assigned cell preserves the Pauli bound. With half of the onsite repulsion retained, the two-electron atomic energy is \(>-1\) by the one-hydrogen gap and positive truncated repulsion; for \(n_i\ge3\) it is at least \(-1-(n_i-2)/8\). Together with the empty and one-particle energies this gives a fixed penalty for \(|n_i-1|\) at a chemical potential \(\mu\in(-1/2,0)\). Its chemical term sums to \(-\mu n_F\). The shell IMS costs and exponentially small neutral baselines are absorbed in the ionic penalty.

For a fixed defect configuration smear ionic point charges radially at \(S_i=M\ell_i\), and exterior electrons at \(S_*=M\min_i\ell_i\), for large fixed \(M\). Use \(D=\frac12\langle\rho_D,|\cdot|^{-1}*\rho_D\rangle\ge0\) for their retained electrostatic form. Only interactions between defects are smeared in this comparison. The artificial onsite self-cost \(C(n_i+1)^2/(M\ell_i)\) is paid by at most half the actual same-site repulsion for \(n_i\ge2\), and by the empty-site penalty for \(n_i=0\). All inflated localized balls are disjoint since each radius is \(o(s_i)\) uniformly. Like-charge terms decrease under smearing; only a far electron near a smeared positive nucleus can lose attraction. Each far electron sees at most one ball in each inflated family, and its original attraction there is at most \(2/\ell_i\). These losses and exterior self-cost fit into \(O(n_F/\min_i\ell_i)\), paid by the exterior penalty. This leaves fixed surplus defect penalties and the same nonnegative \(D\) for the neutral comparison.

For neutral \(i\) smear both charges additionally at \(M\ell_i\), with resulting external potential \(\Phi_i\), field term \(W_i(x)=\Phi_i(y_i)-\Phi_i(y_i+x)\) and \(t_i=\sup_{|x|\le\ell_i}|\nabla\Phi_i(y_i+x)|\). The only possible loss from softening attraction again costs \(O(n_F/\min_i\ell_i)\). Let \(v_i=\ell_i t_i\). Disjoint enlarged balls and convolution Cauchy--Schwarz give
\[
  \sum_i v_i^2\le C D/\min_i\ell_i,\qquad
  \sum_i t_i^2\le C D/(\min_i\ell_i)^3 .
\]
Local ground compressions sum in absolute value to \(O(n_F/\min_i\ell_i)\): Newton kills every remote source, and each far source may enter only one inflated ball, where its smeared potential is \(O(S_*^{-1})\). The excited diagonal satisfies
\[
 Q_iW_iQ_i\ge-u_iQ_i-C_{g_*}v_i^2 I,\qquad
 u_i=\min(v_i,g_*/8).
\]
The scalar error spends \(o(1)D\). Retain the exact linear source \(f_i=Q_iW_i g_i\); uniform ground moments give \(\sum_i\|f_i\|^2\le C D/(\min_i\ell_i)^3\).

### Parity and the neutral many-body operator
On the neutral subset \(I\), write \(H_0=\sum_i a_i\) and \(V_{ij}=x_i\cdot T_{ij}x_j+Z_{ij}\). The remainder operator row sums obey \(C(\log R)^3R^{-4}\) since \(\|Z_{ij}\|_\infty\le C(\log r_{ij})^3r_{ij}^{-4}\). The noncreation part costs at most this row sum times \(\sum_i Q_i\), by Newton and the compression onto the complement of \(P_iP_j\). Retain the full pair-source matrix \(K_{ij}=Q_iQ_j V_{ij}g_i g_j\) in real bases, and retain the normal dipole term with matrix \(K_D\), obtained by replacing \(V_{ij}\) in this expression by the dipole. This matrix acts on odd modes only, and
\[
 \|K\|+\|K_D\|\le CR^{-3},\quad
 \|K\|_{\rm HS}^2\le CW,\quad
 \|K-K_D\|_{\rm HS}^2\le CR^{-2}W .
\]
The operator norm uses the weighted signed dipole form of [2] and the absolute remainder row sum; the Hilbert--Schmidt inequalities use the moments of \(g_i\) and the mixed derivative bounds, not \(\ell_i\)-bounded moments of excited states.

Write \(Q_i^\pm\) for the excited even and odd projections, \(b_i=P_i x_iQ_i^-\), \(U_i=Q_i^+x_iQ_i^-\), so \(x_i=b_i+b_i^\dagger+U_i+U_i^\dagger\). Set \(q_\pm=\sum_i\langle Q_i^\pm\rangle\). Commuting different sites and applying the signed dipole bilinear form bounds all terms involving \(U_i\) by
\(C(\log R)^2R^{-3}(q_++\sqrt{q_+q_-})\), except initially the terms \(b_i^\dagger U_j\) and their adjoints/relabelings. An \(U_i^\dagger\) vector requires an even input and has norm bounded by \(\ell_i\) times that input norm. For the exceptional terms let \(B_j=\sum_{i\ne j}T_{ij}b_i\), componentwise. Their expectation pairs \(U_j^\dagger\psi\) with \(B_j^\dagger Q_j^-\psi\). The site commutator gives
\[
 \|B_j^\dagger Q_j^-\psi\|^2
 \le\|B_jQ_j^-\psi\|^2
   +C\Bigl(\sum_{i\ne j}r_{ij}^{-6}\Bigr)\|Q_j^-\psi\|^2 ,
\]
because \([b_i(d),b_i(d)^\dagger]\le\|d\|^2 I\) and \(\|d\|\le Cr_{ij}^{-3}\). For the first term sum with weights \(\ell_j^2\), drop the commuting \(Q_j^-\), and use the weighted dipole form in both indices. The bound is \(C(\log R)^2R^{-6}q_-\). The second sum has the same bound by \(\sum_i r_{ij}^{-6}\le CR^{-3}s_j^{-3}\). Young's inequality therefore spends an even excitation fraction \(O(R^{-2})\) and a common fraction \(O((\log R)^4R^{-4})\). It is important that the larger loss is even-only.

### A positive square and the third-order coefficient
Embed the site excitation space in bosonic Fock space by retaining vacuum or one excitation at each site. The neutral operator is the compression of the free term, \(d\Gamma(K_D)\), one-half of the anomalous \(K\) term, and the linear source. Put \(\mathcal A=A_{\rm loc}+K_D\) for the normal operator including the local cap and parity losses, with \(\mathcal A\ge g_*/2\) and comparable in form to the free \(A_{\rm free}\). On the *full* auxiliary space a real Weyl shift by \(-(\mathcal A+K)^{-1}f\) cancels the linear term at cost at most \(C\|f\|^2=o(1)D\). Next sacrifice \(\delta A_{\rm free}\), with \(\delta=C\|K\|^2\), and put \(A'=\mathcal A-\delta A_{\rm free}\). Solve \(A'X+XA'=K\) by the gapped semigroup integral. Since \(\|(A')^{1/2}X(A')^{-1/2}\|\le C\|K\|\), the extra \(d\Gamma(XA'X)\) in the positive square \((b+Xb^\dagger)^\dagger A'(b+Xb^\dagger)\) is paid by \(\delta\,d\Gamma(A_{\rm free})\). The lower constant is
\[
 -\operatorname{Tr}(XA'X)
 =-\tfrac12\langle K,(A'\otimes1+1\otimes A')^{-1}K\rangle_{\rm HS}.
\]
Finite excitation truncation justifies the Weyl and square calculation, followed by form and Hilbert--Schmidt limits. No canonical boson identities are used on the constrained space itself.

Absorb the final fraction into \(A_{\rm loc}\) for notation. Let \(R_{\rm loc}=(A_{\rm loc}\otimes1+1\otimes A_{\rm loc})^{-1}\), and \(R_0\) the unmodified atomic version. Expanding to first order in the normal \(K_D\), the lower constant is
\[
\begin{gathered}
 -\tfrac12\langle K,R_{\rm loc}K\rangle+
 \tfrac12\langle K,R_{\rm loc}(K_D\otimes1+1\otimes K_D)
                      R_{\rm loc}K\rangle\\
 +O(R^{-6}W).
\end{gathered}
\]
In the first term the common loss is \(o(R^{-3}W)\); the even loss acts only on \(K-K_D\), whose squared norm is \(O(R^{-2}W)\). Let \(w_i^{(6)}=\sum_{j\ne i}r_{ij}^{-6}\). The remaining local cap costs at most
\[
 C\sum_i u_iw_i^{(6)}
 \le CR^{-3}\sqrt{DW/\min_i\ell_i},
\]
since \(\sup_i w_i^{(6)}\le CR^{-6}\) and \(\sum_i w_i^{(6)}=2W\). A fixed small fraction of \(D\) absorbs it with error \(O(R^{-6}W)\). In the normal term replace \(K\) by \(K_D\) at cost \(O(R^{-4}W)\). Replacing \(R_{\rm loc}\) by \(R_0\) costs \(o(R^{-3}W)\) plus the product of \(CR^{-3}\sqrt W\) and
\(C(\sum_i u_i^2w_i^{(6)})^{1/2}\le CR^{-3}\sqrt{D/\min_i\ell_i}\).
Another fixed small fraction of \(D\) absorbs this with error \(O(R^{-12}W)\). All uses together spend less than \(D\).

The first unshifted term is \(-\sum_{i<j\in I}q_{ij}\), so apply §2.4. In the second term the two tensor insertions cancel the factor \(1/2\). Three distinct sites contribute with denominators \((a_\alpha+a_\beta)(a_\gamma+a_\beta)\) in the ordered sum. Summing the six orders and using radial symmetry gives exactly the same \(\alpha^3\) term as in §2, up to \(o(R^{-3}W)\) from uniform atomic convergence and the absolute triangle bound.

### From neutral sites to the full array
Restoring every omitted pair lowers the lower bound, because the exact pair increments are negative at large separation. Each omitted triangle has an ionic site and costs \(O(R^{-9})\) upon summing triangles rooted at that site. Indeed, if its distances from the root are \(a\le b\) and the opposite edge is at least \(a/2\), that edge is also at least \(b/4\); sum \(b^{-6}\) for \(b\ge a\) then \(a^{-6}\) over anchors. If the opposite edge is smaller than \(a/2\), the two root distances are comparable. Sum inverse cubes of the opposite edge in dyadic shells to obtain \(CR^{-3}(1+\log(a/R))\), and then sum this times \(a^{-6}\) by packing. The unspent fixed ionic penalty absorbs the resulting \(CR^{-9}\) per ionic site. The sum of exponential atomic errors is \(o(R^{-3}W)\) by the nearest-edge bound. These estimates hold in every IMS assignment with uniform constants, and summing its squared norms gives the physical lower bound. Together with §2 this proves the theorem.


## Appendix. Localization of the exact singlet dimer
Let the nuclei be \(a,b\), separated by \(r\), and let \(u_r\) be the normalized positive spatial ground state, of energy \(E_r\), of the scalar two-electron Hamiltonian. Its simplicity and permutation symmetry identify this energy with the physical singlet. The already established leading London estimate [2] at \(N=2\) gives \(E_r\to-1\); it supplies no higher-order term here.

Fix a large radius \(R_0\), independent of \(r\), and choose a squared single-electron IMS partition into balls of radius \(2R_0\) about \(a,b\) and an exterior at distance at least \(R_0\) from both. Its error is \(O(R_0^{-2})\). For a fixed \(\eta\in(0,1)\), collapse the two closed \(2R_0\)-balls in the one-electron length metric, and denote distances to the resulting centers by \(d_a,d_b\). Both functions are 1-Lipschitz, constant throughout either ball, and satisfy \(0\le |x-a|-d_a(x)\le 8R_0\), and likewise for \(b\): erase repeated visits to each ball and replace each collapsed transit by a chord of length at most \(4R_0\). Define
\[
 F=\min\{d_a(x_1)+d_b(x_2),d_b(x_1)+d_a(x_2)\},
 \qquad f_M=(1-\eta)\min(F,M).
\]
In a product channel with \(k\) exterior electrons, \(|\nabla f_M|^2\le (1-\eta)^2 k\). Partial derivatives in any near coordinate vanish, regardless of which assignment attains the minimum.

For \(k\ge1\), bound the localized form below by \(-(2-k)/2-O(R_0^{-1})\) by keeping the near hydrogen operators and free exterior kinetic terms, dropping repulsions, and bounding exterior attractions and attractions from the other nucleus on each near site. For two electrons near the same nucleus the isolated two-electron infimum is \(-1+\delta\), \(\delta>0\): the hydrogen excitation gap forces any sequence approaching \(-1\) to converge in norm to the product ground orbital, which has strictly positive expectation for truncated repulsion. The remote proton attracts by at most \(O((r-2R_0)^{-1})\). Thus on all nonneutral channels the localized form of \(H_r-E_r-\tfrac12|\nabla f_M|^2\), including the IMS loss, is bounded below by a common positive constant after choosing \(R_0\) large and \(r\) still larger. On neutral channels it is bounded below by a fixed negative constant, and \(F=0\) on the support there. The ground-state identity for bounded Lipschitz weights gives
\[
 \langle e^{f_M}u_r,(H_r-E_r)e^{f_M}u_r\rangle
 =\tfrac12\int |\nabla f_M|^2 e^{2f_M}|u_r|^2.
\]
Summing the channel bounds and letting \(M\to\infty\) proves \(\|e^{(1-\eta)F}u_r\|_2\le C_\eta\), uniformly in sufficiently large \(r\).

Let \(L=A'\log r\) and use a product of radial cutoffs supported in the two \(L\)-balls on one choice of assignment, equal to one on the \(L/2\)-balls. The mass in the union of the two \(L/2\) assignment boxes tends to one by the exponential estimate; exchange symmetry of \(u_r\) then gives mass tending to \(1/2\) in the chosen box. On the cutoff's gradient support, the direct assignment length is at least \(L/2-8R_0\), and the reverse assignment length is at least \(2(r-L-8R_0)\). The unweighted ground-state transform applied to this cutoff therefore gives a neutral-box Dirichlet trial energy at most \(E_r+Ce^{-cL}\). Conversely the scalar whole-space infimum bounds that box infimum below (extend by zero). This proves the exponential localization comparison used in both bounds without assuming an asymptotic expansion for \(E_r\). The subsequent local resolvent comparison retains the actual inverse-sixth and inverse-eighth pair terms before exact pair subtraction.

## References

1. J.-M. Barbaroux, M. Hartig, D. Hundertmark and S. Vugalter. [Van der Waals--London interaction of atoms with pseudo-relativistic kinetic energy](https://arxiv.org/abs/1902.09222v2). Analysis & PDE 15 (2022), 1375--1428.
2. F. D. Fei. [The London law for separated hydrogen atoms, uniformly in the number of atoms](https://github.com/felixfei-research/Research/tree/7e929b85ebfaf8e31caf36c6d39c8866b899e2cb/physics/mathematical-physics/uniform-exact-london-law/), 2026.
