See the [revised paper](proof.pdf) for the current proof.

# The London law for separated hydrogen atoms, uniformly in the number of atoms

**Felix Dongting Fei**  
December 17, 2026

**Abstract.** For clamped unit point nuclei with minimum separation \(R\), the exact Born–Oppenheimer ground-energy shift of neutral hydrogen is asymptotic to \(-C_6\sum_{i<j}|y_i-y_j|^{-6}\), with the usual hydrogen London coefficient. The relative error tends to zero uniformly over every finite atom count and separated configuration, in each allowed total-spin sector. The upper estimate uses bounded groups that retain almost all the pair weight; the lower estimate combines variable-radius electrostatic control of charge defects with a positive quadratic form for the neutral excitations.

## Statement and coefficient

Work in atomic units with electron kinetic energy \(-\Delta/2\). Let \(y_1,\ldots,y_N\in\mathbb R^3\), \(N\ge2\), be unit nuclei and write \(r_{ij}=|y_i-y_j|\), \(R=\min_{i\ne j}r_{ij}\). Let \(E_N(y)\) denote the infimum of the exact nonrelativistic Coulomb Hamiltonian with these fixed nuclei, \(N\) fermionic spin-\(1/2\) electrons, and the nuclear repulsion included. Define \(W_6(y)=\sum_{i<j}r_{ij}^{-6}\). With \(h=-\Delta/2-|x|^{-1}\), ground state \(g=\pi^{-1/2}e^{-|x|}\), and \(D_e(x,z)=x\cdot z-3(e\cdot x)(e\cdot z)\) for any unit vector \(e\), set
\[
 C_6=\langle D_e(g\otimes g),(h\otimes 1+1\otimes h+1)^{-1}D_e(g\otimes g)\rangle .
\]
The inverse is taken on the odd-in-each-variable subspace, where the shifted sum has a positive gap. The coefficient is positive, finite and independent of \(e\) by rotation.

**Theorem.** There is a deterministic \(\omega(R)\to0\) independent of \(N\) and \(y\), such that
\[
 \left|E_N(y)+\frac N2+C_6 W_6(y)\right|\le\omega(R) W_6(y)
\]
for all sufficiently large minimum separations \(R\). The same estimate holds for the infimum in each allowed total-spin sector. No density, diameter, or comparable-spacing hypothesis is imposed. This concerns clamped hydrogen and does not assert a force estimate or a thermodynamic phase.

The fixed-count London coefficient and rigorous asymptotics are prior; see Anapolitanos and Sigal [4] and Anapolitanos [1, Theorems 1.4–1.5 and Remarks 3–4]. The joint count–separation problem is discussed by Anapolitanos and Hofacker [2, pp. 2–3]. Here the error is relative to the actual pair weight, even in highly nonuniform configurations.

## A bounded grouping of the nuclei

Put \(s_i=\min_{j\ne i}r_{ij}\). Associate each pair with its endpoint having smaller \(s_i\), breaking ties in a fixed manner. For a fixed endpoint \(i\), its associated other endpoints are mutually \(s_i\)-separated. Packing in dyadic shells gives
\[
 \sum_{\substack{j:s_j\ge s_i\\r_{ij}>Qs_i}}r_{ij}^{-6}\le C Q^{-3}s_i^{-6},
 \qquad \sum_i s_i^{-6}\le 2W_6.
\]
The second inequality counts the nearest pair of every site at most twice. Dropping pairs farther than \(Q\min(s_i,s_j)\) therefore loses at most \(C Q^{-3}W_6\). Among the retained pairs, \(|\log s_i-\log s_j|\le\log Q\). Divide the logarithmic scales into bins of width \(B\) with uniform common offset; each such pair is split with probability at most \(\log Q/B\). Within a bin whose lower spacing is \(s\), divide the positions by a translated cubical grid of side \(KQe^B s\). Points in the bin are \(s\)-separated and each cube-bin group has size at most \(C(1+KQe^B)^3\). The length of a retained same-bin edge is at most \(Qe^B s\), so uniform translation and a coordinate union bound give split probability at most \(\sqrt3/K\). Choosing \(Q,B,K\) successively proves that for each \(\varepsilon>0\) there is a bounded-size partition with internal pair weight at least \((1-\varepsilon)W_6\), independent of the atom count and minimum separation. We may use all internal pairs, not only those in the intermediate selection. Ordinary packing also gives \(\sum_{j\ne i}r_{ij}^{-k}\le C_kR^{-k}\) for \(k>3\).

## A correlated trial giving the uniform upper bound

Let \(\varphi_i(x)=c_i g(x)\chi(x/s_i)\) be normalized and radial in atom coordinates, with a smooth radial cutoff \(\chi=1\) for \(|x|\le1/20\) and \(\chi=0\) for \(|x|\ge1/10\). Then \(c_i=1+O(e^{-cs_i})\), the one-atom energy is \(-1/2+O(e^{-cs_i})\), and physical supports are disjoint. With an oriented separation vector \(r_{ij}e\), the exact interaction of two neutral units is
\[
 V_{ij}(x,z)=r_{ij}^{-1}+|r_{ij}e+z-x|^{-1}
    -|r_{ij}e+z|^{-1}-|r_{ij}e-x|^{-1}.
\]
Its mean in \(\varphi_i^2\otimes\varphi_j^2\) is exactly zero by Newton's theorem, twice. The mixed second-order Taylor term is \(r_{ij}^{-3}D_e(x,z)\). On the odd-in-each-coordinate subspace, the quadratic form \(h_1+h_2+1\) has a gap at least \(3/4\). Take a real, smooth, compactly supported odd-odd function \(\psi_e\) approximating its inverse applied to \(D_e(g\otimes g)\) in form norm, using smooth approximation and odd parity projection. Rotate one representative so that the support and norms are uniform in \(e\). By the positive quadratic form identity we may ensure
\[
 2\langle D_e(g\otimes g),\psi_e\rangle-
 \langle\psi_e,(h_1+h_2+1)\psi_e\rangle\ge C_6-\varepsilon .
\]
Fix the accuracy \(\varepsilon\) and the group bound first, and take \(R\) sufficiently large that the pair trial support lies inside every atomic cutoff.

For a group \(G\), put \(\Phi_G=\bigotimes_{i\in G}\varphi_i\), and let
\[
 \Xi_G=\sum_{\{i,j\}\subset G}r_{ij}^{-3}
       \psi_{e,ij}\!\bigotimes_{k\in G\setminus\{i,j\}}\!\varphi_k,
 \qquad \Psi_G=\frac{\Phi_G-\Xi_G}{\sqrt{1+\|\Xi_G\|^2}} .
\]
Distinct excited pairs are orthogonal with respect to the norm and the one-body form by their different parity labels. Relative to the baseline \(E_{\varphi,G}=\sum_{i\in G}\langle\varphi_i,h\varphi_i\rangle\), the diagonal atomic cost is a sum of the pair costs \(r_{ij}^{-6}\langle\psi_e,(h_1+h_2+1)\psi_e\rangle+O(e^{-cR}r_{ij}^{-6})\). The interaction cross term between \(\Phi_G\) and \(\Xi_G\) only sees the corresponding interacting pair. Single-label terms vanish by parity; Taylor expansion on the compact pair support gives the cross term
\[
 -2r_{ij}^{-6}\langle D_e(g\otimes g),\psi_e\rangle+
 O_\varepsilon(r_{ij}^{-7}+e^{-cR}r_{ij}^{-6}).
\]
The zero-order interaction of \(\Phi_G\) is zero. On the disjoint localized supports, \(\|V_G\|_\infty\le C M_\varepsilon^2/R\) and \(\|\Xi_G\|^2=\|\psi_e\|^2 W_6(G)\), where \(W_6(G)\) is the internal pair weight. Thus the pure quadratic interaction contributes at most \(C_\varepsilon R^{-1}W_6(G)\); normalization changes the relative correction by at most \(C_\varepsilon R^{-6}W_6(G)\). The within-group energy is at most
\[
 E_{\varphi,G}-(C_6-\varepsilon-C_\varepsilon/R)W_6(G).
\]

In the product of group trials the marginal difference at site \(i\) is an even signed density \(\tau_i\) with zero total mass and second absolute moment at most \(C_\varepsilon\alpha_i\), where \(\alpha_i=\sum_{j\in G\setminus\{i\}}r_{ij}^{-6}\). Indeed the one-site trace kills all distinct-pair cross terms and ground/excited terms by integrating at least one odd label. Pair diagonals not containing \(i\) leave \(\varphi_i^2\); each remaining diagonal gives an even marginal with uniformly bounded second moment, less its trace times \(\varphi_i^2\). Between groups both radial reference neutral charges cancel outside their supports by Newton, leaving only the interaction between \(\tau_i\) and \(\tau_j\). Subtract the kernel Taylor terms of degree at most one in each of the two variables. The masses and dipoles cancel exactly; a fourth-derivative bound away from the singularity gives \(C_\varepsilon\alpha_i\alpha_jr_{ij}^{-5}\). By packing, \(\alpha_j\le C R^{-6}\) and \(\sum_{j\ne i}r_{ij}^{-5}\le C R^{-5}\), so the total cross-group contribution is at most \(C_\varepsilon R^{-11} W_6\).

The one-electron-per-site supports become disjoint sectors under different label assignments. Multiply the spatial group product by any spin tensor and take the normalized joint antisymmetrization over the sectors. Disjoint supports and locality of the form preserve the trial energy exactly. This map intertwines simultaneous spin rotations, so it gives a trial in every allowed total-spin representation. Finally the sum of atomic cutoff errors is \(o_R(1)\sum_i s_i^{-6}=o_R(1)W_6\). For fixed \(\varepsilon\), combine the estimates and take \(R\to\infty\) uniformly; then let \(\varepsilon\downarrow0\). This proves the upper half of the theorem.

## Adaptive localization and the cost of ionic defects

Fix a sufficiently large constant \(A\), and let \(\ell_i=A\log s_i\), where \(s_i\) is the nearest-neighbor separation defined above. For each fixed \(M\) used below, when \(R\) is large the radius \((M+10)\ell_i\) is at most \(s_i/100\), and the corresponding balls are disjoint. Take a one-electron smooth squared partition with radial \(\chi_i\) in the ball of radius \(\ell_i\), equal to one on the ball of half that radius, and an exterior part \(\chi_F\) supported at distances at least \(\ell_i/2\) from each site. A sine–cosine transition gives the one-particle IMS potential \(w=\frac12\sum|\nabla\chi|^2\). Its contribution in each atomic ball is a nonnegative radial shell \(w_i\), bounded by \(C\ell_i^{-2}\) and supported in \(\ell_i/2\le |x|\le\ell_i\). Product localization keeps fermionic antisymmetry within each assignment group. Let \(n_i\) denote the number of electrons assigned to atom \(i\) and \(n_F\) the number in the exterior. A neutral cell has \(n_i=1\); all other assigned cells, including empty ones, are ionic.

In a neutral cell use \(h_i=h-w_i\) with Dirichlet boundary at radius \(\ell_i\), and write \(g_i\) for its positive normalized ground state, \(e_i\) for its energy. Radial symmetry and simplicity give radial \(g_i\). Uniformly as \(\ell_i\to\infty\), \(e_i=-1/2+O(e^{-c\ell_i})\), the spectral gap stays positive, and the zero extensions of \(xg_i\) converge to \(xg\) in \(L^2\). For the upper energy comparison cut off \(g\) in the ball. For the lower comparison project on the full-space hydrogen ground state: the small shell takes only a vanishing fraction of the \(3/8\) gap in the orthogonal subspace, and the coupling to \(g\) is controlled by \(\|w_i g\|_2=O(e^{-c\ell_i})\). This gives the exponential energy and \(L^2\) errors. The radius bound on multiplication by \(x\) and the exponential tail of \(g\) give weighted convergence; min–max gives the uniform gap. On the odd subspace the resolvents converge strongly, from exhaustion by Dirichlet balls and \(\|w_i\|_\infty\to0\).

For ionic comparisons keep only half the original on-site electronic repulsion. Denote the corresponding full-space infimum for \(n\) electrons by \(f_{1/2}(n)\), treating \(n=0,1\) exactly. Then \(f_{1/2}(2)>-1\): a minimizing sequence at \(-1\) would approach the ground product by the hydrogen gap; the expectation of the bounded, truncated half repulsion then has a strictly positive limit, a contradiction. For \(n\ge3\), Pauli with spin degeneracy two gives \(f_{1/2}(n)\ge-1-(n-2)/8\). Since the zero- and one-electron values are \(0,-1/2\), choose \(\mu=-1/2+\theta\) with \(0<\theta<\min(1/16,(f_{1/2}(2)+1)/2)\). The resulting strict uniform penalty is
\[
 f_{1/2}(n)-\mu n\ge -1/2-\mu+c|n-1| .
\]
The shell cost \(C n_i/\ell_i^2\) and the exponential baseline shift can be absorbed when \(n_i\ne1\), because \(n_i\le2|n_i-1|\). Hence the ionic on-site lower bound is \(e_i+\mu(n_i-1)+c'|n_i-1|\). Summed over localized cells the chemical term is \(-\mu n_F>0\) unless \(n_F=0\), by neutrality. Exterior kinetic energy is nonnegative and its IMS cost is at most \(C n_F/\ell_{\min}^2\), with \(\ell_{\min}=\min_i\ell_i\). These are form bounds on assignment fibers, not assumptions about the existence of ionic bound states.

## Defect electrostatics and the neutral coupling

Fix a smooth normalized nonnegative radial blob \(\zeta\) supported in the unit ball, and let \(\zeta_s\) be its normalized dilation to radius \(s\). Choose \(M\) large before \(R\). At fixed defect coordinates smear each ionic nucleus and each of its assigned electrons at radius \(S_i=M\ell_i\), and each exterior electron at radius \(S_*=M\ell_{\min}\). Let \(\rho_D\) be their signed density, \(\Phi_D=\rho_D*|x|^{-1}\) its potential, and \(D\) the Coulomb energy including the factor \(1/2\). Only cross-defect interactions are compared here; intra-ionic interactions retain their exact original charges. Radial smearing decreases repulsion and preserves attractions when supports do not overlap, by Newton's theorem. For two localized cells the smeared supports are disjoint. A negative exterior charge can soften a positive ionic nuclear attraction only inside the ball of radius \(S_i+S_*\) about the ionic site. Those variable balls are disjoint, and on the exterior support the point attraction is at most \(2/\ell_i\). Thus all such losses cost at most \(C n_F/\ell_{\min}\). The cross-defect lower bound is
\[
 D(\rho_D)-\sum_{\mathrm{ionic}\ i}D(\rho_{D,i})
      -n_FD(\zeta_{S_*})-C n_F/\ell_{\min},
\]
where \(\rho_{D,i}\) is the whole smear of one ionic cell. Its artificial self-energy is at most \(C(n_i+1)^2/S_i\) by the bounded convolved Coulomb kernel. For \(n_i\ge2\), at least \(n_i(n_i-1)/(4\ell_i)\) of real on-site repulsion is available, so a fixed large \(M\) absorbs the artificial self-cost in at most half that repulsion. For \(n_i=0\), the empty-site penalty pays the cost \(O(S_i^{-1})\). Exterior self-cost and softening losses are paid from the \(-\mu n_F\) term. The retained positive \(D(\rho_D)\) is common to the next comparison.

At neutral site \(i\) also smear the nucleus and electron, at radius \(T_i=M\ell_i\). This gives site-dependent potential \(\Phi_i=\zeta_{T_i}*\Phi_D\), not a single site-independent smeared field. Interactions with other localized sites have no softened attraction because their support radii are small relative to the separation; like-charge repulsions can only decrease. Exterior electrons can soften neutral nuclear attraction in disjoint balls of radius \(T_i+S_*\), costing another \(C n_F/\ell_{\min}\). The cross lower bound is thus the sum of
\[
 W_i(x_i)=\Phi_i(y_i)-\Phi_i(y_i+x_i)
\]
less this cost. Set \(t_i=\sup_{B(y_i,\ell_i)}|\nabla\Phi_i|\). Convolution Cauchy–Schwarz and disjoint enlarged balls give
\[
 t_i^2\le C T_i^{-3}
        \int_{B(y_i,T_i+\ell_i)}|\nabla\Phi_D|^2,\qquad
 \sum_i\ell_i^2 t_i^2\le C\ell_{\min}^{-1}D(\rho_D).
\]
Here \(\int|\nabla\Phi_D|^2=8\pi D(\rho_D)\). These bounds hold for arbitrary fixed defect coordinates and charges.

Let \(P_i=|g_i\rangle\langle g_i|\) on the spatial neutral cell, with the spin identity understood, and \(Q_i=1-P_i\). The ground compression \(P_iW_iP_i=c_iP_i\) vanishes for every remote smeared source disjoint, after both smearings, from \(B(y_i,\ell_i)\), by harmonic averaging against the radial ground density. This includes all localized defect cells. An exceptional exterior electron affects at most one neutral neighborhood; its potential is bounded by \(C/S_*\), so \(\sum_i|c_i|\le C n_F/\ell_{\min}\). Since \(|W_i|\le\ell_i t_i\), the two mixed and excited terms in its form are bounded in absolute value by \(3\ell_it_i\|Q_i\psi\|\|\psi\|\) beyond the ground compression. Young's inequality gives the operator lower bound
\[
 W_i\ge-\beta_R Q_i-\bigl(|c_i|+C\beta_R^{-1}\ell_i^2t_i^2\bigr)I,\qquad
 \beta_R=\ell_{\min}^{-1/2}.
\]
Summing first at fixed defects, then integrating, uses at most \(C\ell_{\min}^{-1/2}D(\rho_D)\) of the same retained positive Coulomb energy. The scalar costs fit into the exterior penalty. This leaves only a vanishing fraction of the neutral excitation energy sacrificed, uniformly in all ionic occupancies and exterior coordinates.

## The neutral lower bound at arbitrary spacings

On the neutral cells set \(H_0=\sum_i(h_i-e_i)\). By Newton averaging, \(P_iV_{ij}P_i=0\) as an operator on cell \(j\). Write
\[
 T_{ij}=-\nabla^2|y_i-y_j|^{-1},\quad T_{ii}=0,\qquad
 V_{ij}=x_i\cdot T_{ij}x_j+Z_{ij}.
\]
The notation \(T_{ij}\) denotes the negative Hessian of the inverse-distance kernel evaluated at \(y_i-y_j\). Taylor's theorem gives \(\|Z_{ij}\|\le C(\ell_i+\ell_j)^3r_{ij}^{-4}\le C_A(\log r_{ij})^3r_{ij}^{-4}\). Shell packing gives absolute row sums at most \(C_A(\log R)^3 R^{-4}\). Extract pair creation \(P_iP_j\to Q_iQ_j\) and its adjoint. All other \(Z_{ij}\) terms are supported on \(1-P_iP_j\) on both sides and are controlled in form by \(\|Z_{ij}\|(\langle Q_i\rangle+\langle Q_j\rangle)\), whose sum is \(o_R(1)H_0\) by the fixed gap.

The dipole term is at the critical non-absolutely-summable power, so use a quadratic form bound instead. For finite vector coefficients \(p_i\), let \(F(x)=\sum_i p_i\zeta_{s_i/4}(x-y_i)\), with the normalized radial blobs on disjoint balls. Fourier representation of the Coulomb form gives
\[
 0\le D(\operatorname{div}F)\le C\|F\|_2^2
      \le C\sum_i |p_i|^2/s_i^3 .
\]
Off-diagonal coefficients are the exact intersite dipole tensor by integration by parts and two harmonic mean-value averages, and the diagonal has the same bound. Subtract the diagonal and polarize to obtain
\[
 \left|\sum_{i,j}p_i^*T_{ij}q_j\right|
 \le C\Bigl(\sum_i|p_i|^2/s_i^3\Bigr)^{1/2}
       \Bigl(\sum_j|q_j|^2/s_j^3\Bigr)^{1/2}.
\]
The bound also holds for Hilbert-valued coordinates by basis extension. In each Cartesian component write \(x_i=b_i+b_i^\dagger+c_i\) with \(b_i=P_ix_iQ_i\) and \(c_i=Q_ix_iQ_i\). After taking out pair creation and annihilation, reorder only distinct sites so every remaining expectation is a pairing of Hilbert-valued vectors \(b_i\psi,c_i\psi\) against \(T_{ij}\) (for example \(b_ib_j^\dagger=b_j^\dagger b_i\)). Their squared weighted norms are bounded by \(C\sup_i(\ell_i^2/s_i^3)\sum_i\langle Q_i\rangle\). This costs \(o_R(1)H_0\), not an absolute dipole sum.

## A positive square for the pair creation term

Use real one-site eigenmodes in \(Q_i\), and write \(\mathcal A=\bigoplus_i(h_i-e_i)|_{Q_i}\). Its spectrum is separated from zero uniformly. Embed the neutral tensor product in an auxiliary boson Fock space by mapping each one-site ground state to the local vacuum and each excitation mode to a single boson in that mode. The image has at most one boson per site; spin is a separate factor. The compressed free and extracted pair terms are exactly those of \(d\Gamma(\mathcal A)\) and
\[
 \frac12\sum_{\alpha,\gamma}K_{\alpha\gamma}
       (b_\alpha^\dagger b_\gamma^\dagger+b_\alpha b_\gamma).
\]
Here the off-diagonal site block of the real symmetric \(K\) is the coefficient array of \(Q_iQ_jV_{ij}g_i g_j\), and diagonal site blocks vanish. The dipole transition maps have norms at most \(\ell_i\). The weighted tensor bound just proved bounds their contribution to \(\|K\|\) by \(C\sup_i(\ell_i^2/s_i^3)\), and absolute Schur bounds the remainder by \(C_A(\log R)^3R^{-4}\). Thus \(\|K\|=o_R(1)\), and \(K\) is Hilbert–Schmidt for every finite site count, because each pair block is a two-site \(L^2\) vector.

Allocate the already estimated neutral form losses and an extra fraction \(C\|K\|^2\) of the free energy, leaving \(\mathcal A'=(1-o_R(1))\mathcal A\). Its gap remains uniform. The real symmetric operator
\[
 X=\int_0^\infty e^{-t\mathcal A'}K e^{-t\mathcal A'}\,dt
\]
solves \(\mathcal A'X+X\mathcal A'=K\). The gap and \(\|(\mathcal A')^{1/2}e^{-t\mathcal A'}\|\le C t^{-1/2}e^{-gt/4}\) imply \(\|(\mathcal A')^{1/2}X(\mathcal A')^{-1/2}\|\le C_g\|K\|\). Therefore \(X\mathcal A'X\le C_g\|K\|^2\mathcal A'\), payable by the extra free fraction. Expand the positive form \((b+Xb^\dagger)^\dagger\mathcal A'(b+Xb^\dagger)\): the anomalous term is exactly the pair creation term by symmetrization of \(\mathcal A'X\), with added normal term \(d\Gamma(X\mathcal A'X)\) and scalar \(\operatorname{Tr}(X\mathcal A'X)\) from the bosonic commutators. The extracted free-plus-pair form is consequently bounded below by
\[
 -\operatorname{Tr}(X\mathcal A'X)
   =-\frac12\sum_{\alpha,\gamma}
        \frac{|K_{\alpha\gamma}|^2}{a'_\alpha+a'_\gamma}.
\]
Here \(a'_\alpha\) are the eigenvalues of \(\mathcal A'\); use the explicit entries of \(X\) and symmetry to get the identity. Truncate in the one-site eigenbasis first, using the uniform form bound and Hilbert–Schmidt convergence, then compress to the hard-core subspace. The ordered-pair factor \(1/2\) cancels the two orientations of each unordered site pair. No assertion of canonical boson commutators on the original hard-core excitations is needed.

For each site pair, the vector of \(K\) is \(r_{ij}^{-3}D_e(g_i\otimes g_j)\) plus an \(L^2\) error at most \(C_A(\log r_{ij})^3r_{ij}^{-4}\). The leading source is odd in each variable, and the weighted convergence \(xg_i\to xg\) and uniform odd-sector gap give convergence of the corresponding two-site resolvent expression to \(C_6\). This is uniform: any sequences of growing \(\ell_i,\ell_j\) have the same limit and rotations remove the orientation dependence. The error after division by \(r_{ij}^{-3}\) is bounded by \(C_A(\log r_{ij})^3/r_{ij}\), vanishing uniformly for \(r_{ij}\ge R\). The neutral lower bound relative to its own atomic ground sum is thus
\[
 -(C_6+o_R(1))\sum_{\substack{i<j\\\text{both neutral}}}r_{ij}^{-6}.
\]
All per-pair coefficient errors are measured in the corresponding \(r_{ij}^{-6}\), not in the site count.

Lastly,
\[
 \left|\sum_i e_i+N/2\right|
    \le C\sum_i e^{-c\ell_i}
    =o_R(1)\sum_i s_i^{-6}=o_R(1)W_6
\]
by the choice \(cA>6\) and the nearest-pair count. Dropping the remaining nonnegative defect penalties and increasing the neutral pair sum to the full sum gives the uniform lower bound on each assignment fiber. Sum the exact IMS localization norms to one. The full-space lower bound applies to every spin sector, and the trial yields the upper bound in every such sector.

## References

1. I. Anapolitanos. [Remainder estimates for the long range behavior of the van der Waals interaction energy](https://arxiv.org/abs/1308.4808v2). Theorems 1.4–1.5 give the leading London coefficient with count-dependent separation hypotheses and remainders.
2. I. Anapolitanos and M. Hofacker. [Energy and radius estimates for molecules](https://arxiv.org/abs/2611.20206), pp. 2–3. The joint-limit issue and separated-atom ionization setting.
3. E. H. Lieb and W. E. Thirring. [Universal nature of van der Waals forces for Coulomb systems](https://doi.org/10.1103/PhysRevA.34.40). Phys. Rev. A 34 (1986), 40–46. Earlier molecular-attraction upper methods.
4. I. Anapolitanos and I. M. Sigal. [Long-range behavior of the van der Waals force](https://publikationen.bibliothek.kit.edu/en/1000070276). Comm. Pure Appl. Math. 70 (2017), no. 9. Earlier exact fixed-count London asymptotics.
