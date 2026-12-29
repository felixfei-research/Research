See the [revised paper](proof.pdf) for the current proof.

# The Overhauser critical temperature in high-density Coulomb Hartree–Fock jellium: sharp logarithmic asymptotics

Felix Dongting Fei · 17 December 2026

**Abstract.** In three-dimensional spin-$\tfrac12$ Coulomb Hartree–Fock jellium, the supremal temperature for strict free-energy improvement over all translation-invariant states has the sharp high-density logarithmic exponent $\pi^{3/2}$ in Fermi units. A tangent spin rotation gives the low-temperature gain. Global stability above that scale requires a separate finite-amplitude argument: an all-transfer opposite-sign estimate and a spectral split of the relative Fermi–Dirac entropy absorb the remaining exchange without an additive error. The result is variational and thermodynamic within Hartree–Fock, not a transition claim for the fully interacting gas.

## Variational setting and result
In atomic units let $k_F=(3\pi^2\rho_{\rm phys})^{1/3}$, $g=k_F^{-1}$, and $\tau=T/k_F^2$. Rescale momentum by $k_F$, so the density is $\rho_0=1/(3\pi^2)$, the kinetic symbol is $|p|^2/2$, and the unscaled Coulomb multiplier is $4\pi/|p|^2$; momentum measure throughout is $dp/(2\pi)^3$, except when an operator kernel explicitly uses $dp$. In a cubic periodic cell of side $\ell$ take the usual neutralized Hartree–Fock free energy per volume of a spin density matrix $0\le\Gamma\le1$ with trace per volume $\rho_0$. Thus the kinetic, direct, exchange and entropy terms are
$
 \ell^{-3}\left\{\operatorname{Tr}\!\left(-\tfrac12\Delta\,\Gamma\right)
     +\tfrac g2 D_\ell(\rho_\Gamma-\rho_0)
     -\tfrac g2\mathcal Q_\ell(\Gamma)+\tau\operatorname{Tr} s(\Gamma)\right\}.
$
Here $s(x)=x\log x+(1-x)\log(1-x)$, and $D_\ell$ is the Coulomb quadratic form of the density against the periodic Green function with zero mean; it is nonnegative. The quadratic exchange $\mathcal Q_\ell$ integrates $\operatorname{tr}_{\mathbb C^2}|A(x,y)|^2$ against that same function. We absorb the division by volume into traces and quadratic forms below. The admissible density matrices have finite kinetic energy and the corresponding finite terms. Large-cell variational bounds below are stated as liminf for arbitrary competitors and strict trial limsup, so they apply in the thermodynamic comparison without requiring a separate existence theorem for an unrestricted thermodynamic optimizer. Equivalently one can use the liminf of the periodic infima for the unrestricted variational value. The translation-invariant value is the continuum density-fixed minimum over all spin matrix symbols; its periodic infima converge to it as shown below.

Let $\tau_c(g)$ be the supremum of the positive scaled temperatures at which the unrestricted thermodynamic infimum is strictly less than this translation-invariant infimum.

**Theorem.**
For each $0<\Lambda_0<\pi^{3/2}<\Lambda_1$, and all sufficiently small $g>0$,
$
 \begin{array}{ll}
 \tau\ge \exp(-\Lambda_0/\sqrt g): &\text{no strict thermodynamic gain},\\
 0<\tau\le \exp(-\Lambda_1/\sqrt g): &\text{strict thermodynamic gain}.
 \end{array}
$
In particular
$
\lim_{g\downarrow0}\sqrt g\,\log(1/\tau_c(g))=\pi^{3/2}.\tag{1}
$


Overhauser [5] identified zero-temperature instability. Delyon et al. [1] refined the zero-temperature spin-wave trial. Gontier, Hainzl and Lewin [3] proved bounds on the ground-state gain and on the high-temperature region. Their Eq. (3), in these units and for small $g$, gives
$
 \tau_c(g)\le\tfrac54\exp(-\sqrt{\pi/2}/\sqrt g),
$
with a paramagnetic fluid above that bound. Their relative free-energy formula and entropy coercivity are inputs here. The result does not determine a prefactor, uniqueness, the exact thermal phase diagram at a fixed density, or a finite-cell transition. No conclusion is drawn for the fully correlated Coulomb gas.

## The homogeneous reference
Use a continuum minimizing homogeneous symbol $B$. By the spin reduction of Gontier–Lewin [4], Theorem 2 and Lemma 1 and rearrangement, one can choose a fixed spin basis with radial nonincreasing occupations $n_1,n_2$. In particular no paramagnetic assumption is made for their minimum. Let
$
\begin{gathered}
 f_\tau(x)=(1+e^{x/\tau})^{-1},\qquad
 n_i(p)=f_\tau(\xi_i(p)),\qquad
 \xi_i(p)=\varepsilon_i(|p|)-\mu,\\
 \varepsilon_i(r)=r^2/2-g\int\frac{4\pi n_i(q)}{|p-q|^2}\frac{dq}{(2\pi)^3}.
 \end{gathered}\tag{2}
$
Here $|p|=r$, and the chemical potential $\mu$ is common by fixed total trace. Radial monotonicity of the convolution implies $\varepsilon_i(r')-\varepsilon_i(r)\ge(r'^2-r^2)/2$ for $r'\ge r$.

For later uniformity, the homogeneous free energy lies above the free-sea Hartree–Fock energy plus $c(\rho_1-\rho_2)^2-C\tau^2$ for small $g,\tau$, where $\rho_i=\int n_i\,dp/(2\pi)^3$. Indeed the Coulomb integral at fixed occupancy cap and mass is maximized by a ball: rearrange radially and apply the bathtub comparison to each of the two copies against a radial decreasing Coulomb convolution. Thus exchange is bounded in magnitude by $C_x\sum_i\rho_i^{4/3}$. The ideal canonical free energy of each spin is at least $C_k\rho_i^{5/3}-C\tau^2$: insert the zero-temperature chemical potential into the ideal variational dual. In the radial energy integral the error is bounded by $C\tau\int_0^\infty\sqrt E\,e^{-|E-\mu_i|/\tau}\,dE=O(\tau^2)$, uniformly in the mass split, also at $\mu_i=0$. The convexity defect of $\sum_i\rho_i^{5/3}$ at equal split controls the defect of $\sum_i\rho_i^{4/3}$ by a uniform ratio, positive in the limit at the equal split and continuous away from it. For small $g$ the remaining defect bounds $c(\rho_1-\rho_2)^2$, and equal balls realize the reference zero-temperature energy. The pure free sea is an admissible trial at positive temperature, hence $\rho_i=\rho_0/2+O(\tau)$.

The convolution in (2) is uniformly bounded using $0\le n_i\le1$ on a unit ball around $p$ and mass outside it. The mass estimate and kinetic comparison yield $\mu\to1/2$ as $g,\tau\to0$ and actual Fermi radii $R_i\in[1/2,2]$ with $\xi_i(R_i)=0$. Indeed a chemical potential separated below or above $1/2$ forces the masses, by comparison to ideal Fermi functions with $O(g)$ shifts, away from $\rho_0/2$. The bound
$
|n_i(p)-\mathbf1_{\{|p|<R_i\}}|
 \le e^{-||p|^2-R_i^2|/(2\tau)}\tag{3}
$
then gives $\rho_i=R_i^3/(6\pi^2)+O(\tau)$, and $R_i=1+O(\tau)$. Finally the convolution in (2) has modulus $C\delta(1+\log_+(1/\delta))$ for a displacement $\delta\le1$: split distances at $2\delta$ and $1$, use the occupancy cap in the near and intermediate regions and the mass bound in the far region. All these constants are uniform towards the high-density, low-temperature limit.

## Strict gain by a tangent spin rotation
Let $0<\tau\le e^{-\Lambda_1/\sqrt g}$. Choose $U$ with $\pi^{3/2}/2<U<\Lambda_1/2$ and a small fixed $\delta>0$. Set $r=e^{-U/\sqrt g}$. Use pairs $p=(-R_1+s,z)$ in spin one and $p+Q$ in spin two, with
$
 Q=(R_1+R_2)e_1,\qquad |z|\le r,\qquad
 s=\pm e^{-x/\sqrt g},\qquad U+\delta\le x\le2U-\delta.
$
The two radial displacements from their respective radii are of opposite sign and magnitude $|s|(1+o(1))$; here $r^2/|s|\to0$ uniformly. The occupation difference has magnitude $1+o(1)$ by $|s|/\tau\to\infty$. The energy difference has magnitude $2|s|(1+o(1))$: the kinetic radial slopes sum to $R_1+R_2=2+o(1)$, and the convolution modulus costs $O(g|s|(1+\log(1/|s|)))=o(|s|)$.

Rotate each pair by a small angle proportional to $u(x)/|s|$, with $u\ge0$ smooth compactly supported in the interval and the sign chosen so the first-order off-diagonal amplitudes agree in sign. The rotation leaves all occupations as eigenvalues, the total trace, and the constant charge density unchanged (the off-diagonal connects different spins). At fixed $g,\tau$ it is a bounded-angle direction as the common angle multiplier tends to zero. The second-order cost from the linear reference Fock symbol is the integral of $|n_1-n_2|\,|\varepsilon_2-\varepsilon_1|\,u(x)^2/|s|^2$. The negative exchange at the same order has the Coulomb kernel between pairs of first-order amplitudes; the two conjugate spin channels cancel the factor $1/2$. The diagonal changes start at order two in the multiplier, and have no contribution to the quadratic exchange at this order. The entropy and direct terms are unchanged exactly.

For the transverse disk $D_r$, the integral normalized by its area of $(|z-z'|^2+d^2)^{-1}$ on $D_r^2$ is at least $2\pi\log(r/|d|)-C$ for $0<|d|\le r$. In fact the overlap fraction of two disks displaced by $w$, $|w|\le r$, is at least $1-C|w|/r$; integrate this bound in polar coordinates. Since $|s-s'|\le2\max(|s|,|s'|)$, the result is at least $(2\pi/\sqrt g)(\min(x,y)-U)-C$. Removing the common transverse factor $|D_r|/(2\pi)^3$, the positive cost is
$
 \frac{4+o(1)}{\sqrt g}\int u^2.
$
The gain is at least
$
 \frac{4+o(1)}{\pi\sqrt g}\iint u(x)u(y)(\min(x,y)-U)\,dx\,dy.
$
Here each longitudinal measure contributes $dx/\sqrt g=|ds|/|s|$; the cost has two signs and the exchange four pairs of signs, with $4\pi\,2\pi/(2\pi)^3=1/\pi$. The kernel $\min(x,y)-U$ on $[U,2U]$ has top eigenvalue $4U^2/\pi^2>\pi$, by the inverse of $-d^2/dx^2$ with Dirichlet left and Neumann right condition. A nonnegative smooth $u$ on a slightly smaller interval has quotient $>\pi$ by approximation of the first sine. The quadratic term is therefore strictly negative uniformly for the stated temperature range at small $g$, and at each fixed $g,\tau$ a sufficiently small nonzero rotation proves strict gain. The periodic implementation and density adjustment are given below.

## A sharp opposite-sign exchange bound
Use the relative identity of [3], Eq. (18) and the entropy coercivity there (see also [2], Lemma 1). They give, with $D=\Gamma-B$ and $H$ the relative Fermi–Dirac entropy,
$
\begin{gathered}
 \mathcal F(\Gamma)-\mathcal F(B)=\tau H-\tfrac g2\mathcal Q(D)+\text{nonnegative direct term},\\
 \tau H\ge\operatorname{Tr}(WD^2).
 \end{gathered}\tag{4}
$
Here $W_i(p)=\xi_i(p)\coth(\xi_i(p)/(2\tau))$, continuously defined as $2\tau$ at zero, and $W$ is comparable to $w=\tau+|\xi|$. The trace constraint cancels the chemical term. The identity is understood with the vanishing-density discretization errors treated below.

Write $D_o$ for the part joining opposite signs of $\xi$ and $D_d$ for the remaining part. For each transfer $Q$ and ordered spin indices $i,j$, the relevant opposite-sign susceptibility is
$
 m_{ij,Q}(p)=
 \frac{\mathbf1_{\{\xi_i(p)\xi_j(p+Q)\le0\}}}{W_i(p)+W_j(p+Q)}.
$
The zero sets are immaterial to the integral bound. In the Fourier exchange form, the transfer is preserved, while $\operatorname{Tr}(WD^2)$ assigns weight $(W_i(p)+W_j(p+Q))/2$ per ordered channel entry. Thus
$
\begin{gathered}
 \frac g2\mathcal Q(D_o)\le b\,\operatorname{Tr}(WD^2),\\
 b=\sup_{i,j,Q}\left\|
 \frac{g}{2\pi^2}\sqrt{m_{ij,Q}(p)}
       |p-p'|^{-2}\sqrt{m_{ij,Q}(p')}
 \right\|_{L^2(dp)\to L^2(dp)}.
 \end{gathered}\tag{5}
$
The displayed norm uses Lebesgue measure and the coefficient is $4\pi g/(2\pi)^3$. We prove that for sequences $g,\tau\to0$ with $\sqrt g\log(1/\tau)\le\Lambda_0$, the right side has $\limsup b\le\Lambda_0^2/\pi^3$.

### Transfers away from tangency
Write $q=|Q|$. If $q\ge2+\eta$ for fixed $\eta>0$, simultaneous small kinetic deviations from the two Fermi spheres are excluded by triangle inequality and $R_i,R_j\to1$. Radial monotonicity in (2) bounds the two absolute dispersion deviations below by their respective kinetic deviations. Therefore $m\le C_\eta/(1+|p|^2)$ (using the first kinetic term at large $|p|$); the Coulomb Schur test with factor $\sqrt m$ gives $O_\eta(g)$. Indeed $|\cdot|^{-2}*(1+|\cdot|^2)^{-1}$ is bounded by a near/far split or radial rearrangement. For $q\le2-\eta$, the same estimate applies away from simultaneous neighborhoods of the two Fermi surfaces. In such neighborhoods the normals cannot be antipodal. A uniformly finite cover by small cylinders can be taken with longitudinal direction having positive scalar product at least $c_\eta$ with both radial normals, using the normalized sum of the normals and compactness of the pairs. Along each longitudinal line in a cylinder both dispersions are strongly increasing with slope at least $c_\eta$; extend monotonically with this minimum slope outside the cylinder if a zero lies outside it. Opposite signs occur only between the two roots, and the sum of the absolute deviations there is at least $c_\eta$ times their separation. Therefore $\int m\,ds\le C_\eta$ along each longitudinal line. A ball of distance $\tau$ from the evaluation point costs $O(1)$ since $m\le1/(4\tau)$; at perpendicular distance at least $\tau$ integrate first in the longitudinal variable to get a planar log; at smaller perpendicular distance outside this ball use denominator $\ge\tau^2$ and the line-integral bound. The operator norm is $O_\eta(g(1+\log(1/\tau)))=o(1)$. This includes $Q=0$.

### Near-tangent estimates
It remains to consider any sequence $q\to2$, choosing $Q=qe_1$. Set
$
 p=(u+s,z),\quad u=(R_j^2-R_i^2-q^2)/(2q),\quad
 D_*=R_i^2-u^2.
$
The two kinetic deviations are
$
 \tfrac12(s^2+|z|^2-D_*)+us,\qquad
 \tfrac12(s^2+|z|^2-D_*)+(u+q)s.
$
Here $u\to-1$, $u+q\to1$, $D_*\to0$. The sum of their absolute values controls $|s|$ by their difference, and $\big||z|^2-D_*\big|$ for bounded $s$ by subtracting $s^2$. At large $|s|$ it controls $s^2$. Thus $\int m(s,z)\,ds\le C(1+\log(1/\tau))$ uniformly. For $D_*>0$ put $r_0=\sqrt{D_*}$ and $\ell(z)=||z|-r_0|$; for $D_*\le0$ put $\ell(z)=|z|$. On a dyadic transverse annulus $\ell\asymp r$, define
$
 d_r=
 \begin{cases}
 \tau+r^2+rr_0,&D_*>0,\\
 \tau+r^2+|D_*|,&D_*\le0 .
 \end{cases}
$
The mismatch $\big||z|^2-D_*\big|$ controls $d_r-\tau$ up to uniform constants. Hence for $|s|\le M d_r$, $m\le C/d_r$ on a small annulus, with fixed $M$. Globally $m\le C/(\tau+|s|)$ and it decays quadratically at large $|s|$. In the main range $M d_r\le |s|\le C_1r$, with $M$ large and $r$ sufficiently small, the two kinetic deviations have opposite signs, and the sum of their absolute values is $q|s|$. Radial monotonicity therefore gives the sharp $m\le(q|s|)^{-1}$ there. Annuli bounded away from zero have bounds with constants depending on their fixed lower radius as $r_0,D_*\to0$.

For clarity, the transverse estimates used to isolate the main log are as follows. For a disk of radius $d\ge\epsilon>0$, the area of its intersection with $\ell\le\epsilon$ is $O(d\epsilon)$, uniformly in $r_0$. Coarea reduces this to the bound $O(d)$ for the length of a circle in a disk of radius $d$; the degenerate-circle case is immediate. Use a dyadic partition $\chi_j(\ell)$ with $\sum\chi_j^2=1$ off the zero set. The localization error in the Coulomb form has factor $\tfrac12\sum_j(\chi_j(\ell(z))-\chi_j(\ell(z')))^2$, bounded by $C|z-z'|^2/\ell(z)^2$ for $|z-z'|\le\ell(z)/2$, and by a constant otherwise. With Schur weight $\sqrt m\,\ell^{-a}$, $0<a<1$, drop the longitudinal denominator and integrate using the uniform bound on $\int m\,ds$. In the near region the error factor cancels the transverse singularity. In a larger dyadic distance disk of radius $d$, the integral of $\ell(z')^{-a}$ is $O(d^{2-a})$, by splitting $\ell\ge d$ and using the thin-strip area below $d$. The remaining weighted error on that scale is $O((\ell(z)/d)^a)$, summable. Thus the error has norm $O(g(1+\log(1/\tau)))$, and the localized form is bounded by the supremum of its annular norms.

On an annular support, the transverse kernel for fixed $s,s'$ has row and column integrals at most
$
2\pi\log_+(Cr/|s-s'|)+C.\tag{6}
$
Within transverse distance $Cr$ integrate the full planar disk. Beyond it the area per distance scale $d$ is $O(dr)$ by the strip estimate, so the excess contributes the summable $O(r/d)$. Consequently the norm reduces to a longitudinal log bound. The additive constant in (6) costs $O(1+\log(1/\tau))$ before multiplication by $g$. On $|s|\le M d_r$ the logarithmic kernel has Schur bound $O(1+\log_+(r/d_r))$, using $m\le C/d_r$ and the integral of a decreasing logarithmic kernel over an interval of length $O(d_r)$. On $|s|\ge C_1r$ use $m\le C/|s|$ and log support of size $O(r)$ to get $O(1)$ for the log term. If the main interval is empty, these same two bounds cover it by splitting the overlapping low and high ranges. Annuli bounded away from zero satisfy the same desired $o(g^{-1})$ pre-factor bound: $m\le C/(r^2+s^2)$ up to constants depending on that lower radius, and the integrated log has size $O(r)$, while the integrated $m$ is $O(1)$. The actual symmetrized Coulomb operator is positive semidefinite since the inverse Fourier transform of $|p|^{-2}$ is positive. Its main/tail cross-block norms are bounded by the geometric means of the corresponding diagonal norms. The main bound below is $O((1+\log(1/\tau))^2)$ before $g$, so all these cross terms cost $O(g(1+\log(1/\tau))^{3/2})=o(1)$.

For the sharp main contribution use
$
 \log_+(Cr/|s-s'|)\le \log(C_2r/\max(|s|,|s'|))
      +\log_+(\max(|s|,|s'|)/|s-s'|),
$
where $C_2$ is large compared with $C_1$ and $C$. The last term is an upper error. Its Schur integral against $ds'/|s'|$ is uniformly bounded: for disparate magnitudes it decays with their ratio, and for comparable magnitudes the diagonal logarithmic singularity is integrable. In logarithmic coordinates $x=\log(C_2r/|s|)$, the leading log is $\min(x,x')$. Both signs of $s$ have weight at most $ds/(q|s|)$; the all-ones two-sign matrix times $1/q$ has norm $2/q=1+o(1)$. The coordinate interval is contained in $[0,L_r]$ with $L_r=\log_+(C_2r/(M d_r))$. Extension by zero to the full interval and the Dirichlet–Neumann calculation give norm at most $4L_r^2/\pi^2$. Since $d_r\ge r^2+\tau$, $L_r\le\tfrac12\log(1/\tau)+O(1)$. Including the factor $2\pi$ in (6) and $g/(2\pi^2)$ in (5) gives
$
 \limsup b\le \limsup \frac{g}{\pi}\frac4{\pi^2}
                  \left(\tfrac12\log(1/\tau)\right)^2
       \le\frac{\Lambda_0^2}{\pi^3}.
$
To pass from per-sequence to the supremum, take any maximizing sequence of transfers. Subsequences either tend to $2$, stay a fixed distance below or above it, or escape to infinity (covered by the above-tangency bound). This proves the uniform claim.

## Same-sign exchange without an additive error
Put $\mathcal L=1+\log(1/\tau)$ for $0<\tau<1$. We will use two estimates:
$
\mathcal Q(A)\le C\mathcal L\operatorname{Tr}(wA)\quad(0\le A\le1),\qquad
 \mathcal Q(X)\le C\mathcal L^2\operatorname{Tr}(wX^2)\quad(X=X^*).\tag{7}
$
Here the first estimate is about positive contractions, not necessarily homogeneous. To prove it, let $P_i$ project onto $w\asymp \delta_i=2^i\tau$ and $A_{ij}=P_iAP_j$. A Coulomb row integral from shell $j$ is at most $C\mathcal L\delta_j$: for small $\delta_j$ use radial monotonicity, shell thickness $O(\delta_j)$ and angular integration, which contributes at most a log; for $\delta_j\gtrsim1$ the shell fits in a ball of radius $O(\sqrt{\delta_j})$. Set $E_i=\delta_i\operatorname{Tr} A_{ii}$. Within each transfer channel both momenta of $A_{ij}$ are in their prescribed shells, so Schur gives
$
 \mathcal Q(A_{ij})\le C\mathcal L\min(\delta_i,\delta_j)\|A_{ij}\|_{\rm HS}^2
 \le C\mathcal L\,2^{-|i-j|}E_{\max(i,j)}
$
by $A^2\le A$. A second cross-term bound follows from $A_{ij}=A_{ii}^{1/2}C_{ij}A_{jj}^{1/2}$ with $\|C_{ij}\|\le1$ by positivity. For the momentum shift $U_k$, trace Cauchy–Schwarz bounds the exchange integrand of $A_{ij}$ and $A_{mn}$ by
$
 [\operatorname{Tr}(A_{ii}U_k A_{mm}U_k^*)\,\operatorname{Tr}(A_{jj}U_k A_{nn}U_k^*)]^{1/2}.
$
Integrate in $k$ with Coulomb weight and use Cauchy–Schwarz. For each diagonal pair the integrated bound is $C\mathcal L\min(\delta_m\operatorname{Tr} A_{ii},\delta_i\operatorname{Tr} A_{mm})$, since each contraction is dominated by its shell projection. For a fixed internal offset $j-i=n-m=e$, ordinary exchange Cauchy–Schwarz thus gives decay $2^{-|e|}$, and the positive factorization gives decay $2^{-|i-m|}$, with the corresponding square-root products of the $E$'s. Take the geometric mean of the bounds. For each fixed $m-i$, the sum over $i$ of the resulting product of four $E$'s to power $1/4$ is at most $\sum E_i$ by arithmetic–geometric mean, since each index is $i$ plus a fixed shift. Sum the geometric external weight, then sum in $e$ by the triangle inequality for $\mathcal Q^{1/2}$. This proves the first estimate in (7). One may begin with finite shell truncations and pass by the resulting weighted bound.

For the second estimate apply the weighted Coulomb Schur test in each transfer channel using the weight $w$ of one index, then sum and use self-adjointness. The needed row integral of $|p-q|^{-2}/w(q)$ is bounded by $C\mathcal L^2$: each small shell contributes $C(1+\log(1/\delta_j))$ by the same angular integral, and larger shells contribute a summable $C\delta_j^{-1/2}$. This proves (7).

Fix $M>4$. The same-sign pieces with at least one momentum in the thermal core $|\xi|\le M\tau$ have row bound $CM\tau\mathcal L$ on that index. Hence their exchange is at most $CM\mathcal L\operatorname{Tr}(wD^2)$, summing the finitely many left/right blocks using the exchange Cauchy–Schwarz inequality. Multiplication by $g$ makes this $o(\tau H)$ for fixed $M$ in the regime $g\mathcal L^2=O(1)$. In each far same-sign block write the difference up to sign as $A-B_f$, with $A$ a particle or a hole positive contraction and $B_f=f_\tau(|\xi|)\le e^{-M}$. The relative entropy to $B_f$ on each block is at most $H$: pinching preserves the reference linear terms and reduces the convex trace entropy, and particle–hole exchange preserves the scalar relative entropy.

Diagonalize $A,B_f$ with eigenvalues $a_u,b_v$. Relative entropy is exactly the sum of
$
 |\langle u,v\rangle|^2 h(a_u|b_v),\qquad
 h(a|b)=a\log(a/b)+(1-a)\log((1-a)/(1-b)).
$
The formula follows by expanding the four spectral traces, and the summands are nonnegative (so spectral integration or finite truncation applies). Set $x=|\xi_v|/\tau\ge M$. If $a\ge\sqrt b$, then
$
 h(a|b)\ge a\log(a/b)-a\ge a(x/2-1),
$
since $(1-a)\log((1-a)/(1-b))\ge b-a$. Split $A=A_{\rm hi}+A_{\rm lo}$ spectrally at $a=e^{-M/2}$, replacing excluded eigenvalues by zero in each part. In the high part $a\ge\sqrt b$ for every $v$, so the overlap formula gives $\operatorname{Tr}(wA_{\rm hi})\le C\tau H$, and the first bound in (7) yields $g\mathcal Q(A_{\rm hi})\le Cg\mathcal L\,\tau H$, with no subtractive constant.

For $A_{\rm lo}-B_f$, use $a'=a$ for low $a$ and zero for high $a$. If low $a\ge\sqrt b$, the preceding estimate bounds $\tau h$ below by $c w_v(a-b)^2/a\ge ce^{M/2}w_v(a-b)^2$. If low $a<\sqrt b$, the scalar entropy curvature along the segment from $b$ to $a$ gives $\tau h\ge\tau(a-b)^2/(2\sqrt b)\ge ce^{M/3}w_v(a-b)^2$, since $e^{x/2}/(1+x)\ge c e^{M/3}$ for $x\ge M$. For high $a$ the earlier bound $c w_va$, together with $b^2\le e^{-2M}$ and $a\ge e^{-M/2}$, gives $\tau h\ge ce^{M/3}w_v(a'-b)^2$. Because $w$ commutes with $B_f$,
$
 \operatorname{Tr}\!\left(w(A_{\rm lo}-B_f)^2\right)
 =\sum_{u,v}w_v|\langle u,v\rangle|^2(a'_u-b_v)^2
 \le C e^{-M/3}\tau H .
$
The second estimate in (7) gives $g\mathcal Q(A_{\rm lo}-B_f)\le Cg\mathcal L^2 e^{-M/3}\tau H$. These estimates combine by Cauchy–Schwarz across the finitely many far/core blocks. Since $g\mathcal L^2$ is bounded, choose fixed $M$ large, then $g$ small; this makes $g\mathcal Q(D_d)\le\epsilon\tau H$ for any prescribed $\epsilon>0$.

For $\Lambda_0<\pi^{3/2}$, the bound (5) gives $b\le b_*<1$ when $g$ is small in the relevant temperature range. Use
$
 \mathcal Q(D_o+D_d)\le(1+\eta)\mathcal Q(D_o)+(1+\eta^{-1})\mathcal Q(D_d)
$
with $(1+\eta)b_*<1$, and then the small bound on $D_d$. The result is $\mathcal F(\Gamma)-\mathcal F(B)\ge c_{\Lambda_0}\tau H\ge0$ in the thermodynamic comparison. Temperatures not tending to zero with $g$ and, more generally, those above the stated Gontier–Hainzl–Lewin bound are already covered by [3]. We have not replaced a finite-amplitude comparison with a Hessian test.

## Periodic implementation
Here are the limit details for these two bounds. Keep $g,\tau$ fixed first. The homogeneous periodic symbols can be interpolated on momentum cubes, preserving density and entropy exactly. For bounded kinetic density the kinetic discrepancy is $o(1)$ by the uniform grid displacement and Cauchy–Schwarz. Bounded kinetic suffices for homogeneous minimizing sequences: exchange is bounded at fixed density by the occupation cap and the local integrability of the Coulomb multiplier, and the ideal grand canonical bound controls the entropy by a fixed fraction of kinetic plus a constant. In exchange, cut out transfers $|p-p'|<\epsilon$; their grid row integral is $O(\epsilon)$ uniformly as mesh tends to zero. Away from the cutoff the smooth kernel and fixed total masses control interpolation. This proves the homogeneous liminf. Sampling $B$ gives the upper bound, since it is continuous and has Gaussian tails at fixed temperature. One may correct the $o(\ell^3)$ trace discrepancy on a bounded region of strictly fractional occupation, keeping energy and entropy density errors $o(1)$.

For the strict trial, approximate the transfer by a grid vector and the cap by grid blocks. At fixed $g,\tau$ its boundaries are null and the rotation strengths bounded. Distinct momentum-spin pairs remain disjoint in the grid construction. The same integrable-kernel cutoff controls the exchange error, and the trace adjustment can be made in the homogeneous occupations before rotation; it does not introduce a nonconstant charge density. Thus the strict continuum gap gives a strict periodic trial limsup.

For the lower bound use the sampled $B$ as reference. Its Fock convolution converges uniformly by the near-diagonal $O(\epsilon)$ bound, continuity away from the cutoff, and the mass/occupation tail bound. Its reference trace may differ by $o(\ell^3)$ before the adjustment; the chemical term then changes the energy density by $o(1)$. Because the Fock symbol error multiplies a trace-norm density bounded by $\rho_\Gamma+\rho_B$, this replacement is uniform in the competitors. Use the continuum $\xi$ and exact sampled Fermi occupations in the entropy identity. All row bounds in (7) and on the core hold uniformly once the mesh is smaller than the fixed thermal width, by the same near-diagonal cube bound and layer estimates. For the sharper opposite-sign estimate, at fixed $g,\tau$ remove a small diagonal neighborhood by the uniform row bound and $m\le1/(4\tau)$; truncate large momenta using reciprocal kinetic decay in the channel, with tail-to-main terms controlled by positivity. For bounded transfers, the remaining cutoff kernels are bounded on compact sets. Reciprocal-grid cube approximations converge in Hilbert–Schmidt norm uniformly in the transfer: outside the sign boundaries this is uniform continuity, and a vanishing strip around each translated Fermi sphere has uniformly vanishing volume. For large transfers the bounded-away estimate already gives a uniform $O(g)$ norm. Thus the strict margin below one holds in large cells with $o(1)$ error in the norm. To use an exchange Cauchy–Schwarz inequality on a periodic cell, add $O(\ell^{-1})$ to the position-space Coulomb Green function to make it nonnegative, using its scaling from the unit cell and bounded negative part. On matrices in the comparison this changes exchange density by $o(1)$, since the Hilbert–Schmidt squared trace density is bounded by the trace density for particle contractions (and by the corresponding reference or weighted entropy bounds for the hole differences). It can equivalently be kept as the vanishing zero-transfer term in the channel estimates. The direct physical term remains the nonnegative mean-zero form. These bounds prove thermodynamic liminf relative to the homogeneous minimum for every admissible competitor sequence, including those not close to $B$. They complete the theorem.

## References

1. [Delyon, Bernu, Baguet and Holzmann, Upper bounds of spin-density wave energies in the homogeneous electron gas](https://doi.org/10.1103/PhysRevB.92.235124).
2. [Frank, Hainzl, Seiringer and Solovej, Microscopic derivation of Ginzburg–Landau theory](https://arxiv.org/abs/1102.4001).
3. [Gontier, Hainzl and Lewin, Lower bound on the Hartree–Fock energy of the electron gas](https://arxiv.org/abs/1811.12461v2).
4. [Gontier and Lewin, Spin symmetry breaking in the translation-invariant Hartree–Fock electron gas](https://arxiv.org/abs/1812.07679v3).
5. [Overhauser, Spin density waves in an electron gas](https://doi.org/10.1103/PhysRev.128.1437).
