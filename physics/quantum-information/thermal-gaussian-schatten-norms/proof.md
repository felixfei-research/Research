# Sharp Schatten norms and extremizers for products of phase-insensitive bosonic Gaussian channels

**Felix Dongting Fei**  
December 17, 2026

**Concurrent work.** [Yonglong Li, arXiv:2612.28990v1](https://arxiv.org/abs/2612.28990v1), Theorem 2, implies the ordinary identical-channel norm formula by setting the environment exponent to one and freezing its input at the vacuum, with output displacement noise as appropriate. His Corollary 3 treats positive maximizing triples under positive noise and interior orders. The additional scope investigated here is arbitrary heterogeneous gains/noises and classification of general operator extremizers, including identity spectators; this is not a claim of priority for identical-channel norms or coupled phase-sensitive channels. The original PDF was publicly available by December 18, 2026, 00:39:57 UTC ([fixed version](https://github.com/felixfei-research/Research/blob/735eca52d3fca7bf2aca922e17e0525fa29aa1f5/physics/quantum-information/thermal-gaussian-schatten-norms/proof.pdf)); Li’s submission date is December 17, and the exact public release hour is not verified. The remaining heterogeneous/equality scope requires independent mathematical review before further release.

**Abstract.** For finite products of one-mode phase-insensitive bosonic Gaussian channels with positive finite gains and finite noise, the ordinary Schatten norm from \(p\) to \(q\), for \(1<p<q<\infty\), is the product of the one-mode thermal maxima. The channels may differ by mode, and the inputs may be correlated, non-Gaussian, or nonpositive. For nonidentity active modes, all nonzero extremizers are scalar multiples of displaced product thermals; with a noiseless spectator the additional factor is an arbitrary rank-one dyad. The proof combines a joint Gaussian relative-entropy comparison with weak quantum taps and a common exponent path; equality uses a monitored remainder. Separate statements treat the increasing-exponent boundaries, equal exponents and zero-gain replacers.

Part I proves the norm theorem and states the exact Gao–Adesso relative-entropy input. Part II proves the equality theorem using Part I and the scalar transport and monitored remainder established in Part III. Part III includes the monitored calculation and its application to two special sectors; its Hilbert-input anchor is not used in the general norm or equality proofs of Parts I and II. Equation and section numbers are local to each part unless another part is named.

## Part I: Thermal taps and Schatten norms of products of phase-insensitive bosonic Gaussian channels

### 1. Statement

Use natural logarithms. A mode has annihilator \(a\), number operator \(N\), thermal state \(\tau_x=(1-x)x^N\), \(0\le x<1\), and mean occupation \(n_x=x/(1-x)\). Write \(\omega_n=\tau_{n/(1+n)}\). Set
\[
 g(n)=(1+n)\log(1+n)-n\log n,\qquad
 G_p(n)=\|\omega_n\|_p=\big((1+n)^p-n^p\big)^{-1/p},
 \qquad G_\infty(n)=(1+n)^{-1}.
\]
Let \(E_\ell\) denote quantum-limited loss of transmissivity \(\ell\), and \(A_k\) the quantum-limited amplifier of power gain \(k\). For \(0<\ell\le1,\ 1\le k<\infty\), write
\[
 \Phi=A_k E_\ell,\qquad \Phi(\omega_n)=\omega_{hn+e},\quad
 h=k\ell,\quad e=k-1 .
\]
This is precisely the centered one-mode phase-insensitive covariant channel with gain \(h>0\) and vacuum output mean \(e\ge\max(0,h-1)\). In the Weyl convention with vacuum characteristic \(e^{-|z|^2/2}\), the adjoint has multiplier \(\exp(-(2e+1-h)|z|^2/2)\) and argument \(\sqrt h\,z\). Thus a thermal attenuator of transmissivity \(h\le1\) and bath mean \(m\) has \(e=(1-h)m\), and a thermal amplifier of gain \(h\ge1\) has \(e=(h-1)(m+1)\). Also included are additive-noise channels at \(h=1\).

**Theorem 1.** For every positive finite mode count \(d\), every such list of channels, with unrestricted choices of the gains and noise in different modes, and every real \(1<p<q<\infty\),
\[
 \left\|\bigotimes_{j=1}^d\Phi_j\right\|_{p\to q}
 =\prod_{j=1}^d \max_{n\ge0}
       \frac{G_q(h_j n+e_j)}{G_p(n)} .
 \tag{1}
\]
The norm is the ordinary Schatten induced norm, first on nonzero trace-class operators, equivalently on the Schatten \(p\) completion. In particular, inputs may couple all the modes, need not be states or Gaussian, and have no energy constraint. An optimizing input is the product of the indicated thermal maximizers, also after arbitrary displacements and nonzero scalar multiplication. The proof constructs a finite maximizing mean on each mode. The classification of operators attaining equality is proved in Part II.

Conjecture V.4 of [1] asks for finite tensor powers of one and the same thermal attenuator or one and the same thermal amplifier. Formula (1) specializes to its increasing-exponent assertion here. Identical additive-noise channels and heterogeneous products go beyond that question. The boundary regimes are given in §7. The theorem does not concern arbitrary phase-sensitive channels or general Gaussian-preserving operations as in Remark V.6 there.

The external deep input is Proposition 2 of Gao–Adesso [2], concerning relative entropy for a Gaussian unitary followed by a partial trace. We specify below exactly how its assumptions are met. We do **not** invoke a same-side hypercontractivity assertion or an extension in the exponent of a Hilbert-space estimate. The proof uses weak beam-splitter taps with noisy quantum outputs; both the amplifier and its complementary output are needed. A positive Mellin average of their joint entropy variations yields a logarithmic Sobolev inequality with an independently selectable power on every mode. This freedom will allow channels of different kinds, temperatures and gains to be integrated along one common exponent path.

### 2. A relative entropy comparison with vacuum auxiliaries

Use \(D(\rho\Vert\sigma)=\operatorname{Tr}\rho(\log\rho-\log\sigma)\). For a faithful centered Gaussian reference choose \(H_\sigma\) so that \(\sigma\) is proportional to \(e^{-H_\sigma}\) and its ground energy is zero. Constants in such quadratic Hamiltonians are immaterial to comparisons of real quadratic coefficient matrices.

**External theorem [2, Proposition 2, (23)–(24)].** For a Gaussian unitary on the entire input followed by partial trace, denoted \(\mathcal U\), let \(\sigma,\ \tau=\mathcal U(\sigma)\) be faithful centered Gaussian states. If \(\lambda>0\) and the real coefficient matrix in symmetric ordering of \(\lambda H_\sigma-\mathcal U^\dagger H_\tau\) is positive definite, then
\[
 D(\mathcal U(\rho)\Vert\tau)\le \lambda D(\rho\Vert\sigma)
\]
for every finite-energy joint input. This statement from the November 2026 preprint is the only specialized Gaussian optimization theorem needed in the proof.

We record the consequence used here. Let \(\Psi(\rho)=\mathcal U(\rho\otimes |0\rangle\langle0|^{\otimes m})\), where the unitary has no displacement. Fix a faithful thermal product \(\sigma=\bigotimes_j\tau_{x_j}\), \(0<x_j<1\), \(L_j=-\log x_j\), and suppose \(\tau=\Psi(\sigma)\) is faithful. Suppose also
\[
 \Psi^\dagger H_\tau=\text{constant}+\sum_j b_j N_j .
\]
Then with \(\chi=\max_j b_j/L_j>0\),
\[
 D(\Psi(\rho)\Vert\tau)\le\chi D(\rho\Vert\sigma).
 \tag{2}
\]
To prove it, replace each auxiliary vacuum by \(\tau_\epsilon\), \(0<\epsilon<1\), in both the tested and reference inputs. Denote the output reference by \(\tau^\epsilon\). It is faithful, since the joint state is faithful before and after the unitary and partial trace preserves faithfulness. The output covariance converges to that of \(\tau\); the real coefficient matrix of \(H_{\tau^\epsilon}\) converges to that of \(H_\tau\). For example, diagonalize the covariance by Williamson's construction: after a positive square root and an orthogonal skew-matrix reduction, the diagonal occupations stay bounded above and away from zero, and their inverse temperatures are \(\log(1+1/n)\). Orthogonal diagonalizers have convergent subsequences, and equal limiting symplectic eigenvalues have equal temperatures, so all subsequences give the same quadratic coefficients. Equivalently this is continuity of the quadratic Gibbs matrix at a faithful Gaussian covariance.

For every fixed \(\lambda>\chi\), the signal principal block of the full quadratic difference in [2] converges to the strictly positive block with number coefficients \(\lambda L_j-b_j\). Taking the auxiliary vacuum expectation leaves that block unchanged, affecting only constants. The off-diagonal blocks are bounded, and the auxiliary diagonal block grows as \(\lambda(-\log\epsilon)\) times a fixed positive matrix plus a bounded matrix. The Schur complement is positive for \(\epsilon\) sufficiently small. Apply the external theorem; the auxiliary input relative entropy is zero. The tested and reference outputs converge in trace norm by contraction, so lower semicontinuity of relative entropy and then \(\lambda\downarrow\chi\) prove (2). There is no assertion that a vacuum input is faithful, or that [2] originally allowed a fixed pure bath in its input hypothesis.

For a product of one-signal-mode channels with the corresponding product reference, \(H_\tau\) is a sum. We will have the required diagonal quadratic pullback by phase covariance, with the auxiliary output allowed to rotate in the opposite direction. Put
\[
 H_j(n)=S(\Psi_j(\omega_n)),\qquad S=-\operatorname{Tr}\rho\log\rho.
\]
For the reference mean \(n_j=n_{x_j}\) one has \(b_j=H_j'(n_j)\): the derivative of entropy at a faithful Gaussian reference is the derivative of its reference-Hamiltonian expectation. This can also be read without differentiating operator logarithms: \(H_j(n)\le H_j(n_j)+b_j(n-n_j)\) by positivity of relative entropy to that fixed reference, and the smooth scalar entropy function is tangent at \(n_j\). Therefore (2) says precisely
\[
 S(\Psi(\rho))-\sum_j H_j(n_j)\ \ge\
 \chi\left(S(\rho)-\sum_j g(n_j)\right)
       +\sum_j (b_j-\chi L_j)(E_j-n_j),
 \qquad E_j=\operatorname{Tr}\rho N_j .
 \tag{3}
\]

### 3. A pair of weak quantum taps

For \(w>0\), \(w\ne1\), define
\[
 F_w(t)=\frac{w t\log(t/w)}{t-w},\quad F_w(0)=0,\quad F_w(w)=w .
 \tag{4}
\]
It is strictly concave and increasing: one has
\[
 F_w(t)=\int_0^\infty \frac{w}{s+w}\frac{t}{s+t}\,ds .
\]
For \(0<x<1\) let
\[
 f_w(x)=\frac{F_w(x)-x F_w(1)}{1-x},
 \qquad c_w(x)=\frac{F_w(x)+(1-x)F_w'(x)-F_w(1)}{-\log x}>0 .
 \tag{5}
\]
Thus \(d f_w(n/(1+n))/dn=L c_w(x)\) at \(x=n/(1+n)\).

Tap off power fraction \(\delta\) of the signal into a vacuum via a beam splitter, retaining the main output and sending the tapped mode through a two-mode squeezer with a fresh vacuum. The joint output of interest is the main output and **one** squeezer output; the other is traced out. For \(0<w<1\) retain the amplified signal of the squeezer with parameter \(v=w\); for \(w>1\) retain its complementary (idler) output with \(v=1/w\). The squeezer has gain \(1/(1-v)\). On a number state with vacuum auxiliary it has the isometry
\[
 |m\rangle\mapsto
 (1-v)^{(m+1)/2}\sum_{l\ge0}
          \sqrt{\binom{m+l}{l}}\ v^{l/2}|m+l,l\rangle .
 \tag{6}
\]
This is the usual quantum-limited amplifier dilation [3]; phases may be chosen as here. At zero tap the second retained mode is \(\tau_v\), with mean \(m_v=v/(1-v)\). For input phase rotation the main mode and the amplified mode rotate together, the idler oppositely. Since the reference output is invariant under this rotation and the channel is centered, the pulled-back quadratic Hamiltonian is a constant plus \(b_j N_j\) as required above. At any fixed positive reference mean the output reference is faithful for all sufficiently small taps by continuity of its two thermal eigen-occupations from \(n,m_v>0\).

#### 3.1 The thermal entropy derivative

For thermal input \(\omega_n\), denote the joint output entropy by \(H_{w,\delta}(n)\). We have, with the expansion also differentiable in \(n\) in a neighborhood of any fixed \(n>0\),
\[
 H_{w,\delta}(n)=g(n)+g(m_v)-\delta f_w(x)+O(\delta^2),
 \quad x=n/(1+n).
 \tag{7}
\]
Here are the details. For the amplified tap put \(k=1/(1-w)\), \(m=m_v=k-1\). The two output modes are gauge invariant with occupation matrix
\[
 \begin{pmatrix}
 (1-\delta)n & \sqrt{k\delta(1-\delta)}\,n\\
 \sqrt{k\delta(1-\delta)}\,n & m+k\delta n
 \end{pmatrix}.
\]
These entries follow by mixing the thermal signal with vacuum, then sending the tap annihilator \(b\) to \(\sqrt{k}\,b+\sqrt{k-1}\,c^\dagger\) with \(c\) in vacuum. A passive rotation diagonalizes the matrix; the entropy is the sum of \(g\) of the eigenvalues. Its first derivative is
\[
 -nL+k n L_v+k n^2\frac{L-L_v}{n-m},
 \qquad L=\log(1+1/n),\quad L_v=-\log v .
\]
The quotient takes its continuous value when \(n=m\). For the complementary tap \(m=1/(w-1)\), the retained annihilator from the squeezer is \(\sqrt{1+m}\,c+\sqrt m\,b^\dagger\); the occupations are \(A=(1-\delta)n,\ B=m+m\delta n\), and the anomalous correlation is \(C=\sqrt{m\delta(1-\delta)}\,n\). A two-mode squeeze gives thermal occupations
\[
 \frac{\sqrt{(1+A+B)^2-4C^2}-1\ \pm(A-B)}{2}.
\]
The derivative is now \(-nL+m n L_v-m n^2(L+L_v)/(1+n+m)\). In either case the expression is \(nF_w(1)-(1+n)F_w(x)\), proving (7). The complementary formula is analytic locally. In the first case the sum of \(g\) over the eigenvalues is analytic in the matrix entries near a positive matrix even at degeneracy, and is even in the off-diagonal entry, which proves the differentiable expansion there as well.

#### 3.2 A one-sided derivative for general inputs

Consider any positive finite \(d\), any \(w_j>0,\ w_j\ne1\), and rates \(r_j>0\); apply these taps independently with fractions \(\delta_j=h r_j\) to a joint signal state \(\rho\), retaining the full joint output \(\sigma_h\). For now let \(\rho\) be faithful on the total-number sector \(\le M\), zero off it. Write \(\lambda_i\) for its eigenvalues on that sector. The annihilators map it into itself. Define
\[
 T_{w,j}(\rho)=\sum_{i,k}\lambda_i
             F_w(\lambda_k/\lambda_i)|(a_j)_{ik}|^2.
\]
The sign needed below is
\[
 \limsup_{h\downarrow0}\frac{S(\sigma_h)-S(\sigma_0)}h
 \ \le\ \sum_j r_j \big[F_{w_j}(1)E_j-T_{w_j,j}(\rho)\big].
 \tag{8}
\]
In particular there is no two-sided differentiability assumption on entropy in infinite dimension.

The main retained modes stay in that finite sector, and \(\sigma_0=\rho\otimes\bigotimes_j\tau_{v_j}\) is faithful on the sector times the entire auxiliary output. On this space
\[
 S(\sigma_h)-S(\sigma_0)=
 -\operatorname{Tr}(\sigma_h-\sigma_0)\log\sigma_0
             -D(\sigma_h\Vert\sigma_0).
 \tag{9}
\]
These terms are finite: on the finite sector the input logarithm is bounded, and the auxiliary logarithms grow linearly in number with finite expected numbers. The first term has derivative
\[
 \sum_{j,i,k}r_j\lambda_i |(a_j)_{ik}|^2
       [t\log t+\beta_{w_j}t],\qquad
 t=\lambda_k/\lambda_i,\qquad \beta_w=\frac{\log w}{w-1}.
 \tag{10}
\]
Indeed the main marginal has the ordinary loss generator
\(a_j\rho a_j^\dagger-\{N_j,\rho\}/2\), and the auxiliary mean increases by \(\delta E_j/(1-v)\) or \(\delta m_v E_j\) respectively. Multiplication by \(L_v\) gives exactly \(\beta_w\) in both cases.

To bound the second term from below, the finite signal beam-splitter expansion (one leaked photon has coefficient \(\sqrt\delta\,a_j\) to first order in \(\sqrt\delta\)) gives in trace norm
\[
 \sigma_h=\sigma_0+\sqrt h\,B+O(h),\qquad
 B=\sum_j\sqrt{r_j}
       [a_j\rho\otimes C_j\otimes\tau_{-j}+\mathrm{adjoint}],
\]
where \(\tau_{-j}\) is the product of the other auxiliary outputs. With \(b\) the retained auxiliary annihilator, applying (6) to \(|1\rangle\langle0|\) gives
\[
 C_j=\begin{cases}
 \sqrt{1-v}\ b^\dagger\tau_v,&w<1,\\
 \sqrt{v(1-v)}\ \tau_v b,&w>1 .
 \end{cases}
 \tag{11}
\]
The trace-norm expansion is unaffected by the subsequent fixed channels, which are trace-norm bounded.

In a product eigenbasis with eigenvalues \(p_l\) of \(\sigma_0\),
\[
 \liminf_{h\downarrow0} h^{-1}D(\sigma_h\Vert\sigma_0)
 \ \ge\ \frac12\sum_{l,k}|B_{lk}|^2
                \frac{\log p_l-\log p_k}{p_l-p_k}.
 \tag{12}
\]
To verify (12), use relative entropy against the normalized Gibbs perturbation \(\exp(\log\sigma_0+\sqrt h Z)\) for finite eigenblock Hermitian \(Z\) with zero diagonal. Its log partition function has quadratic coefficient \(\frac12\sum_{l,k}|Z_{lk}|^2(p_l-p_k)/(\log p_l-\log p_k)\), by ordinary finite-block exponential differentiation. Optimize the resulting bound \(\operatorname{Tr}BZ\) minus this quadratic coefficient on the block and exhaust the basis; \(B\) has zero diagonal by (11). All divided differences include the diagonal limits.

The distinct auxiliary-mode changes in (11) give disjoint entries; the adjoint entries account for the factor \(1/2\). For the upper alternative of (11), a transition has output-reference weights \(\lambda_i v\mu_l,\lambda_k\mu_l\), ignoring the other auxiliary modes whose probabilities sum to one; \(\mu_l=(1-v)v^l\). The squared auxiliary amplitude is \((1-v)(l+1)\mu_l^2\). The lower alternative has weights \(\lambda_i\mu_l,\lambda_k v\mu_l\) and squared auxiliary amplitude \(v(1-v)(l+1)\mu_l^2\). Using \((1-v)\sum_l(l+1)\mu_l=1\), the sum in (12) becomes
\[
 \sum_{j,i,k} r_j\lambda_i |(a_j)_{ik}|^2
              t^2\frac{\log(t/w_j)}{t-w_j}.
\]
For the complementary tap the identity used here is \(v\log(vt)/(vt-1)=\log(t/w)/(t-w)\). Subtracting from (10) gives (8), since
\[
 t\log t+\beta_w t-t^2\frac{\log(t/w)}{t-w}
   =tF_w(1)-F_w(t).
\]

### 4. Positive averaging and a multimode logarithmic Sobolev inequality

Choose \(0<x_j<1\) independently, \(n_j=x_j/(1-x_j)\), and take
\(r_j=1/c_{w_j}(x_j)\) in (8). By (7) and (5),
\[
 b_j/L_j=H'_{w_j,h r_j}(n_j)/L_j=1-h+O(h^2).
\]
Hence \(\chi=1-h+O(h^2)>0\), and the final sum in (3) is \(O_\rho(h^2)\). At zero tap \(S(\sigma_0)=S(\rho)+\sum_j g(m_{v_j})\). Consequently (3) gives
\[
 \liminf_{h\downarrow0}\frac{S(\sigma_h)-S(\sigma_0)}h
 \ \ge\ -\sum_j r_j f_{w_j}(x_j)-S(\rho)+\sum_j g(n_j).
\]
Comparison with (8) yields, for all such lists of temperatures and tap types,
\[
 \sum_j \frac{T_{w_j,j}(\rho)-F_{w_j}(1)E_j-f_{w_j}(x_j)}
                 {c_{w_j}(x_j)}
 \ \le\ S(\rho)-\sum_j g(n_j).
 \tag{13}
\]
All small-tap limits so far are at **fixed** \(w_j\), not uniform as \(w_j\) approaches one.

For any \(0<\alpha<1\), substitution \(w=t u\) in (4) gives the positive integral
\[
 \frac1{C_\alpha}\int_0^\infty w^{\alpha-2} F_w(t)\,dw=t^\alpha,
 \qquad C_\alpha=\int_0^\infty \frac{u^{\alpha-1}\log u}{u-1}\,du
              \in(0,\infty).
 \tag{14}
\]
This includes \(t=0\); the point \(w=1\) in the integral is immaterial. Differentiation at \(t>0\) is valid by concavity, \(0\le F_w'(t)\le F_w(t)/t\), and the majorant obtained by evaluating \(F_w\) at an upper endpoint on each compact positive interval. Thus (14) applies linearly to (5), with the power counterparts
\[
 f_{\alpha,x}=\frac{x^\alpha-x}{1-x},\qquad
 c_{\alpha,x}=\frac{\alpha x^{\alpha-1}+(1-\alpha)x^\alpha-1}{-\log x}>0 .
\]
We distinguish these two-subscript power quantities from the tap functions \(f_w(x),c_w(x)\). For each mode choose its own \(0<\alpha_j<1\). The measure
\[
 d\nu_{\alpha,x}(w)=
 \frac{w^{\alpha-2}c_w(x)}{C_\alpha c_{\alpha,x}}\,dw
\]
is a probability measure. Average (13) against the **product** of these measures; the factor \(c_w(x)\) cancels inside each summand. Every integral exists absolutely by (14), since the sector has finite dimension. Writing
\[
 T_{\alpha,j}^{\rm pow}(\rho)=
 \|\rho^{(1-\alpha)/2}a_j\rho^{\alpha/2}\|_2^2
 =\operatorname{Tr}(a_j\rho^\alpha a_j^\dagger\rho^{1-\alpha}),
\]
we obtain
\[
 \boxed{\displaystyle
 \Delta_{\boldsymbol\alpha,\boldsymbol x}(\rho):=
 S(\rho)-\sum_j g(n_j)
 -\sum_j\frac{T^{\rm pow}_{\alpha_j,j}(\rho)-E_j-f_{\alpha_j,x_j}}
                     {c_{\alpha_j,x_j}}\ \ge\ 0 .}
 \tag{15}
\]
No independence assumption on the signal state was made. Each \(\boldsymbol\alpha\) can contain powers on both sides of \(1/2\). For \(d=1\) this is the inequality of [3, Theorem 3.1, (3.1)–(3.3)] in variables \(z=x^\alpha,\ \mu(z,\alpha)=-c_{\alpha,x}\). For the product of the reference thermals, \(T^{\rm pow}_{\alpha_j,j}=x_j^{\alpha_j}/(1-x_j)\), so (15) is sharp.

#### 4.1 Removing the sector and faithfulness hypotheses

First approximate a singular state on the finite sector by mixing with its normalized identity, and use finite-dimensional continuity in (15). For a finite-energy state on the full Fock space let \(P_M\) be the total-number projection through \(M\), and \(\rho_M=P_M\rho P_M/\operatorname{Tr}(P_M\rho)\). These converge in trace norm with convergence of all \(E_j\). Their entropies converge: pinching at \(P_M\) increases entropy by between zero and the binary entropy of the tail probability \(\varepsilon_M\), by the two-outcome isometric record and the entropy triangle inequality. The pinched entropy is the binary entropy plus the two weighted conditional entropies. With \(E=\sum E_j\), the tail contributes at most \(\varepsilon_M d\,g(E/(d\varepsilon_M))\to0\), by the thermal entropy bound (or relative entropy to a common thermal product). Zero-probability terms are omitted.

For clarity, the form defining \(T^{\rm pow}\) at finite energy is the Hilbert–Schmidt limit with \(a_j\) replaced by \(a_j P_K\). For a bounded finite-rank \(B\), the scalar inequality \(\lambda_i^{1-\alpha}\lambda_k^\alpha\le(1-\alpha)\lambda_i+\alpha\lambda_k\) in an eigenbasis of \(\rho\) gives
\[
 \|\rho^{(1-\alpha)/2}B\rho^{\alpha/2}\|_2^2
 \le (1-\alpha)\operatorname{Tr}\rho BB^\dagger+
             \alpha\operatorname{Tr}\rho B^\dagger B.
\]
For \(B=a_j(P_{K'}-P_K),\ K'>K\), the right side is bounded by
\[
 (1-\alpha)\operatorname{Tr}\rho(N_j+1)(I-P_{K-1})
       +\alpha\operatorname{Tr}\rho N_j(I-P_K).
\]
It tends to zero uniformly also for the normalized compressions \(\rho_M\) with \(M\) sufficiently large, since these diagonal tails only acquire a bounded normalization factor. At fixed \(K\) the powers of the states converge in operator norm by continuous functional calculus, giving Hilbert–Schmidt convergence for the sandwich with \(a_j P_K\). Thus \(T^{\rm pow}_{\alpha,j}(\rho_M)\to T^{\rm pow}_{\alpha,j}(\rho)\). This proves (15) for every finite-energy joint state.

### 5. Fitting all the modes to a common exponent path

We give the scalar construction explicitly. It is a reparametrization of the moving-exponent method of [3, §4.1, especially (4.23)], not a new one-mode norm assertion. Set \(R_r=r^N,\ 0<r<1\). The thermal transformations are
\[
 E_\ell R_r=\frac{R_s}{1-(1-\ell)r},\quad
 s=\frac{\ell r}{1-(1-\ell)r};
 \qquad
 A_k R_r=k^{-1}R_s,\quad s=1-(1-r)/k.
 \tag{16}
\]
Use two functions for \(u>1\),
\[
 H_u^-(r)=\frac{r-r^u}{1-r},
 \qquad H_u^+(r)=\frac{r^{1-u}-1}{1-r}.
\]
At fixed \(u\), \(H_u^-\) increases strictly and \(H_u^+\) decreases strictly, by the strict convexity of \(r^u\) and \(r^{1-u}\) and their secant slopes to \(1\). Both increase strictly in \(u\).

For fixed \(1<u<v\), loss \(0<\ell<1\) has a unique \(r\in(0,1)\) for which \(H_u^-(r)=H_v^-(s)\), with \(s\) as in (16). Indeed the equation is
\[
 r^{u-1}=1-\ell+\ell s^{v-1}.
\]
The ratio of derivatives of the right and left sides is
\(\frac{v-1}{u-1}\ell^v r^{v-u}/[1-(1-\ell)r]^v\), strictly increasing from zero to \((v-1)/(u-1)>1\). Right minus left starts positive, has one minimum, and ends at zero with positive derivative. Thus the unique interior root is simple and continuous in the exponents. As the exponents coalesce at a value \(>1\), it tends to one: zero is excluded by \(r^{u-1}\ge1-\ell\), and an interior limit is impossible by strict monotonicity of \(H_u^-\) and \(s<r\).

For amplification \(k>1\) there is likewise a unique \(r\in(0,1)\) solving \(H_u^+(r)=H_v^+(s)\) with \(s\) given in (16). In fact, put \(R=s^{v-1},\ S=r^{u-1}\). The equality becomes \(S=R/[k-(k-1)R]\), and the relation between \(s,r\) is
\[
 R^{v'-1}=1-1/k+S^{u'-1}/k,\qquad u'=u/(u-1),\ v'=v/(v-1).
\]
These are exactly the preceding loss equations for \(1/k,\ v'\to u'\), in both directions. This also proves continuity and convergence to one as the exponents coalesce.

For a mode with both \(0<\ell<1\) and \(k>1\), select a switch \(u_*\in(p,q)\) at which the output base of the loss solution for \(p\to u_*\) equals the input base of the amplifier solution for \(u_*\to q\). Such a switch exists by continuity: as \(u_*\downarrow p\) the former tends to one and the latter to an interior value; as \(u_*\uparrow q\) the limits reverse. If only one component is nonidentity use the corresponding construction on the whole interval. Treat identity modes separately below.

Now run the common exponent \(u\) from \(p\) to \(q\), using a separate switch in each mode as needed. Within its current segment each mode advances by loss of transmissivity \(e^{-t_j}\) or amplification of gain \(e^{t_j}\), starting at \(t_j=0\) for that segment. Its thermal base \(s_j(u)\) is determined by holding \(H_u^-\) or \(H_u^+\) constant on that segment. By the monotonicities just proved the base stays between its endpoints, decreasing for loss and increasing for amplification. Formula (16) thus gives the corresponding time \(t_j(u)\), increasing to \(-\log\ell_j\) or \(\log k_j\). Put
\[
 x_j(u)=s_j(u)^u,\qquad
 \alpha_j(u)=
 \begin{cases}1/u&\text{loss},\\1-1/u&\text{amplification}.\end{cases}
\]
In both cases
\[
 \frac{dt_j}{du}=\frac{1}{u^2 c_{\alpha_j(u),x_j(u)}} .
 \tag{17}
\]
Indeed \(ds/dt=-s(1-s)\) for loss and \(1-s\) for amplification. Implicit differentiation of the corresponding constant \(H\) gives respectively
\[
 \frac{(-\log s)s^{u-1}}{1-u s^{u-1}+(u-1)s^u},
 \qquad
 \frac{(-\log s)s}{(u-1)-u s+s^u},
\]
which equal (17). Thus the evolution is continuous and piecewise smooth, with finitely many switch points. In particular the presence of a mode currently being amplified while a different mode is being attenuated poses no exponent restriction.

### 6. Integration and sharpness on the full operator space

First suppose that no mode is the identity. Denote the product evolution from §5 by \(\Theta_u\) (\(\Theta_p=I,\ \Theta_q=\bigotimes\Phi_j\)); completed segments remain applied. For \(X\ge0\) nonzero supported on a finite total-number sector, write
\[
 Y_u=\Theta_u X,\qquad \rho_u=Y_u^u/\operatorname{Tr}Y_u^u.
\]
Within a segment the time derivatives of the evolving operator are the mode generators
\[
 \mathcal L_j^-Y=a_jYa_j^\dagger-\tfrac12\{N_j,Y\},
 \qquad
 \mathcal L_j^+Y=a_j^\dagger Ya_j-\tfrac12\{N_j+1,Y\}.
\]
Here and in the next formulas unbounded factors are understood on the finite-number core and by summable extensions. To see the regularity, expand the finite input in matrix units. Loss maps each such unit \(|i\rangle\langle l|\) to a finite sum with coefficients
\[
 \sqrt{\binom i\nu\binom l\nu}\,(1-\ell)^\nu
             \ell^{(i+l)/2-\nu}
\]
at \(|i-\nu\rangle\langle l-\nu|\). Amplification, by (6), gives the coefficients
\[
 k^{-1-(i+l)/2}
 \sqrt{\binom{i+\nu}{\nu}\binom{l+\nu}{\nu}}\,
           (1-1/k)^\nu
\]
at \(|i+\nu\rangle\langle l+\nu|\), \(\nu\ge0\). On each closed time segment these coefficients and their first time derivatives have summable bounds even with arbitrary fixed polynomial number weights: the amplification tails are polynomial times geometric, also for the derivative at \(k=1\) interpreted one-sidedly. Differentiating the two series gives the displayed generators. Tensoring and taking the finite linear combination proves trace-norm continuity, piecewise continuous trace-norm differentiation, and finite energy. The same energy conclusion for \(\rho_u\) follows from \(Y_u^u\le\|Y_u\|_\infty^{u-1}Y_u\).

Using \(E_j(\rho)=\operatorname{Tr}\rho N_j\) and \(I_j=1\) for an amplifying segment and \(0\) otherwise, we get
\[
 \frac{d}{du}\log\|Y_u\|_u=
 -\frac{S(\rho_u)}{u^2}
 +\sum_j t_j'(u)
       \big[T^{\rm pow}_{\alpha_j,j}(\rho_u)-E_j(\rho_u)-I_j\big].
 \tag{18}
\]
Indeed at fixed \(u>1\) the trace-power derivative is \(u\operatorname{Tr}(Y_u^{u-1}Y'_u)\), using ordinary Schatten norm differentiation. At fixed \(Y\) the exponent derivative gives the entropy term. These partial derivatives are continuous along the path: the powers \(Y^{u-1}\) vary continuously in operator norm on bounded positive sets locally for \(u>1\), and the trace of \(Y^u\log Y\) is continuous here by \(\ell^1\) continuity of ordered eigenvalues under trace-norm convergence and the bound \(|t^u\log t|\le C t\) on bounded intervals uniformly for \(u\) in a compact subset of \((1,\infty)\). For loss the jump term is \(\operatorname{Tr}(Y^{u-1}a_j Ya_j^\dagger)/\operatorname{Tr}Y^u\), and for amplification it is \(\operatorname{Tr}(Y^{u-1}a_j^\dagger Ya_j)/\operatorname{Tr}Y^u\); these give precisely the powers \(1/u\) and \(1-1/u\), respectively, in (18). The identifications follow first with \(a_j P_K\) and its adjoint, then by §4.1 and the weighted series bounds above.

Take the thermal comparator \(X_*=\bigotimes_j R_{s_j(p)}\). By (16) its evolved operator is proportional to \(\bigotimes R_{s_j(u)}\), so its normalized \(u\)-power is the reference product in (15) with \(\boldsymbol x=\boldsymbol x(u)\). Formula (18) holds for it too by geometric summation (or direct differentiation of (16)). Subtract the two versions of (18) and apply (17):
\[
 \frac{d}{du}\log\frac{\|\Theta_u X\|_u}{\|\Theta_u X_*\|_u}
       =-\frac{\Delta_{\boldsymbol\alpha(u),\boldsymbol x(u)}
                           (\rho_u)}{u^2}\ \le\ 0 .
 \tag{19}
\]
Integrating on the finitely many segments proves
\[
 \frac{\|\Theta_q X\|_q}{\|X\|_p}
 \le \frac{\|\Theta_q X_*\|_q}{\|X_*\|_p}.
 \tag{20}
\]

For arbitrary finite-sector \(X\) use complete positivity on
\(\left(\begin{smallmatrix}|X^\dagger|&X\\ X^\dagger&|X|\end{smallmatrix}\right)\ge0\). By positive block factorization the output off-diagonal block equals \(\Theta_q(|X^\dagger|)^{1/2}U\Theta_q(|X|)^{1/2}\) for a contraction \(U\). Schatten Hölder and the positive bound prove (20). Finite-sector operators are dense in Schatten \(p\); the bound gives the continuous extension and agrees on trace class with the physical channel by trace-norm approximation. There is no energy or trace condition on the completed \(p\)-space. Since \(X_*\) itself is trace class, (20) is sharp. Varying any single product thermal input factor shows that its selected base attains the corresponding scalar maximum in (1). Weyl displacement covariance shifts output displacements by \(\sqrt{h_j}\) and preserves both norms.

If some modes are identities, replace those modes by \(E_\ell\) with \(\ell\uparrow1\). Their individual \(p\to q\) norms lie between 1 (vacuum) and \(\ell^{1/p-1}\) by Schatten inclusion and the equal-exponent bound in §7. At each finite-sector input the outputs converge in trace norm by the finite loss expansion, leaving any other channels fixed. Taking limits and using density proves (1) also with identities, for which the thermal maximum is 1 at zero mean.

### 7. Boundaries and exceptional gains

We include the boundaries to specify the meaning of the thermal supremum in [1, (57)]. Take all gains positive first.

* At \(1\le p=q\le\infty\) the norm is \(\prod_j h_j^{1/p-1}\), as in [4]. Indeed each positive-gain map has \(\Phi^\dagger=h^{-1}A_{1/\ell}E_{1/k}\) by the matrix units above, so \(\Phi(I)=h^{-1}I\) in its normal extension. Interpolate the trace and operator norm bounds. The matching lower bound follows on thermal products as the means tend to infinity by \(G_p(n)\sim p^{-1/p} n^{1/p-1}\) at finite \(p\), and the explicit \(G_\infty\). For \(p>q\ge1\) the norm is infinite by the same test.
* At \(p=1<q<\infty\), take \(p\downarrow1\) in (1) for finite-sector inputs. The maxima converge to their values at \(p=1\): uniformly for \(1\le p\le p_0<q\), \(G_p(n)^{-1}\le p^{1/p}(1+n)^{1-1/p}\) and \(G_q(hn+e)\le C(1+n)^{-1+1/q}\). Thus the tails are uniformly negligible and convergence on compact intervals suffices. The maximizing thermal input at \(p=1\) is vacuum. Density and then \(q\uparrow\infty\) give \(\|\bigotimes\Phi_j\|_{1\to q}=\prod_j G_q(e_j)\) for every \(1<q\le\infty\).
* For \(1<p<q=\infty\), Schatten duality and the adjoint formula give \(\prod_j h_j^{-1}G_{p'}(1/\ell_j-1)\). A maximizing input is proportional to the \((p'-1)\)-power of the adjoint image of the product vacuum projector, by duality. This again gives the product of thermal maxima.
* If \(h_j=0\) is admitted, that mode is a replacer \(X\mapsto\operatorname{Tr}(X)\,\omega_{e_j}\). At \(p=1\) take the partial trace over all replacer inputs, a trace-norm contraction, then tensor the prescribed thermal outputs. At \(p>1\) the norm is infinite already on thermal products with the mean of one such input tending to infinity. Thus the thermal **supremum** equality remains true; a finite maximum in the \(p<q\) regime with \(p>1\) requires exclusion of zero gain. In particular, the finite-value comments of [1, Remark V.5] for \(1<p\le q\) require this exception at transmissivity zero; it does not invalidate the thermal supremum formula (57).

For identical channels every finite maximum or limiting supremum just obtained may be tested with the same mean on each input, as required in (57).

### 8. Attribution and scope

[1] G. De Palma, D. Trevisan, V. Giovannetti, L. Ambrosio, *Gaussian optimizers for entropic inequalities in quantum information*, [arXiv:1803.02360, Conjecture V.4, (57), Remark V.6](https://arxiv.org/html/1803.02360).

[2] Y. Gao and G. Adesso, *Entanglement cost and classical capacity of multimode Gaussian states and channels*, [arXiv:2611.22915v1, Proposition 2, (23)–(24), Appendix C](https://arxiv.org/html/2611.22915v1). The joint relative-entropy theorem is an explicit dependency, not proved here. Related entropy methods include OpenAI, [*The entropy photon-number inequality*](https://github.com/openai/math/blob/main/preprints/The-entropy-photon-number-inequality-September-24-2026/paper.pdf), 24 September 2026. That photon-number inequality is at the von Neumann entropy level, not an ordinary Schatten norm theorem.

[3] G. De Palma, D. Trevisan, V. Giovannetti, *The one-mode quantum-limited Gaussian attenuator and amplifier have Gaussian maximizers*, Ann. Henri Poincaré 19 (2018), [arXiv:1610.09967v2](https://arxiv.org/pdf/1610.09967v2). The single-mode inequality, exponent method, adjoints and elementary channel formulas are antecedents, not the new contribution. In particular [3, Proposition 6.1, (6.1)] gives the one-mode loss-then-amplification factorization upper bound, with equality conjectured just after its proof.

[4] R. L. Frank and E. H. Lieb, *Norms of quantum Gaussian multi-mode channels*, [arXiv:1704.08720](https://arxiv.org/abs/1704.08720). The cases \(p=1,\ p=q\), and the divergence by a thermal test for \(p>q\), are not novelty claims.

[5] Y. Gao and G. Adesso, *Gaussian Is All You Need: Rényi Optimizers and Optical Channel Simulation*, [arXiv:2611.33955v1, Supplemental Material SI, (S20), Theorem S3](https://arxiv.org/html/2611.33955v1). This is distinct from [2]. Its Hilbert-input Gaussian tensor result gives a \(2\to q\) route by vectorization (and the \(q=2\) counterpart by duality); the \(1\to q\) result and these anchors do not by themselves give arbitrary same-side exponents. Part I does not use this result; Part III uses it only at its Hilbert-input anchor. Likewise a factorization through 2 only covers \(p\le2\le q\) in the increasing-exponent problem; restrictions to entanglement-breaking channels or product inputs would not give (1).

Other related results include S. Beigi and S. Rahimi-Keshari, [*A meta logarithmic-Sobolev inequality for phase-covariant Gaussian channels*, arXiv:2311.09572](https://arxiv.org/abs/2311.09572); J. Wu, [*Sharp Logarithmic Sobolev Inequalities for q-Araki-Woods Ornstein-Uhlenbeck Semigroups*, arXiv:2610.33686v1](https://arxiv.org/html/2610.33686v1); S. Beigi and H. Mehrabi, [*From Qubit Tensorization to Gaussian Optimizers in Bosonic Systems*, arXiv:2610.28902v1](https://arxiv.org/html/2610.28902v1); H. Qiu and X. Xiong, [*Quantum sharp Young inequality*, arXiv:2612.16469v1](https://arxiv.org/html/2612.16469v1). Weighted semigroup estimates, conditional entropy bounds and the sharp beam-splitter Young relation \(1/p+1/q=1+1/r\) for two varying inputs are distinguished here from the ordinary Schatten norm with a fixed bath.

The argument specific to this manuscript is the pair of quantum tap outputs, their positive averaging with synchronized entropy rates (13)–(15), and the resulting integration with independently mixed loss and amplification. In particular it handles both \(1<p<q<2\) and \(2<p<q<\infty\) without appealing to a separate monitored-loss proof. The argument does not extend to the general Gaussian-preserving maps in Remark V.6.

## Part II: Equality in the Gaussian product norm, including noiseless spectators

### 1. Formulation and dependencies

This part uses the norm and logarithmic Sobolev bounds in Part I and the scalar transport and monitored remainder in Part III, Sections 2 and 4. It does not use the Hilbert-input estimate in Part III. Section 6 below uses a majorization theorem for the boundary. All norms are ordinary unweighted Schatten norms.

Write \(\mathcal F\) for the Fock space of \(d<\infty\) active modes. Each active channel
\[
 \Phi_j=A_{k_j}E_{\ell_j},\qquad
 0<\ell_j\le1,\quad 1\le k_j<\infty,\quad
 (\ell_j,k_j)\ne(1,1),\quad h_j=k_j\ell_j,\quad e_j=k_j-1
\]
is nonidentity with positive gain. Let \(\Phi=\bigotimes_j\Phi_j\). On a nonzero separable spectator Hilbert space \(\mathcal H\) we apply the identity channel. This includes any collection of identity modes; \(\mathcal H=\mathbb C\) means none. Set
\[
 \Lambda=\Phi\otimes\mathrm{id}_{\mathcal H}.
\]
For \(1\le p<q\le\infty\), let
\[
 M_j=\max_{n\ge0} G_q(h_j n+e_j)/G_p(n),\qquad
 G_u(n)=((1+n)^u-n^u)^{-1/u},\quad G_\infty(n)=(1+n)^{-1}.
\]
By Part I, \(\|\Lambda\|_{p\to q}=\prod_j M_j\): the spectator can be embedded isometrically into a single identity oscillator and the reverse bound follows on products with a rank-one spectator. There is no normalized dimension factor. Write \(\tau_r=(1-r)r^N\), with \(\tau_0\) vacuum, and \(D_z\) for displacement of the active modes.

**Theorem.** The maximizing mean of each active mode is unique. Put \(r_j=n_j/(1+n_j)\) at that maximizing mean. For \(1<p<q<\infty\) these are the input bases selected in Part I, §5, all in \((0,1)\). For \(p=1\) they are zero, and for \(1<p<q=\infty\) they are \((1-\ell_j)^{1/(p-1)}\). The full set of nonzero extremizers \(X\in S^p(\mathcal F\otimes\mathcal H)\) is
\[
 X=c\,D_z\Big(\bigotimes_{j=1}^d\tau_{r_j}\Big)D_z^\dagger
                 \ \otimes\ |v\rangle\langle w|,
 \qquad c\in\mathbb C\setminus\{0\},\quad
 z\in\mathbb C^d,\quad \|v\|=\|w\|=1 .
 \tag{E1}
\]
In particular \(\|X\|_p=|c|\prod_j G_p(n_j)\). For positive inputs take \(c>0,\ v=w\) after choice of phases. A spectator need not be Gaussian, and the two spectator vectors for a general extremizer need not coincide. In contrast the active factor is a scalar multiple of a **positive** operator with a single common displacement on its two sides. If \(d=0\) the result is just the rank-one equality condition for Schatten inclusion. For zero-gain replacers and finite equal exponents see §7.

De Palma, Trevisan and Giovannetti explicitly posed the only-Gaussian maximizer conjecture in [*The One-Mode Quantum-Limited Gaussian Attenuator and Amplifier Have Gaussian Maximizers*, arXiv:1610.09967v2, §9, PDF p. 31](https://arxiv.org/pdf/1610.09967v2#page=31). The rigidity result here addresses its ordinary Schatten range \(1<p<q<\infty\) for finite products of positive-gain, phase-insensitive one-mode channels, with the stated spectator extension. It does not treat coupled multimode or phase-sensitive channels, or the general Gaussian-preserving maps of [De Palma, Trevisan, Giovannetti and Ambrosio, Remark V.6](https://arxiv.org/html/1803.02360). The induced norms themselves are credited to Part I, and the special active equality cases in Part III for pure loss at \(2<p<q<\infty\) and pure amplification at \(1<p<q<2\) is not counted again. The transfer of mixed powers and the identity spectator argument below are separate steps. We make no priority claim for the boundary cases.

The main part of the proof is for \(d\ge1,\ 1<p<q<\infty\). We first show that small deficits in the mixed-power inequality can be transferred to the common exponent required by the monitored remainder. The transfer is uniform in the dimensions of the approximating sectors and of the spectator.

### 2. An identity spectator and transfer of powers

Let \(P_M\) project onto total active number at most \(M\). Start with a state \(\rho\) faithful on \(P_M\mathcal F\otimes\mathcal H_R\), zero off it, where \(\mathcal H_R\subset\mathcal H\) has finite dimension \(R\). Use the active annihilators \(a_j\otimes I\), denoted \(a_j\), and \(E_j=\operatorname{Tr}\rho N_j\), but the **joint** entropy \(S(\rho)\). Fix independent \(0<x_j<1\), \(n_{x_j}=x_j/(1-x_j)\). Keep the functions \(F_w,f_w,c_w\) of Part I, (4)–(5) and the powers \(f_{\alpha,x},c_{\alpha,x}\) of Part I, §4. Put
\[
 \begin{split}
 D_{\boldsymbol w}(\rho)&=S(\rho)-\sum_j g(n_{x_j})
 -\sum_j\frac{T_{w_j,j}(\rho)-F_{w_j}(1)E_j-f_{w_j}(x_j)}{c_{w_j}(x_j)},\\
 \Delta_{\boldsymbol\alpha}(\rho)&=S(\rho)-\sum_j g(n_{x_j})
 -\sum_j\frac{T^{\rm pow}_{\alpha_j,j}(\rho)-E_j-f_{\alpha_j,x_j}}
                    {c_{\alpha_j,x_j}} .
 \end{split}
 \tag{E2}
\]
Here \(g(n)=(1+n)\log(1+n)-n\log n\); the dependence on \(\boldsymbol x\) is suppressed. In a spectral basis on the rectangle, the \(T\)'s are sums of \(\lambda_i|(a_j)_{ik}|^2\) times \(F_{w_j}(t)\) or \(t^{\alpha_j}\), with \(t=\lambda_k/\lambda_i\). There is no spectator term in the sums.

For every \(w_j>0,\ w_j\ne1\), we have \(D_{\boldsymbol w}(\rho)\ge0\). Indeed, embed the spectator rectangle as the first levels of one oscillator, and use Part I, (13) on the \(d+1\) modes. The rectangle lies inside a total-number sector. The raw inequality there extends to singular states by finite-dimensional approximation: the coefficient \(uF_w(v/u)\) has continuous extension zero at \(u=0\) by (4) and \(F_w(t)/t\to0\) at infinity, and one may use the same eigenbasis when mixing with a scalar identity on the sector. Now average **only** the spectator variable against the probability measure \(\nu_{\beta,y}\) of Part I, §4 at some fixed \(0<\beta<1\) and spectator reference \(0<y<1\). The spectator term becomes
\[
 \frac{T^{\rm pow}_{\beta,\mathrm{sp}}-E_{\mathrm{sp}}-f_{\beta,y}}
             {c_{\beta,y}} .
\]
This tends to zero as \(y\downarrow0\), because the spectator lives in a fixed finite sector, \(f_{\beta,y}\to0\), and \(c_{\beta,y}\to\infty\). Its reference entropy also tends to zero. This proves the raw assertion. In particular it would not be justified simply to drop an arbitrary unaveraged spectator term.

For \(\boldsymbol\alpha\in(0,1)^d\), the same positive averaging in the active modes gives
\[
 Z_{\boldsymbol\alpha}\Delta_{\boldsymbol\alpha}(\rho)
 =\int D_{\boldsymbol w}(\rho)\prod_j w_j^{\alpha_j}
             \prod_j\frac{c_{w_j}(x_j)}{w_j^2}\,dw_j,\qquad
 Z_{\boldsymbol\alpha}=\prod_j C_{\alpha_j}c_{\alpha_j,x_j}>0
 \tag{E3}
\]
where the integral is on the positive orthant and \(C_\alpha\) is from Part I, (14). Thus the left side is log-convex in the sense of Hölder, including possible zeros.

For a power \(0<\alpha<1\) put
\[
 d_\alpha(t)=1-\alpha+\alpha t-t^\alpha,\qquad
 I_{\alpha,j}=\sum_{\lambda_i>0,k}\lambda_i
             d_\alpha(\lambda_k/\lambda_i)|(a_j)_{ik}|^2 .
\]
Here include columns through **one active number higher** with zero eigenvalues beyond the rectangle. Because the active annihilators preserve the rectangle, the two sums weighted by \(\lambda_i\) and by \(\lambda_k\) are \(E_j+1\) and \(E_j\). Thus
\[
 T^{\rm pow}_{\alpha,j}-E_j=1-\alpha-I_{\alpha,j}.
\]
Each \(I_{\alpha,j}\) is nonnegative. For any fixed \(0<\gamma<1\), the ratio \(d_\gamma/d_\alpha\) is bounded on \([0,\infty)\): both have a strict quadratic zero at 1, have positive values at zero and positive linear growth at infinity. It follows from (E2), using \(S(\rho)\ge0\), that
\[
 0\le\Delta_{\boldsymbol\gamma}(\rho)
 \le C\big(1+\Delta_{\boldsymbol\alpha}(\rho)\big),
 \tag{E4}
\]
where the constant depends only on the displayed exponent vectors and the references. Indeed each deficit is \(S+\sum_j I_{\alpha_j,j}/c_{\alpha_j,x_j}\) plus a fixed constant.

Given any other vector \(\boldsymbol\beta\in(0,1)^d\), choose \(0<\theta<1\) small enough that \(\boldsymbol\gamma=(\boldsymbol\beta-\theta\boldsymbol\alpha)/(1-\theta)\) is still in the open cube. Applying Hölder in (E3) and then (E4) yields
\[
 \Delta_{\boldsymbol\beta}(\rho)\le C'
      \Delta_{\boldsymbol\alpha}(\rho)^\theta
      \big(1+\Delta_{\boldsymbol\alpha}(\rho)\big)^{1-\theta}.
 \tag{E5}
\]
In particular convergence of the mixed-power deficit to zero implies the same for any common power \(0<a_0<1/2\), with no bound on the energy of the approximating sequence.

### 3. Rigidity of a trace limit of small deficits

Suppose that \(\rho_m\) are faithful finite-rectangle states as in §2, on possibly growing subspaces of the same \(\mathcal F\otimes\mathcal H\), converging in trace norm to a state \(\rho\). Assume \(\Delta_{\boldsymbol\alpha}(\rho_m)\to0\) for fixed active parameters in the open ranges of §2. Then
\[
 \rho=D_z\Big(\bigotimes_j\tau_{x_j}\Big)D_z^\dagger
                \otimes \sigma
 \tag{E6}
\]
for some spectator state \(\sigma\). We do not infer its purity merely from the active equations.

Here are the details connecting (E5) to the retained remainder of Part III. Use the common \(a_0\in(0,1/2)\), \(T=1/2-a_0\), and for \(0\le s\le T\) take
\[
 a=a_0+s,\quad b=1-a,\quad
 L_j(s)=(-\log x_j)(1-a_0)/b,\quad
 y_j(s)=e^{-L_j(s)},\quad \eta_j(s)=y_j(s)/x_j,\quad
 \gamma_j(s)=L_j(s)/b .
\]
The monitoring operators are
\[
 K_z(s)=\bigotimes_j \eta_j(s)^{N_j/2}
          \exp(\sqrt{1-\eta_j(s)}\,\overline{z_j} a_j)
             \ \otimes I_{\mathcal H}.
\]
In this formula the tensor product is over the individual active factors, before adjoining the spectator. Use \(d\mu(z)=\pi^{-d}e^{-|z|^2}d^{2d}z\), \(p_m=\operatorname{Tr}K_z\rho_m K_z^\dagger\), and \(\xi_m=K_z\rho_m K_z^\dagger/p_m\). For \(0<y<1\) write
\[
 B_{j,y}(\xi)=a_j\xi-y\xi a_j-(1-y)(\operatorname{Tr}a_j\xi)\xi.
\]
The conclusion of Part III, (22)–(24) needed here is
\[
 \Delta_{(a_0,\ldots,a_0)}(\rho_m)\ge
 \int_0^T\!\int p_m
     \sum_j\gamma_j(s)\,
       {\cal J}_{H_{a,y_j(s)}}(\xi_m,B_{j,y_j(s)}(\xi_m))
                        \,d\mu(z)\,ds .
 \tag{E7}
\]
In the notation of Part III \({\cal J}_H(\xi,B)=\sum_{i,k}|B_{ik}|^2H(\lambda_k/\lambda_i)/\lambda_i\) in a spectral basis of \(\xi\), with its one-level enlargement; \(H\) is the kernel in Part III, (4). All contributing rows have positive eigenvalue here.

For precision, Part III states its estimate without a spectator. Apply its **proof**, not an assumption of tensorized equality, as follows.

* In Part III, §3 take \({\cal D}=\sum_{j\ {\rm active}}(L_j E_j-\log(1-y_j))-S(\xi)\). This differs from relative entropy to the active product times the maximally mixed state on \(\mathcal H_R\) by the constant \(-\log R\), \(R=\dim\mathcal H_R\). Identity Part III, (11) and shift invariance use only the active commutation relations and the joint spectral basis; the resulting deficit Part III, (12) is (E2).
* In Part III, (17) the Schwarz argument uses a unital map associated to the instrument on the enlarged finite active sector times \(\mathcal H_R\); tensoring each Kraus operator with the identity preserves the normalization. The shift and energy identities (18)–(19) are operator identities or marginal moments on active modes. The entropy variation (20) uses the full joint eigenvalues with the same first variation \(\bar z_j a_j\xi+z_j\xi a_j^\dagger\) and second averaged generator in each active mode. There is no spectator generator, and the constant above has zero derivative in (21). The rectangular support is invariant under every active annihilator and restricted \(K_z\) is invertible there.
* Consequently the differential inequality Part III, (23) holds with exactly the active sum, as the scalar transport inequality Part III, (4)–(5) is unchanged. The concatenation and polynomial bounds in Part III, §4.3 hold on each fixed rectangle with the tensor identity; neither those bounds nor the smallest positive eigenvalue of the original state need be uniform in \(m\). The terminal deficit in Part III, (24) is nonnegative at \(a=1/2\) by (E3) with a spectator. This gives (E7).

For fixed interior \(s\), Part III, §2 and §5 gives
\[
 \inf_{t\ge0}(1+t)H_{a,y_j(s)}(t)>0 .
\]
Indeed there is strict positivity at every finite argument, including zero for \(a<1/2\), and the positive limit at infinity follows from Part III, (6)–(8) and its strict bound for the positive half-axis. Thus the quadratic term in (E7) dominates a positive multiple of \(\|B_{j,y_j(s)}(\xi_m)\|_2^2\), since \(\lambda_i+\lambda_k\le2\). The multiple may depend measurably on \(s,j\), not on \(m,z\); take half the infimum over rational \(t\ge0\).

For fixed interior \(s\) and record \(z\), the active part of \(K_z\) and its left products by \(a_j,a_j^\dagger\) are bounded. This follows from Part III, (25): for unnormalized active coherent vectors \(e(v)\), the active adjoint maps
\[
 e(v)\longmapsto e(\sqrt{\boldsymbol\eta}\,v+
                          \sqrt{1-\boldsymbol\eta}\,z).
 \tag{E8}
\]
Its squared norm integrated with the coherent resolution has Gaussian tails because all \(\eta_j<1\); differentiation adds only polynomial factors for \(K_z^\dagger a_j^\dagger\), and the number commutation relation bounds \(a_j^\dagger K_z\) as well. The affine argument is onto, giving injectivity of \(K_z\). These are boundedness and injectivity assertions after tensoring with the spectator, not Hilbert–Schmidt assertions for the tensor identity.

It follows that \(p_m\to p>0\), and the conditional states and their left and right products by \(a_j\) converge in trace norm to those formed from \(\rho\). By (E5), (E7) and Fatou's lemma the limiting conditional state \(\xi\) has \(B_{j,y_j(s)}(\xi)=0\) for all active modes for almost every interior \(s,z\). Fix one such pair. Displacing away the active means gives a state \(\xi'\) satisfying \(a_j\xi'=y_j(s)\xi'a_j\). Its active matrix entries, now operators on \(\mathcal H\), obey
\[
 \sqrt{i_j+1}\,\xi'_{i+e_j,k}
       = y_j(s)\sqrt{k_j}\,\xi'_{i,k-e_j}.
\]
This and its adjoint force all off-diagonal entries to vanish and the diagonal entries to be \(\prod_j y_j(s)^{i_j}\) times the same positive operator. Normalization gives a product of the active thermal state and a spectator state.

Undo the conditioning by (E8). The operator-valued coherent diagonal of \(\xi\) equals a scalar exponential with quadratic term \(\sum_j y_j(s)|v_j|^2\) and real linear term, times this same spectator state. It is \(p^{-1}\) times the coherent diagonal of \(\rho\) at the affine argument in (E8). Inverting the affine map replaces the quadratic coefficients by \(y_j(s)/\eta_j(s)=x_j\). Every resulting real linear term corresponds to an active displacement since \(x_j<1\). By taking spectator matrix elements and comparing power series, the coherent diagonal determines the operator. Normalization proves (E6).

### 4. Positive optimizers in the open exponent range

Fix \(1<p<q<\infty\). Use the common exponent path of Part I, §5 on the active modes, leaving the spectator fixed. Denote the full path by \(\Lambda_u=\Theta_u\otimes\mathrm{id}_{\mathcal H}\), \(p\le u\le q\), with \(\Lambda_p=\mathrm{id},\ \Lambda_q=\Lambda\). Use the same selected active bases \(s_j(u)\), \(r_j=s_j(p)\); thus \(x_j(u)=s_j(u)^u\), and \(\alpha_j(u)\) is \(1/u\) for loss or \(1-1/u\) for amplification. The comparator is
\[
 X_*=\bigotimes_j\tau_{r_j}\ \otimes |v_0\rangle\langle v_0|
\]
for any fixed unit spectator vector \(v_0\), so its spectator entropy is zero.

For any positive nonzero input \(X_m\) supported in a finite rectangle, set \(Y_{m,u}=\Lambda_u X_m\), \(\rho_{m,u}=Y_{m,u}^u/\operatorname{Tr}Y_{m,u}^u\). Equations Part I, (18)–(19) give
\[
 -\frac{d}{du}\log\frac{\|\Lambda_u X_m\|_u}
                            {\|\Lambda_u X_*\|_u}
 =u^{-2}\Delta_{\boldsymbol\alpha(u)}(\rho_{m,u})\ge0 .
 \tag{E9}
\]
Here (E2) is used with \(\boldsymbol x(u)\). The generator and all energy terms are active only, but the exponent derivative uses the joint entropy. The matrix-unit differentiations of Part I, §6 are unchanged with a finite spectator matrix. To justify the sign for a state on an infinite active sector, approximate first by active compression, retaining the finite spectator. The argument of Part I, §4.1 gives convergence of energies and power terms. For entropy, the upper bound on the conditional tail entropy there gains at most \(\log\dim\mathcal H_R\) by subadditivity, harmless after multiplication by the tail probability at fixed \(m\). Mix each finite compression with a vanishing amount of the normalized identity on its rectangle before applying §2. Thus (E9) uses neither finite-dimensional support of amplified outputs nor a uniform bound in the spectator dimension.

Let \(X\ge0,\ X\ne0\) be a maximizer, with no trace or energy restriction beyond \(S^p\). Choose positive finite-rectangle compressions \(X_m\to X\) in \(S^p\). Equal-exponent boundedness of \(\Lambda_u\) and Schatten inclusion imply \(Y_{m,u}\to Y_u=\Lambda_u X\) in \(S^u\) for every \(u\), including both endpoints. The intermediate outputs are nonzero: otherwise applying the remaining channels would give zero at \(q\), by density and boundedness on \(S^p\). Integrating (E9), the integral tends to zero since the two endpoint norm ratios agree in the limit. Pass to a subsequence and fix one interior \(u\), not a switch, for which the nonnegative deficits tend to zero. Such a subsequence follows for instance by choosing summable integrals.

At this \(u\),
\[
 \rho_{m,u}\longrightarrow\rho_u=Y_u^u/\operatorname{Tr}Y_u^u
                     \quad\text{in trace norm}.
\]
In fact operator-norm convergence gives convergence of the positive powers in operator norm, and their traces converge by norm convergence. This implies trace-norm convergence: use a fixed finite-rank compression carrying arbitrarily much of the limiting trace and Cauchy–Schwarz for the two off-diagonal blocks. For each \(m\) now recompress the active sector of \(\rho_{m,u}\), keeping its finite spectator, and mix with a small normalized rectangle identity, so that both the trace-norm error and the change of the fixed deficit are at most \(1/m\). This is possible by the approximation in the proof of (E9). The resulting sequence meets exactly the assumptions of §3.

Equation (E6) implies, after taking the positive \(u\)-th root, that \(Y_u\) is a displaced active product with bases \(s_j(u)\) tensored with a positive spectator operator \(Z\), absorbing all scales into \(Z\). Here \(Z\in S^p\), since \(Y_u\in S^p\) and the active product is nonzero in \(S^p\).

The intermediate product channel is injective on \(S^p\). On the active space this follows just as in Part III, §5 from its Weyl action: the adjoint maps the tests \(\int f(\xi)W(\xi)\,d^{2d}\xi,\ f\in C_c^\infty\), onto themselves by an invertible dilation and multiplication by a nowhere zero Gaussian, since all gains are positive. These trace-class tests separate bounded operators. In the Schrödinger representation their kernels arise by a partial Fourier transform and an invertible linear change of coordinates. Inverting these operations on Schwartz kernels and approximating Schwartz symbols by smooth compact cutoffs approximates all finite Fock matrix units in trace norm: Schwartz convergence implies this by factoring a sufficiently high inverse power of \(1+N_{\rm tot}\) on the left, which is Hilbert–Schmidt, with the remaining kernels converging in Hilbert–Schmidt norm. The adjoint identity on \(S^p\) holds by density. With a spectator, apply active injectivity to every spectator matrix element; the channel acts entrywise by the same density argument.

A preimage of the product just obtained is the selected thermal product with bases \(r_j\), displaced by the output displacement divided modewise by the square roots of the intermediate gains, tensored with \(Z\). Here we use normalized thermals on both sides, so there is no additional scalar. By injectivity it is \(X\). The attained norm ratio now equals
\[
 \Big(\prod_j M_j\Big)\,\|Z\|_q/\|Z\|_p .
\]
Only at this step does the spectator become pure up to scale, by the strict equality condition of Schatten inclusion. This proves the positive part of (E1).

### 5. Nonpositive inputs in the open exponent range

Let \(X\ne0\) be any extremizer. Complete positivity on the standard two-by-two block and Hölder, as in Part I, §6, imply that \(|X|\) and \(|X^\dagger|\) are both positive extremizers: their \(p\)-norms equal \(\|X\|_p\), and the two upper bounds must both be saturated. The support of \(|X|\) is therefore \(\mathcal F\otimes\mathbb Cw\), that of \(|X^\dagger|\) is \(\mathcal F\otimes\mathbb Cv\), by strict positivity of all chosen active bases. Hence
\(X=X_0\otimes |v\rangle\langle w|\), with \(X_0\) an active extremizer. This reduction precedes any use of faithfulness on the active space.

Write \(X_0=U|X_0|\); \(U\) is unitary by the two support statements. The positive input factors are now trace class by §4. Set
\[
 A=\Phi(|X_0|),\quad B=\Phi(|X_0^\dagger|),\quad
 Y=\Phi(X_0)=B^{1/2}V A^{1/2}
\]
with \(V\) a contraction by block positivity. Both \(A,B\) are faithful trace-class operators of equal \(q\)-norm. Hölder equality implies
\(\|V A^{1/2}\|_{2q}=\|A^{1/2}\|_{2q}\) and
\(\|B^{1/2}V\|_{2q}=\|B^{1/2}\|_{2q}\).
For instance \(A^{1/2}V^\dagger V A^{1/2}\le A\); equality of the finite \(q\)-norms implies equality of their ordered eigenvalues by monotonicity, hence of their traces and of the operators. Thus \(V^\dagger V=I\), and likewise \(VV^\dagger=I\).

Also \(C=V^\dagger B V=A\). To see this, take a unit \(S^{q'}\) norming functional \(F\) for \(C^{1/2}A^{1/2}\), in the pairing with \(F^\dagger\). Since
\(\|C^{1/2}A^{1/2}\|_q=\|C^{1/2}\|_{2q}\|A^{1/2}\|_{2q}\),
Hölder and uniqueness of norming functionals imply \(F A^{1/2}\) and \(C^{1/2}F\) are respectively positive scalar multiples of \(C^{q-1/2}\) and \(A^{q-1/2}\). The constants coincide by equal \(q\)-norms of \(C,A\). Multiplication by the remaining square root gives \(C^q=A^q\), proving the assertion. Thus \(Y=VA\).

For the product loss-then-amplification Kraus family \(K_\nu\), the trace-norm convergent expansion gives
\[
 \sum_\nu(K_\nu U-VK_\nu)|X_0|(K_\nu U-VK_\nu)^\dagger
       = B-YV^\dagger-VY^\dagger+VAV^\dagger=0 .
\]
Faithfulness forces \(K_\nu U=VK_\nu\) for each \(\nu\). The no-jump operator is
\[
 K_0=\Big(\prod_j k_j^{-1/2}\Big)
                     \bigotimes_j (\ell_j/k_j)^{N_j/2}.
\]
It is positive and injective, so \(U^\dagger K_0^2 U=K_0^2\) implies \(U\) commutes with \(K_0\), and \(V=U\) by dense range. All eigenspaces at nonzero eigenvalues are finite dimensional and spanned by number vectors, since each \(\ell_j/k_j<1\). The vacuum eigenspace is simple.

For \(\ell_j<1\) the single loss Kraus operator is a nonzero multiple of \(K_0a_j\), while for \(k_j>1\) the single amplification Kraus operator is a nonzero multiple of \(a_j^\dagger K_0\), by the matrix units in Part I, §6. Since \(U\) preserves the finite-number core, commutation and cancellation of \(K_0\) there show that \(U\) commutes with \(a_j\) or \(a_j^\dagger\) for every active mode. Its inverse has the same property, and taking matrix elements gives commutation with the other ladder operator on that core. Generation from vacuum makes \(U\) scalar. This proves (E1), including the common left/right active displacement, for \(1<p<q<\infty\).

### 6. Increasing-exponent boundaries

This section is independent of the small-deficit argument. We use V. Giovannetti, A. S. Holevo, A. Mari, [*Majorization and additivity for multimode bosonic Gaussian channels*, arXiv:1405.4066v2, Theorem 1(i), (11)](https://arxiv.org/pdf/1405.4066v2). Their Theorem 1(ii) already proves uniqueness of the coherent optimizers for positive \(p=1\) inputs under its stated hypotheses, including invertible gain with noise strictly above the amplification threshold and strictly amplifying quantum-limited channels. The argument below does not assume those hypotheses for a mixture of quantum-limited loss, amplification and identity modes. Gaussian optimality for \(p=1\) is also prior in Gao and Adesso, [arXiv:2611.33955v1, Supplemental Theorem S3 and §SI.3](https://arxiv.org/html/2611.33955v1), not a novelty claim here.

**Positive inputs, \(p=1\).** For a state \(\rho\), put \(Y=\Lambda(\rho)\) and let \(Y_0\) denote the output on active vacuum and one pure spectator vector. At finite \(q>1\), equality implies \(\|Y\|_\infty=\|Y_0\|_\infty=\prod_j k_j^{-1}\). Indeed, embed the spectator into a single identity mode. The resulting product is a gauge-covariant Gaussian channel, so the cited majorization theorem applied to \(\min(t,s)\) on \([0,1]\) gives
\[
 \operatorname{Tr}(Y-sI)_+\le\operatorname{Tr}(Y_0-sI)_+
\]
for every \(s>0\), the spectator pure state giving the same spectrum as a spectator vacuum. Integrate against \(q(q-1)s^{q-2}\,ds\) to obtain the trace-power comparison. A smaller operator norm would force a strict inequality throughout a nonempty interval of \(s\). At \(q=\infty\) the norm condition itself is the equality in question.

Choose a unit top eigenvector \(\psi\) of \(Y\). Denote the product pure loss on the active modes with identity spectator by \(E_{\boldsymbol\ell}\), and similarly for \(E_{1/\boldsymbol k}\). The amplifier adjoint formula gives
\[
 \langle\psi,Y\psi\rangle=
 \Big(\prod_j k_j^{-1}\Big)
 \operatorname{Tr}\big[E_{\boldsymbol\ell}(\rho)
       E_{1/\boldsymbol k}(|\psi\rangle\langle\psi|)\big].
\]
The trace product of two states equals one only for the same pure state. If a product loss with strictly positive transmissivities, some possibly one, has a pure output, its input must be a pure product of coherent states on the strictly lossy modes and a pure state on the rest. In fact the injective no-loss Kraus operator maps the input support into the output line, so the input is pure. Each single loss Kraus image must be proportional to the no-loss image. In number components this gives \(\sqrt{i_j+1}\,\phi_{i+e_j}=z_j\phi_i\) on the strictly lossy modes for the input vector \(\phi\), with coefficients in the space of the remaining factors. This proves the assertion directly, without an input domain assumption on \(a_j\).

The common pure output of the two losses is therefore coherent in all modes with \(\ell_j<1\) or \(k_j>1\), hence in every active mode. The first loss leaves the \(\ell_j=1\) modes untouched, so \(\rho\) itself must be a product of active coherent states and a pure spectator. Conversely these inputs attain the norm.

**General inputs, \(p=1\).** By the block argument both absolute values are extremizers; hence up to a scalar the input is
\[
 |\boldsymbol b\rangle\langle\boldsymbol c|\otimes |v\rangle\langle w|
\]
for active coherent unit vectors and spectator unit vectors. Here one must still rule out different active amplitudes. On a single mode, quantum-limited loss sends a coherent dyad to the dyad of amplitudes scaled by \(\sqrt\ell\) times a scalar of modulus \(\exp(-(1-\ell)|b-c|^2/2)\) by the beam splitter. For amplification let \(t=1-1/k\). Directly,
\[
 \|A_k(|b\rangle\langle c|)\|_q
 =G_q(k-1)\exp\!\left(-\frac{t}{2(1+t)}|b-c|^2\right).
 \tag{E10}
\]
For a check, between unnormalized coherent vectors \(e(u),e(v)\) the kernel is
\[
 k^{-1}\exp\big(-(|b|^2+|c|^2)/2+
        \bar u b/\sqrt k+\bar c v/\sqrt k+t\bar u v\big)
\]
by the Kraus series in Part I, §6. The kernel of \(D_z t^N D_y^\dagger\) has the same variable terms when \(z-ty=b/\sqrt k,\ y-tz=c/\sqrt k\), and constant exponent \(-(|z|^2+|y|^2)/2+t\bar z y\). Comparing moduli and using \(k^{-1}t^N=\tau_t\) gives (E10), including \(t=0\). Consequently the ratio to the maximizing norm on mode \(j\) is
\[
 \exp\!\left[-\tfrac12
 \left(1-\frac{\ell_j}{1+t_j}\right)|b_j-c_j|^2\right],
 \qquad t_j=1-1/k_j .
\]
The coefficient is strictly positive on every active mode. This proves (E1) for \(p=1,\ 1<q\le\infty\).

**\(1<p<q=\infty\).** Set \(p'=p/(p-1)\). By Part I, §7, the adjoint is \(\prod_j h_j^{-1}\) times the product with \((\ell_j,k_j)\) replaced by \((1/k_j,1/\ell_j)\), spectator unchanged. For any maximizing input, its output belongs to \(S^p\), hence is compact and has a rank-one \(S^1\) norming functional. Equality in duality requires this functional to maximize the adjoint \(1\to p'\) norm, and the original input to norm the image under the adjoint. Conversely every such norming input attains equality. By the already proved \(p=1\) case the adjoint maximizers have active coherent projectors and arbitrary rank-one spectator dyads. Their images have displaced active thermals of bases \(1-\ell_j\), with all displacements realized since gains are positive. Taking the unique \(S^p\) norming element up to phase and scale raises these bases to \(p'-1=1/(p-1)\), retaining the spectator dyad. This yields (E1).

In every increasing-exponent case the selected maximizing mean is unique: any two maximizing thermal products would by (E1) agree up to displacement and scale. Normalization removes the scale and a displacement cannot change the centered covariance of a thermal state.

### 7. Replacers and equal finite exponents

If there are zero-gain replacer inputs, first trace them out, act by \(\Lambda\) on the remaining factors, and tensor the fixed replacement thermals. For \(p>1\) the norm is infinite. For \(p=1<q\le\infty\) it is \(\prod_j M_j\) over positive-gain active modes times the product of \(G_q(e_i)\) over replacers. Equality holds precisely for (E1) on the remaining inputs tensored with an arbitrary **state** on the joint replacer input space. Indeed the partial trace must preserve trace norm and its output must be a rank-one extremizer by §6. If that output is \(c|u\rangle\langle v|\) with unit vectors, then \((c/|c|)|u\rangle\langle v|\otimes I\) norms the original input. On every positive-eigenvalue vector of its absolute value, equality in Cauchy–Schwarz forces this contraction to agree with the polar isometry. Thus the absolute value is supported on \(\mathbb Cv\) times the replacer input space and the stated factorization follows. This includes the case where all inputs are replaced.

At \(1<p=q<\infty\), positive gains and at least one active mode, the norm is \(\kappa^{1-1/p}\) with \(\kappa=\prod_j h_j^{-1}\) by Part I, §7, and there is no nonzero \(S^p\) extremizer. It suffices by block positivity to consider \(X\ge0\). In eigenbases \(\{\xi_m\},\{\psi_i\}\) of \(X,\ Y=\Lambda X\), including kernels, let \(x_m,y_i\) be their eigenvalues. The entries
\[
 w_{im}=\sum_\nu|\langle\psi_i,(K_\nu\otimes I)\xi_m\rangle|^2
\]
have row sums \(\kappa\) and column sums one, since \(\Lambda(I)=\kappa I\) and the channel preserves trace. We have \(y_i=\sum_m w_{im}x_m\) by approximation or normality. Jensen gives \(\sum_i y_i^p\le\kappa^{p-1}\sum_m x_m^p\); equality forces \(x_m=y_i/\kappa\) whenever \(w_{im}>0\). Hence
\[
 (K_\nu\otimes I)X=(Y/\kappa)(K_\nu\otimes I)
\]
for all \(\nu\). Taking adjoints gives commutation of \(X\) with \(K_0^2\otimes I\), hence with \(K_0\otimes I\), and dense range implies \(X=Y/\kappa\). As in §5 the single jumps imply commutation with all active ladders on the finite active-number core tensored with the spectator: each eigenspace of \(K_0\otimes I\) at a nonzero eigenvalue has finite active support, even if its spectator multiplicity is infinite. The common kernel of the annihilators is vacuum times the spectator. Generating from it shows \(X=I_{\mathcal F}\otimes B\), impossible for a nonzero compact \(X\) when \(d\ge1\). If there are only identity modes every input instead attains equality.

At \(p=q=1\) every state attains the unit norm. For a general trace-class input \(X=\sum_m s_m|u_m\rangle\langle v_m|\) in a singular value decomposition with \(s_m>0\), the exact trace-contraction equality test is that there exists one output contraction \(V\) for which
\[
 V L_\nu v_m=L_\nu u_m\quad\text{for every }m,\nu ,
\]
where \(L_\nu\) are the full channel Kraus operators, including any replacers. Indeed choose an output polar norming contraction and use equality in Cauchy–Schwarz for the two families \((L_\nu u_m)_\nu\) and \((V L_\nu v_m)_\nu\) for each \(m\); conversely the test gives trace pairing \(\sum_m s_m\). This last test is the elementary general channel criterion, not an assertion of thermal rigidity at \(1\to1\). No equality classification for a domain of all bounded operators at \(p=\infty\) is intended.

### 8. Further comparison with prior results

Qiu and Xiong, [*Quantum sharp Young inequality*, arXiv:2612.16469v1, §§4–5](https://arxiv.org/html/2612.16469v1), classify the positive maximizing pairs of a regularized two-variable beam-splitter problem and obtain the Young constant on its exponent relation. That classification is not the full complex-operator equality classification for an ordinary fixed finite-bath channel at \(1<p<q<\infty\).

The numerical equal-exponent norms used in §7 are prior results of Frank and Lieb, [*Norms of quantum Gaussian multi-mode channels*, arXiv:1704.08720, Theorem 4 and Corollary 6](https://arxiv.org/pdf/1704.08720), also noted in Part I, §7. No new equal-exponent norm value is claimed here.

## Part III: Monitored loss and two same-side sectors of the multimode Gaussian norm problem

### 1. Result and scope

Write \(E_\lambda\) for the one-mode quantum-limited loss channel of transmissivity \(\lambda\), and \(A_\kappa\) for the quantum-limited amplifier of gain \(\kappa\). Norms are ordinary Schatten norms on full bosonic Fock space. Use \(R_r=r^N\), \(\tau_r=(1-r)R_r\), and denote products of Weyl displacements by \(D_z\). Throughout, \(d\) is an arbitrary positive finite number of modes. No product, positivity, gauge, moment or energy assumption is placed on operator inputs.

**Theorem 1.** For \(2<p<q<\infty\) and arbitrary, possibly different, \(0<\lambda_j<1\),
\[
 \left\|\bigotimes_j E_{\lambda_j}\right\|_{p\to q}
 =\prod_j \frac{(1-r_j^p)^{1/p}}
 {(1-(1-\lambda_j)r_j)(1-s_j^q)^{1/q}},
 \qquad
 s_j=\frac{\lambda_j r_j}{1-(1-\lambda_j)r_j}.
 \tag{1}
\]
Here \(0<r_j<1\) is the unique interior solution of
\[
 r_j^{p-1}=1-\lambda_j+\lambda_j s_j^{q-1}.
 \tag{2}
\]
The nonzero maximizers, even over the Schatten completion, are exactly
\[
 c D_z\left(\bigotimes_j R_{r_j}\right)D_z^\dagger,\qquad c\ne0.
 \tag{3}
\]

For \(1<P<Q<2\), arbitrary \(\kappa_j>1\), the norm of \(\bigotimes_j A_{\kappa_j}\) is (1) times \(\prod_j\kappa_j^{-1}\), with \(p=Q'\), \(q=P'\), \(\lambda_j=\kappa_j^{-1}\); primes denote conjugate exponents. Its maximizers are given by (3) with \(r_j\) replaced by \(s_j^{q-1}\).

The result of this part treats the upper same-side sector **for loss**, and the lower same-side sector **for amplification**. Even combined with the through-two results, the argument of this part does not by itself establish V.4 of [1] in full. In particular the lower same-side sector for pure loss and upper one for pure amplification are not proved in this part; Part I supplies the general norm theorem. If some ideal loss modes are identities the norm formula extends by a limit with their factors equal to one (lower bound by vacuum there); we make no classification assertion in that case. Zero-transmissivity modes give unbounded maps for input exponent greater than one, by the trace functional. The analogous identity limit holds for amplifiers.

The proof starts at the Hilbert input exponent. A thermal logarithmic Sobolev inequality at that endpoint is transported to all higher input exponents by monitoring a separate auxiliary loss process. This auxiliary process is not a restriction on the original operator. It acts on the entire correlated state, retaining a classical record and a conditional quantum state. The proof is organized to use entropy derivatives only on finite number sectors and to retain a nonnegative integrated remainder through passage to equality cases.

### 2. An elementary scalar transport inequality

Write \(a=1/p\), \(b=1-a\); in this section \(0<a\le1/2\). For \(L>0\), \(x=e^{-L}\), define
\[
 c_{a,x}=\frac{a x^{a-1}+b x^a-1}{L},\qquad
 G_{a,x}(t)=\frac{a x^{a-1}t+b x^a-t^a}{c_{a,x}(t-x)^2},
 \qquad F(t)=\frac{t\log t}{t-1}.
\]
Use continuous values through \(t=x,1,0\). In particular \(F(0)=0\). Strict concavity of the power gives \(c_{a,x}>0\). Put
\[
 \psi_x(t)=F(x)+(t-x)F'(x)-F(t),\qquad
 H_{a,x}(t)=G+x\partial_x G-\frac bL\partial_a G
                       -\frac{\psi_x(t)}{(t-x)^2}.
 \tag{4}
\]
We prove
\[
 H_{a,x}(t)>0\quad(0<t<\infty),\qquad
 (1-x)^2 H_{a,x}(1)=1.
 \tag{5}
\]
We will also use \(H_{a,x}(0)>0\) for \(a<1/2\).

#### 2.1 Reduction

For \(t>0\), let \(d_0=-\log t\), \(z=L-d_0\), \(y=e^{-z}\), and set
\[
 \begin{split}
 g(u)&=u/(1-e^{-u}),\qquad j(u)=u/(e^u-1),\\
 c(u)&=1-(1+u)e^{-u},\qquad D(u)=a+b e^{-u}-e^{-bu},\\
 J(u)&=\frac{(1+e^{-u})(1-e^{-bu})}{1-e^{-u}}-b(1+e^{-bu}),\\
 D&=D(L),\quad P=b\,c(L)/D,\quad Q=D g'(L)=D c(L)/(1-x)^2,\\
 B(z)&=LJ(z)+P D(z)-c(bz)+Q(1-y).
 \end{split}
\]
Functions at removable singularities take their continuous values. The following identity is useful:
\[
 D(t-x)^2 H_{a,x}(t)
   =t\,\big[B(z)-D g(L)+D g(L-z)\big].
 \tag{6}
\]
Here and below \(D(t-x)^2\) on the left means the product \(D\cdot(t-x)^2\). To verify it, differentiate
\[
 xG+\frac{F(t)-F(x)}{t-x}
 =g(d_0)+\frac{g(d_0)-g(L)+(L/D)[(1-y^b)/(1-y)-b]}{e^z-1}
\]
in \(L\) at fixed \(t\) and fixed \(bL\); the derivative on the left is \(-xH\), since \(da/dL=b/L\). On the right, \(dz/dL=1\), \(dD/dL=b c(L)/L\). This gives (6). At \(z=L\), direct substitution gives \(B(L)=Dg(L)\) (also the identity before differentiation at \(t=1\)). This yields the second part of (5) using \(g(0)=1\).

The function \(g\) is strictly convex: \(g(u)=u+j(u)\), and \(j''(u)=e^u[(u-2)e^u+u+2]/(e^u-1)^3>0\), with value \(1/6\) at zero; the sign follows by differentiating the numerator in brackets twice. Also \(0<g'(L)<1\). Thus it suffices for \(z\ne0\) to prove
\[
 B(z)\ge Q z\quad(z\le L),\qquad
 B(z)\ge B(L)\quad(z\ge L).
 \tag{7}
\]
Indeed the first uses the strict tangent lower bound on \(g(L-z)\), the second its positivity. At \(z=0\) the strict quadratic tangent remainder divided by \((t-x)^2\) still gives strict positivity in (5).

#### 2.2 Positive half-axis

We have \(P\ge b/a\), since \(a c(L)-D=x^b-(1+aL)x\ge0\), and \(0<Q<a\) since \(D<a\). Put \(v=1-e^{-z}\in(0,1)\). The power series coefficients for degrees \(n\ge2\) of the following functions of \(v\) are
\[
 \begin{array}{c|c}
 D(z)&d_n=b(1-b)(2-b)\cdots(n-1-b)/n!\\
 J(z)&u_n=(1+b)(n-1)d_n/(n+1)\\
 C(z):=c(bz)-(b/a)D(z)&b d_n\sum_{k=2}^{n-1}(k-b)^{-1}\\
 U(z):=z-1+e^{-z}&1/n .
 \end{array}
 \tag{8}
\]
All lower coefficients vanish. These are binomial series: \(J=2D(z)/v-aD(z)-abv\), and the coefficients for \(c(bz)\) are \(d_n-b\partial_b d_n\).

The ratios of the coefficients of \(D(z)\) to those of \(J(z)\) decrease, while those for \(C(z)\) and \(C(z)+a U(z)\) increase (nonstrict suffices). Here is a check. Write \(S_n=\sum_{k=2}^{n-1}(k-b)^{-1}\). For \(C+aU\) the ratios, up to the common positive factor \(1/(1+b)\), are \((n+1)(bS_n+A_n)/(n-1)\), \(A_n=a/(n d_n)\); for \(C\) take \(A_n=0\). We have \(A_{n+1}=n A_n/(n-b)\). The difference from \(n\) to \(n+1\) has the sign of
\[
 \frac{b(n+2)(n-1)}{n-b}(1+A_n)-2(bS_n+A_n).
\]
At \(n=2\) this is nonnegative also for \(A_2=1/b\) since \(b\ge1/2\). For \(n\ge3\), the coefficient of \(A_n\) is nonnegative. For the constant term it suffices to use \(S_n\le\sum_{j=1}^{n-2}1/j\le(n-1)/2\); the last bound holds at \(n=3,4\) and follows thereafter by induction.

For positive denominator coefficients such a ratio order passes to the ratios of the sums on \((0,1)\), by pairing the terms with indices \(m<n\) in the derivative. It passes as well to the ratios of the derivatives, whose coefficient ratios are unchanged. Now
\[
 \frac{B(z)-Qz}{J(z)}
  =L+(P-b/a)\frac{D(z)}{J(z)}
          -\frac{C(z)+Q U(z)}{J(z)}
\]
decreases, since \(C+Q U\) is a convex combination of \(C,C+aU\). At \(z=L\) the numerator is \(D[g(L)-L g'(L)]>0\), proving (7) on \(0<z\le L\).

Further, \(B=LJ+(P-b/a)D(z)-C+Qv\) is concave as a function of the increasing coordinate \(J\), by the derivative ratios just proved (and \(dv/dJ\) decreases). Its minimum for \(z\ge L\) is therefore bounded below by the smaller endpoint value. It remains to check
\[
 B(\infty)-B(L)=aL+aP-1+Q-D g(L)>0.
\]
Set \(m=(x^b-x)/(1-x)=a j(L)/j(aL)\), \(h=D/[b(1-x)]=(a-m)/b\). Substitution gives the difference as
\[
 m\,[ L+(1-j(L))(1-h)/h ]-j(L).
\]
Convexity of \(j\) gives \(j(aL)-j(L)\le b(1-j(L))\), hence \((1-j(L))/h\ge j(aL)/a\). Since \(L>1-j(L)\), the assertion follows.

#### 2.3 Negative half-axis

Let \(w=-z>0\), \(U=e^w-1-w\), \(r=bL\). We have \(Q\le D\le a(1-e^{-bL})^2\); the latter is equivalent to \(b-a-b e^{-aL}+a e^{-bL}\ge0\), true by differentiation as \(b\ge a\). Since \(P\ge b/a\), to get \(B(-w)\ge-Qw\) it suffices to prove
\[
 r\frac{J(-w)}{ab}+
 \frac{(b/a)D(-w)-c(-bw)}{a}
 \ \ge\ (1-e^{-r})^2 U .
 \tag{9}
\]
Both expressions multiplying \(r,1\) on the left are increasing in \(b\) at fixed \(w\). For the first, multiply by \(e^w-1\): the coefficient of \(w^n/n!\), \(n\ge1\), becomes
\[
 \frac{1+b}{b}\left[(1+b)^{n-1}-\sum_{j=0}^{n-1}b^j\right],
\]
a polynomial with nonnegative coefficients. For the second, the coefficients for \(n\ge2\) are \(b^2\sum_{j=0}^{n-3}(j+1)b^j\), with all earlier coefficients zero. It suffices to prove (9) at \(a=b=1/2\), still with \(r\) arbitrary.

Put \(v=w/2,\ Y=e^v\). Then (9) reads
\[
 (2e^{-r}-e^{-2r})(Y^2-1-2v)
  +2r(Y-1)^2/(Y+1)\ \ge\ 2v(Y-1).
\]
Since \(Y^2-1-2v\ge(Y-1)^2(1+1/Y)\) by \(\sinh v\ge v\), it suffices that
\[
 2e^{-r}-e^{-2r}+\frac{2rY}{(Y+1)^2}\ge v/\sinh v.
\]
The minimum for \(r\ge0\) is at zero or at \(\log(1+Y)\), by differentiation. At zero this is immediate. At the latter it reduces to
\(1+1/(2Y)+\log(1+Y)\ge v+2v/(Y-1)\), from \(2v/(Y-1)\le1+1/Y\) and \(\log(1+1/Y)\ge1/(2Y)\).

This proves (7). At \(t=0\), equivalently \(z\to-\infty\), the coefficient of \(e^{-z}\) in \(B(z)\) is \(bP-Q>0\), using \(b\ge a\), \(P\ge b/a\), \(Q<a\); all other terms in (6) inside the brackets grow more slowly. This proves strict positivity there too.

### 3. A logarithmic Sobolev inequality and its Hilbert anchor

For a density matrix \(\rho\) supported in a finite number sector (we use total number \(\le M\)), let \(a_j\) denote the annihilators, \(E_j=\operatorname{Tr}\rho a_j^\dagger a_j\), \(m_j=\operatorname{Tr}\rho a_j\), and \(S=-\operatorname{Tr}\rho\log\rho\). For possibly different references \(0<x_j<1\), \(L_j=-\log x_j\), write
\[
 {\cal D}=\sum_j[L_j E_j-\log(1-x_j)]-S,
 \qquad R_j=a_j\rho-x_j\rho a_j .
\]
Thus \({\cal D}\) is relative entropy to the product thermal reference. In an eigenbasis with eigenvalues \(\lambda_i\) of \(\rho\) (not channel gains), for a kernel \(G\) put
\[
 {\cal J}_G(\rho,R)=\sum_{i,k}
  \frac{|R_{ik}|^2}{\lambda_i}
                  G(\lambda_k/\lambda_i).
\]
Use homogeneous continuous values of the coefficients when exactly one eigenvalue vanishes, and omit the double kernel when \(R\) vanishes on it. For \(G=G_{a,x}\) the coefficient at \(\lambda_i=0,\lambda_k>0\) is \(a x^{a-1}/(c_{a,x}\lambda_k)\). Define the deficit
\[
 \Delta_{a,\boldsymbol x}(\rho)
      =\sum_j{\cal J}_{G_{a,x_j}}(\rho,R_j)-{\cal D}.
\]
We claim
\[
 \Delta_{a,\boldsymbol x}(\rho)\ge0,\qquad 0<a\le1/2.
 \tag{10}
\]
There is no independence assumption on \(\rho\). In the finite-sector computations, use the actual annihilators, allowing a one-number enlargement for matrix entries. Direct substitution yields
\[
 {\cal J}_{G_{a,x_j}}(\rho,R_j)
 =\frac{a x_j^{a-1} E_j+b x_j^a(E_j+1)-T_j}{c_{a,x_j}},
 \quad T_j=\operatorname{Tr}(a_j\rho^a a_j^\dagger\rho^{1-a}).
 \tag{11}
\]
The \(+1\) uses the full commutation relation. In particular the deficit is continuous on the finite-sector state space. With \(n_x=x/(1-x)\), \(s_x=-\log(1-x)+L n_x\), \(f_{a,x}=(x^a-x)/(1-x)\), (10) is equivalent to
\[
 \sum_j (T_j-E_j-f_{a,x_j})/c_{a,x_j}\le S-\sum_j s_{x_j}.
 \tag{12}
\]
Indeed \(b x^a=f_{a,x}-c_{a,x} L n_x\). A useful invariance is that in the definition of \(\Delta\) we can replace each \(a_j\) by \(a_j-\zeta_j I\), provided the corresponding \(E_j\) is also replaced by its shifted value. Only the diagonal entries change in the spectral expression, and \((1-x)^2G_{a,x}(1)=L\).

For attribution, the one-mode specialization of (12) is the inequality in [2, Theorem 3.1, (3.1)–(3.3)] with their \(z=x^a\), \(\mu(z,a)=-c_{a,x}\). The moving exponent in (13)–(16) reparametrizes [2, §4.1, especially (4.23)], \(da/dt=\mu(z(t),a(t))\), mode by mode using a common exponent. Neither that one-mode inequality nor the moving-exponent method is new.

#### The Hilbert anchor

Here are the exact earlier results used for (10) at \(a=1/2\). The one-mode unweighted \(2\to q\) norm for loss is attained on geometric inputs by [2]. These norms multiply for arbitrary nonidentical modes by [3, Supplemental Theorem S3, (S20)], using the **Hilbert-space Gaussian map**, not just that paper's \(1\to q\) channel corollary. In detail, vectorize \(X=(X_{ik})\) as a vector with coefficients \(X_{ik}\) in a doubled Fock space. The vectorized loss map is bounded in Hilbert norm (for example by the known \(2\to2\) bound [4], or interpolation between trace and operator norm). On unnormalized coherent vectors \(e(u)\otimes e(v)\) it sends
\[
 e(u)\otimes e(v)\ \longmapsto\
 e^{(1-\lambda)uv}\ e(\sqrt\lambda\,u)\otimes e(\sqrt\lambda\,v).
\]
This follows from the loss Kraus expansion and is a Gaussian kernel in the sense of [3, SI]. Its output coefficient operator in the row/column splitting is exactly \(E_\lambda X\). The multiplicativity in (S20), at order \(q/2\), therefore gives this Hilbert-input assertion with the ordinary Schatten norms. Thus the \(p=2\) Hilbert norm multiplicativity and its \(q=2\) adjoint counterpart are prior consequences of (S20), not new claims here. For identical modes there is an alternative fixed-temperature route using Wu and Beigi–Mehrabi [5,6].

For later use, the one-mode thermal ratio for \(p\to q\) is the factor in (1), by \(E_\lambda R_r=R_s/[1-(1-\lambda)r]\). Its logarithmic derivative has the sign of \(1-\lambda+\lambda s^{q-1}-r^{p-1}\), by differentiation. For \(q>p>1\) this expression starts positive, ends at zero, and has exactly one interior zero: the ratio of the two positive derivatives in \(\lambda s^{q-1}-r^{p-1}\) is proportional to \(r^{q-p}/[1-(1-\lambda)r]^q\), strictly increasing from zero to \((q-1)/(p-1)>1\). The thermal ratio tends to zero at \(r\uparrow1\).

For any initial \(p>1\), pick \(r_j=x_j^{1/p}\), and vary the common exponent \(u\) upwards from \(p\). Define loss times \(t_j(u)\), starting at zero, by
\[
 s_j(u)=\frac{e^{-t_j(u)} r_j}{1-(1-e^{-t_j(u)})r_j},\qquad
 h_u(s_j(u))=h_p(r_j),\qquad h_u(s)=\frac{s-s^u}{1-s}.
 \tag{13}
\]
The scalar \(h_u\) increases from zero to \(u-1\) in \(s\) and increases with \(u\) at fixed \(s\). Thus the path exists smoothly for all finite \(u\ge p\). Equation (13) is exactly (2) with \(q=u\) and \(\lambda_j=e^{-t_j(u)}\). With \(x_j(u)=s_j(u)^u\), differentiation using \(ds_j/dt_j=-s_j(1-s_j)\) gives
\[
 \dot t_j(u)=1/[u^2 c_{1/u,x_j(u)}].
 \tag{14}
\]
For any nonzero positive finite-sector \(X\) set \(Y_u=(\bigotimes_j E_{e^{-t_j(u)}})X\), \(\rho_u=Y_u^u/\operatorname{Tr}Y_u^u\). Differentiating the power norm gives
\[
 \frac{d}{du}\log\|Y_u\|_u
   =\sum_j\dot t_j(u)(T_j-E_j)- S(\rho_u)/u^2,
 \tag{15}
\]
where the quantities on the right use \(\rho_u\) and \(a=1/u\). The loss generator is \(a_j Y a_j^\dagger-\{a_j^\dagger a_j,Y\}/2\). Formula (15) also holds at zero eigenvalues since \(u>1\); for the thermal product \(X=\bigotimes R_{r_j}\) it follows directly by differentiating the geometric norm and has \(T_j-E_j=f_{a,x_j(u)}\) and \(S=\sum_j s_{x_j(u)}\). Thus the derivative of the log norm relative to the thermal log norm is **exactly**
\[
 -\Delta_{1/u,\boldsymbol x(u)}(\rho_u)/u^2 .
 \tag{16}
\]
At \(p=2\), compare the two ratios from \(u=2\) to \(u=2+\epsilon\) by the Hilbert anchor above, using that (13) selects the one-mode maximizing thermal parameters. Taking the right derivative at \(2\), with \(X=\rho^{1/2}\), proves (10) at \(a=1/2\). There is no use of the unknown same-side norm here.

### 4. Monitoring and transport of (10)

#### 4.1 Quadratic data processing

For a normalized completely positive instrument with Kraus family \(K_z\) and measure \(d\mu(z)\), \(\int K_z^\dagger K_z\,d\mu=I\), put
\[
 p_z=\operatorname{Tr}K_z\rho K_z^\dagger,\quad
 \rho_z=K_z\rho K_z^\dagger/p_z,\quad R_z=K_z R K_z^\dagger/p_z .
\]
For the instruments used below \(p_z>0\). Then
\[
 \int p_z {\cal J}_{G_{a,x}}(\rho_z,R_z)\,d\mu(z)
       \le {\cal J}_{G_{a,x}}(\rho,R).
 \tag{17}
\]
Indeed the identity \(t^a=(\sin\pi a/\pi)\int_0^\infty t u^{a-1}/(t+u)\,du\) gives
\[
 G_{a,x}(t)=\frac{\sin\pi a}{\pi c_{a,x}}
       \int_0^\infty \frac{u^a\,du}{(u+x)^2(t+u)}.
\]
For \(G(t)=(t+u)^{-1}\) the quadratic form is the supremum over matrices \(B\) of
\(2\Re\operatorname{Tr} B^\dagger R-
  \operatorname{Tr}\rho(B^\dagger B+u BB^\dagger)\).
For a field of test matrices \(B_z\), use Schwarz for the unital CP map \(B_\bullet\mapsto\int K_z^\dagger B_z K_z\,d\mu\) to obtain the bound. The integrated supremum is obtained in the limit by regularizing the denominator \(\lambda_k+u\lambda_i\) with an added positive scalar and truncating the test field; equivalently take a countable dense family and the measurable best among its first \(n\) elements including zero. The finite-sector instruments preserve the enlarged finite sector, so this argument requires no unbounded Kraus calculus. Tonelli gives (17).

#### 4.2 The instrument

Use the product probability measure \(d\mu(z)=e^{-|z|^2}d^{2d}z/\pi^d\), and
\[
 K_z=\bigotimes_{j=1}^d \eta_j^{N_j/2}
                 \exp(\sqrt{1-\eta_j}\,\bar z_j a_j),
 \qquad 0<\eta_j\le1 .
\]
The Gaussian integral of the Kraus action is ordinary product loss, by expansion and \(\int\bar z^m z^n e^{-|z|^2}d^2z/\pi=\delta_{mn} n!\). In particular it preserves trace. If \(y_j=\eta_j x_j\), then
\[
 (a_j-\zeta_j)\rho_z-y_j\rho_z(a_j-\zeta_j)
 =\sqrt{\eta_j}\,K_z R_j K_z^\dagger/p_z,\qquad
 \zeta_j=\frac{\sqrt{\eta_j(1-\eta_j)}x_j z_j}{1-y_j}.
 \tag{18}
\]
This follows from \(aK=\sqrt\eta K a\), \(K a^\dagger=\sqrt\eta\,a^\dagger K+\sqrt{1-\eta}\bar z K\). These identities on finite number vectors suffice, with the one-number enlargement as above. No physical feedback is required; the subtraction is just the shift invariance of the deficit.

For a single mode stepped by \(\eta=e^{-h}\) with the others unchanged, the shifted mean energy after averaging is
\[
 {\bf E}\operatorname{Tr}\rho_z(a-\zeta)^\dagger(a-\zeta)
 =\frac{\eta(1-x)^2 E+\eta(1-\eta)x^2}{(1-\eta x)^2}.
 \tag{19}
\]
Here \({\bf E}\) integrates \(p_zd\mu\); the unshifted energy is \(\eta E\), \({\bf E}|z|^2=1+(1-\eta)E\), and \({\bf E}\bar z\operatorname{Tr}a\rho_z=\sqrt{\eta(1-\eta)}E\), all by the Kraus expansion. Different modes can be stepped simultaneously; (19) still uses the marginal input energy.

For \(\rho\) faithful on the finite sector, the corresponding entropy derivative is
\[
 \left.\frac{d}{dh}\right|_{0+}{\bf E} S(\rho_z)
   =-\sum_{\lambda_i>0,k}
       \lambda_i F(\lambda_k/\lambda_i)|a_{ik}|^2
       +|\operatorname{Tr}\rho a|^2.
 \tag{20}
\]
To see this, expand the unnormalized state \(\sigma_z=K_z\rho K_z^\dagger\) in \(\sqrt h\). The first coefficient is \(\bar z a\rho+z\rho a^\dagger\); the averaged second coefficient is the loss generator. Use the Taylor formula on the finite sector for \(-\operatorname{Tr}\sigma_z\log\sigma_z+p_z\log p_z\). The generator contribution inside the sector is
\(\sum_{ik}\lambda_k\log(\lambda_k/\lambda_i)|a_{ik}|^2\).
The entropy Hessian contributes
\(-\sum_{ik}\lambda_k^2
 (\log\lambda_k-\log\lambda_i)/(\lambda_k-\lambda_i)|a_{ik}|^2\),
using the divided difference for the derivative of the logarithm (immediate from its resolvent integral). The scalar normalization contributes the squared mean. Combining proves (20); adding the columns outside the sector changes nothing by \(F(0)=0\). For simultaneous changes, the derivatives add, since the independent records have zero cross moments.

Hence for a single mode stepped at unit rate, using shifted energy in the output relative entropy,
\[
 \left.\frac{d}{dh}\right|_{0+}{\bf E}{\cal D}_{\rm shifted}
   =-\sum_{\lambda_i>0,k}
       \lambda_i\psi_x(\lambda_k/\lambda_i)|a_{ik}|^2-|m|^2.
 \tag{21}
\]
Indeed (19) has derivative \(-(1+x)E/(1-x)+x^2/(1-x)^2\); the reference logarithm increases at speed one, while \(-\log(1-y)\) has derivative \(-x/(1-x)\). Use \(F(x)-xF'(x)=x/(1-x)-x^2 L/(1-x)^2\) and \(\sum_{ik}\lambda_i |a_{ik}|^2=E+1\), including the extra columns.

#### 4.3 The characteristic and a retained remainder

Start at any \(a_0<1/2\) and \(L_{j,0}>0\), and use a common auxiliary time \(s\in[0,T]\), \(T=1/2-a_0\):
\[
 a(s)=a_0+s,\quad b(s)=1-a(s),\quad
 L_j(s)=L_{j,0}(1-a_0)/b(s),\quad
 x_j(s)=e^{-L_j(s)},\quad \gamma_j(s)=L_j(s)/b(s).
\]
For a step from \(s\) to \(s+h\) take \(\eta_j=x_j(s+h)/x_j(s)\); the first-order loss rates are \(\gamma_j(s)\). For a state \(\rho\) at time \(s\) write
\[
 V_j(\rho)=
 {\cal J}_{H_{a,x_j}}(\rho,a_j\rho-x_j\rho a_j)
        -|m_j|^2 .
\]
For faithful finite-sector states all its contributing entries have \(\lambda_i>0\); by (5) and Cauchy–Schwarz on the diagonal \(V_j\ge0\). More precisely it equals
\[
 V_j(\rho)={\cal J}_{H_{a,x_j}}
   (\rho,a_j\rho-x_j\rho a_j-(1-x_j)m_j\rho).
 \tag{22}
\]
In fact on diagonal entries the coefficient times \((1-x_j)^2\lambda_i^2\) equals \(\lambda_i\).

Use (17),(18) with the **new** kernel \(G_{a(s+h),x_j(s+h)}\). The averaged new shifted quadratic term is at most
\(\eta_j{\cal J}_{G_{a(s+h),x_j(s+h)}}(\rho,R_j)\), with \(R_j\) at the old parameters. At \(h=0\) this bound is equality. Differentiating this upper bound and subtracting (21), the upper right derivative of the expected new deficit is at most
\[
 -\sum_j\gamma_j(s)V_j(\rho).
 \tag{23}
\]
In particular the coefficient of \(\partial_a G\) before factoring out \(-\gamma_j\) is \(1\), explaining precisely the \(b/L\) in (4). The diagonal contribution of the scalar normalization in (21) is essential here.

The monitored processes concatenate: the product of successive Kraus operators equals one with the product transmissivity and a normalized linear combination of the two Gaussian records. In each mode the combined coefficient of \(a\) in the exponential is \(\sqrt{1-\eta_1}\bar z_1+\sqrt{\eta_1(1-\eta_2)}\bar z_2\); the squared normalization is \(1-\eta_1\eta_2\). The branch probabilities multiply to the trace of the combined output. Thus the conditional state at time \(s\), denoted \(\rho^{(s)}\), can be obtained directly using \(K_z\) with \(\eta_j=x_j(s)/x_j(0)\), retaining the law \(p_z\,d\mu\).

For clarity on the integration of (23), on a fixed finite sector the Kraus matrices in the record variables are polynomials of bounded degree. On compact parameter intervals with all \(\eta_j\) bounded away from zero their inverses are also polynomials with uniformly bounded coefficients, by the finite nilpotent exponential formula. Consequently for a faithful initial matrix the inverses of normalized branch states grow at most polynomially in the records. Derivatives up to third order in \(\sqrt h\) of the new unnormalized branch state and its inverse have the same polynomial bounds for small \(h\), including at zero (use the smooth signed extension of \(\sqrt{1-\eta_j(s,s+h)}\) in \(\sqrt h\)). Derivatives of the trace entropy in that expansion admit polynomial bounds by the logarithm resolvent integral and the lower spectral bounds. This gives an integrated Taylor remainder \(O(h^{3/2})\), uniformly in \(s\), including when averaged over the preceding record. Differentiation of the quadratic upper bound only varies scalar coefficients: \((t-x)^2G_{\tilde a,\tilde x}(t)/(1+t)\) and its first two parameter derivatives are uniformly bounded on these compact parameter intervals, by the smooth extension at \(t=\tilde x\), and the power formula at zero and infinity. Here the untilded parameter is held fixed. The same estimates give continuity of the averaged \(V_j\) by finite-dimensional functional calculus. Thus summing the step estimates over a partition and letting the mesh vanish gives
\[
 \Delta_{a_0,\boldsymbol x(0)}(\rho)\ \ge\
 {\bf E}\Delta_{1/2,\boldsymbol x(T)}(\rho^{(T)})
 +\int_0^T\sum_j\gamma_j(s)\,{\bf E}V_j(\rho^{(s)})\,ds.
 \tag{24}
\]
The terminal term is nonnegative by the Hilbert anchor. This proves (10) on faithful finite-sector states; continuity by (11) proves it on all finite-sector states.

### 5. Sharp norms, passage to the full space and rigidity

Fix \(2<p<q<\infty\), all \(0<\lambda_j<1\), and choose the unique interior \(r_j\) from (2). The path (13) ends at the specified channels. Integrating (16) with (10) gives (1) as an upper bound for positive finite-sector inputs. The constant is attained on the thermal product. Finite number compressions are dense in \(S^p\), including in its positive cone; for general operators use the CP block argument below. The bounded extension agrees on trace class with the physical channel by trace-norm approximation. All loss maps along this path are bounded \(S^p\to S^u\) by the same argument (or the known equal-exponent bound followed by inclusion).

#### Positive equality

Let \(X\ge0\) in \(S^p\), \(X\ne0\), give equality. Choose positive matrices \(X_n\) faithful on total number \(\le n\), zero off it, converging in \(S^p\) to \(X\). These can be obtained by compression and adding a positive scalar on the compressed space of vanishing \(S^p\) norm. The output \(Y_{n,u}\) along (13) is faithful there by the no-loss Kraus term. The integrated deficits in (16) tend to zero by convergence of the endpoint norms. By (24), so does the double integral in \(u,s\) of its nonnegative remainder divided by \(u^2\), where \(p<u<q\), \(0<s<1/2-1/u\); the monitoring starts at \(\rho_{n,u}=Y_{n,u}^u/\operatorname{Tr}Y_{n,u}^u\), with \(a_0=1/u,\ x_j(0)=s_j(u)^u\).

At fixed interior \(u\), \(Y_{n,u}\to Y_u\) in \(S^u\), with \(Y_u\ne0\) by the injective no-loss Kraus operator. Thus \(\rho_{n,u}\to\rho_u\) in trace norm. Indeed operator-norm convergence gives weak convergence of the positive powers, while their traces converge by norm convergence. Finite-rank compression and Cauchy–Schwarz on the off-diagonal blocks then give trace-norm convergence. For fixed interior \(s\) and record \(z\), all monitoring transmissivities lie in \((0,1)\). Both \(K_z\) and \(a_j K_z\) are bounded on full Fock space: on unnormalized coherent vectors
\[
 K_z^\dagger e(v)=e(\sqrt{\boldsymbol\eta}\,v+
                      \sqrt{1-\boldsymbol\eta}\,z),
 \tag{25}
\]
with componentwise products. For instance \(K_z^\dagger\) is Hilbert–Schmidt by integrating the squared norm on normalized coherent vectors, a Gaussian integral with leading exponent \(-\sum_j(1-\eta_j)|v_j|^2\); the same test for \(K_z^\dagger a_j^\dagger\) adds only a polynomial factor by differentiating (25). Equivalently these bounds follow first for finite matrix coefficients and then by monotone summation using the coherent resolution of identity. The range in (25) contains every coherent vector up to normalization, so \(K_z\) is injective, and the limiting branch probabilities are strictly positive. Conditional states, their left products by \(a_j\), and their right products by \(a_j\) therefore converge in trace norm; for the right products use boundedness of \(a_j^\dagger K_z\) by the number commutation relation.

For fixed interior parameters, \((1+t)H_{a,x}(t)\) is bounded below by a strictly positive scalar: use (5), positivity at zero, and (6) at infinity, where the limit is \([B(\infty)-B(L)]/D>0\). Hence (22) bounds from below a positive multiple of the squared Hilbert–Schmidt norm of
\[
 a_j\sigma-x_j(s)\sigma a_j-(1-x_j(s))(\operatorname{Tr}\sigma a_j)\sigma
 \tag{26}
\]
for \(\sigma=\rho_{n,u}^{(s)}\), since \(\lambda_i+\lambda_k\le2\). The constant may depend on \(u,s,j\), not on \(n,z\), and may for instance be chosen measurably by taking an infimum over rational \(t>0\). Fatou's lemma applied using \(du\,ds\,d\mu(z)\) with the branch probabilities in the integrand forces (26) to vanish for the limiting monitored state for almost every interior triple \(u,s,z\), simultaneously in all modes. Fix such a triple. No moment assumption on \(X\) or on the unmonitored \(Y_u\) has been used.

A state with (26) zero is a displaced thermal product. Indeed, displace by minus its vector of means; then \(a_j\sigma=x_j(s)\sigma a_j\). The number matrix entries satisfy
\(\sqrt{i_j+1}\,\sigma_{i+e_j,k}=x_j(s)\sqrt{k_j}\,\sigma_{i,k-e_j}\),
with zero at negative indices. This and its adjoint give exactly the product geometric diagonal. To undo the conditioning, use (25): the unnormalized coherent diagonal \(\langle e(v),\sigma e(v)\rangle\) is a positive constant times
\(\exp(\sum_j x_j(s)|v_j|^2+2\Re(\ell^\dagger v))\)
for some vector \(\ell\). Up to the branch scalar, this equals the coherent diagonal of \(\rho_u\) evaluated at the affine argument in (25). That affine map is onto and \(x_j(s)/\eta_j=x_j(0)\), so \(\rho_u\) is a displaced product at the starting parameters. Here any linear term can be obtained by displacement since each base is less than one, and the coherent diagonal determines all matrix entries by power series. Taking the \(u\)-th root shows that \(Y_u\) is a scalar times the corresponding displaced product with bases \(s_j(u)\).

Finally loss is injective on \(S^p\) for positive transmissivities. One way to check even this full-space assertion is to test against \(W_f=\int f(\xi)W(\xi)d^{2d}\xi\) for \(f\) smooth and compactly supported, with \(W\) the Weyl representation. The adjoint maps these tests onto themselves since it rescales the arguments by the nonzero \(\sqrt{\eta_j}\) and multiplies by a nowhere vanishing Gaussian. These tests are trace class and separate bounded operators: in the Schrödinger representation their kernels are Schwartz by a partial Fourier transform and an invertible linear coordinate change. Conversely every Schwartz kernel has a Schwartz symbol by the inverse transformation; smooth compact cutoffs converge in Schwartz topology. This convergence implies trace-norm convergence by factoring a sufficiently large inverse power of \(1+N_{\rm tot}\) on the left (Hilbert–Schmidt) and applying the positive power to the kernels (still converging in Hilbert–Schmidt norm). In particular the tests approximate all finite Fock matrix units. The adjoint pairing agrees with the extended loss by density. Injectivity and the displacement covariance \(E_\eta(D_z X D_z^\dagger)=D_{\sqrt\eta z}E_\eta(X)D_{\sqrt\eta z}^\dagger\) give (3) for positive inputs, and conversely such inputs attain equality.

#### All operators and the adjoint channels

For the tensor loss \(\Phi\) and polar decomposition \(X=U|X|\), applying complete positivity to the two-by-two positive block with diagonal \(|X^*|,|X|\) and upper off-diagonal \(X\) gives
\[
 Y=\Phi(X)=B^{1/2}T A^{1/2},\qquad
 A=\Phi(|X|),\quad B=\Phi(|X^*|),\quad \|T\|_\infty\le1 .
\]
Indeed positivity gives the bounded sesquilinear form on the two square-root ranges by Cauchy–Schwarz. This holds first on finite sectors and then by norm limits. Schatten Hölder bounds \(\|Y\|_q\) by \(\sqrt{\|A\|_q\|B\|_q}\), proving the unrestricted upper bound.

In case of equality both positive inputs are maximizers, hence by the preceding proof are faithful displaced thermal products of the same scale; \(U\) is unitary. The two outputs \(A,B\) are faithful trace-class operators of equal \(q\)-norm. Equality requires \(T\) unitary: from Hölder it requires both \(\|T A^{1/2}\|_{2q}=\|A^{1/2}\|_{2q}\) and \(\|B^{1/2}T\|_{2q}=\|B^{1/2}\|_{2q}\). Positive order and faithfulness then give \(T^\dagger T=TT^\dagger=I\) (ordered compact positive operators with equal finite Schatten norm coincide, by eigenvalue monotonicity and strictness, here also by equality of their traces). It also gives \(B=TAT^\dagger\). For clarity, put \(C=T^\dagger B T\); equality means \(\|C^{1/2}A^{1/2}\|_q=\sqrt{\|C\|_q\|A\|_q}\). Take a unit \(S^{q'}\) norming functional \(Z\) for \(C^{1/2}A^{1/2}\) in the pairing \(\operatorname{Tr}Z^\dagger C^{1/2}A^{1/2}\). Hölder with \(1/(2q)'=1/q'+1/(2q)\) shows that \(Z A^{1/2}\) norms \(C^{1/2}\) up to its forced scale, and \(C^{1/2}Z\) norms \(A^{1/2}\) up to that same scale. By uniqueness of the Schatten norming functional, these are a common positive constant times \(C^{q-1/2}\) and \(A^{q-1/2}\), respectively. Multiplying by the other factor gives \(C^q=A^q\), as claimed.

Thus \(Y=T A\). With loss Kraus operators \(K_\nu\),
\[
 \sum_\nu(K_\nu U-TK_\nu)|X|(K_\nu U-TK_\nu)^\dagger=0.
\]
The expansion is valid in trace norm since \(|X|\) is now trace class. Faithfulness implies \(K_\nu U=T K_\nu\) for every \(\nu\). The positive injective \(K_0=\bigotimes_j\lambda_j^{N_j/2}\) gives \(U^\dagger K_0^2 U=K_0^2\), hence \(U=T\). It preserves each eigenspace of \(K_0\), all finite-dimensional since all \(\lambda_j<1\); the vacuum eigenspace is simple. Since \(K_{e_j}=\sqrt{1-\lambda_j}\,K_0 a_j\), \(U\) commutes with all \(a_j\) on finite number vectors. The same holds for their adjoints by unitarity and the finite-sector core, so \(U\) is scalar by generation from vacuum. This proves (3).

The physical adjoint relation \(A_\kappa=\kappa^{-1}E_{1/\kappa}^\dagger\) follows from the loss and amplifier Kraus formulas [2]. Ordinary Schatten duality gives the amplifier assertion. For the equality statement, every extremizer of the adjoint must norm the image under the original map of a primal extremizer: take the norming vector for its adjoint image and use equality in the dual inequalities. Conversely the norming functional of the image of any primal extremizer maximizes the adjoint. Since \(1<p<q<\infty\), these norming vectors are unique after phase and normalization. For (3) the output bases are \(s_j\) and its norming functional has bases \(s_j^{q-1}\), with arbitrary displacements because all transmissivities are positive. This completes the proof.

### Sources and boundary of the claim

[1] G. De Palma, D. Trevisan, V. Giovannetti, L. Ambrosio, *Gaussian optimizers for entropic inequalities in quantum information*, [arXiv:1803.02360, Conjecture V.4, Remark V.6](https://arxiv.org/html/1803.02360). V.4 concerns identical one-mode attenuators or amplifiers with arbitrary thermal environment; V.6 describes a still broader extension.

[2] G. De Palma, D. Trevisan, V. Giovannetti, *The one-mode quantum-limited Gaussian attenuator and amplifier have Gaussian maximizers*, Ann. Henri Poincaré 19 (2018), [arXiv:1610.09967v2](https://arxiv.org/pdf/1610.09967v2). We use the one-mode norm, adjoint relation and standard loss/amplifier formulas, not a multimode same-side assertion.

[3] Y. Gao and G. Adesso, *Gaussian Is All You Need: Rényi Optimizers and Optical Channel Simulation*, [arXiv:2611.33955v1, Supplemental Material SI, (S20), Theorem S3](https://arxiv.org/html/2611.33955). This is used at the Hilbert-input anchor, not as a theorem on general input powers.

[4] R. L. Frank and E. H. Lieb, *Norms of quantum Gaussian multi-mode channels*, [arXiv:1704.08720](https://arxiv.org/abs/1704.08720), equal-exponent norms.

[5] J. Wu, *Sharp Logarithmic Sobolev Inequalities for q-Araki-Woods Ornstein-Uhlenbeck Semigroups*, [arXiv:2610.33686v1](https://arxiv.org/html/2610.33686v1), Proposition 3.3. [6] S. Beigi and H. Mehrabi, *From Qubit Tensorization to Gaussian Optimizers in Bosonic Systems*, [arXiv:2610.28902v1](https://arxiv.org/html/2610.28902v1), Theorem 5. These provide the alternative identical-mode route for identical modes.

Related antecedents: S. Beigi and S. Rahimi-Keshari, [*A meta logarithmic-Sobolev inequality for phase-covariant Gaussian channels*, arXiv:2311.09572](https://arxiv.org/abs/2311.09572); OpenAI, [*The entropy photon-number inequality*](https://github.com/openai/math/blob/main/preprints/The-entropy-photon-number-inequality-September-24-2026/paper.pdf), 24 September 2026. Entropic constrained minima and the \(1\to q\) and \(p=q\) norms are distinct from the two same-side norm regions here. The new argument is the moving-exponent monitored comparison, including its scalar kernel bound.

