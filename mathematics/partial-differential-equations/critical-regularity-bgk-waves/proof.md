# Critical-regularity BGK waves for the periodic Vlasov–Poisson equation

**Felix Dongting Fei**  
December 17, 2026; scope and attribution clarification December 24, 2026

**Abstract.** At the critical index \(s=1+1/p\), \(1<p<\infty\), we prove density of periodic BGK waves in \(B^s_{p,q}\) for finite \(q>1\) and in both standard fractional Sobolev conventions, with prescribed speed and minimal period. In \(B^s_{p,1}\), accumulation at an admissible homogeneous background occurs precisely at real neutral dielectric zeros of spatial harmonics; the constructed wave at harmonic \(m\) has minimal period \(T/m\). For strictly Penrose-stable Schwartz backgrounds only, a separate construction gives critically close waves of prescribed speed and minimal period \(T\) that are linearly stable up to modulation for neutral perturbations of that same period with the velocity decay required by Bian–Grenier–Huang–Pausader. It also covers \(q=\infty\) in this narrower setting.

Part I treats critical density without a stability hypothesis. Part II treats the endpoint with Besov summability one; its existence proof uses Part I. Part III uses the marginal bifurcation and linear modulation theorem of Bian, Grenier, Huang and Pausader to obtain same-period linear stability for a narrower target class. Section and equation numbers are local to each part.

## Part I: Arbitrarily small periodic BGK waves at the critical Sobolev index

### 1. Statement and scope

Use the one-dimensional electrostatic electron Vlasov–Poisson equations with unit fixed ion density, in the normalization of Lin–Zeng [LZ]:
\[
 f_t+v f_x-Ef_v=0,\qquad
 E_x=1-\int_{\mathbb R} f(x,v)\,dv,\qquad \int_0^T E(x)\,dx=0 .
 \tag{1}
\]
Let \(\mathcal C_T=(\mathbb R/T\mathbb Z)\times\mathbb R\). Write \(\|F\|_{L^1_2(\mathcal C_T)}=\int_0^T\int_{\mathbb R}(1+v^2)|F(x,v)|\,dv\,dx\), with the corresponding notation on \(\mathbb R\). For \(1<p<\infty\), set \(s=1+1/p\). All spaces are inhomogeneous.

**Theorem.** Let \(X\) denote any of \(B^s_{p,q}\) with \(1<q<\infty\), the Bessel-potential space \(H^{s,p}=F^s_{p,2}\), or the fractional difference-quotient Sobolev space \(W^{s,p}=B^s_{p,p}\). Suppose \(f_0\in X(\mathbb R)\), \(f_0\ge0\), \(\int f_0=1\), and \(\int v^2 f_0(v)\,dv<\infty\). For every prescribed \(T>0\), \(c\in\mathbb R\), and \(\varepsilon>0\), (1) has a classical traveling solution \((F(x-ct,v),E(x-ct))\) of minimal spatial period \(T\), with \(F>0\), \(E\not\equiv0\), and
\[
 \|F-f_0\|_{X(\mathcal C_T)}+\|F-f_0\|_{L^1_2(\mathcal C_T)}<\varepsilon .
 \tag{2}
\]
The profiles can be taken smooth with rapid velocity decay. In particular the distribution has total mass \(T\), the required neutrality; (2) bounds the error in energy, not an asserted equality of kinetic energies.

This supplies the equality \(s=1+1/p\) in the quantifiers of [LZ, Theorem 1 and (2)], in both standard fractional Sobolev conventions. That theorem and its stable-side Theorem 2 used strict inequalities; the present assertion is not attributed to a separately stated conjecture by those authors. At \(p=2\), the result gives explicit exact nondecaying electric fields in every \(H^{3/2}\) (even with the mass–energy error included) neighborhood of each finite-energy homogeneous equilibrium. Thus a statement of nonlinear electric-field damping for all data of sufficiently small size in that norm is false, including around a Maxwellian. There is no claim here about stability of the new waves, their basins, other invariant structures, or damping in stronger norms.

### 2. A critical dyadic calculation

Use a fixed smooth nonhomogeneous Littlewood–Paley partition \((\Delta_j)_{j\ge0}\) on \(\mathbb R\), with annular blocks for \(j\ge1\), and its radial counterpart on the cylinder. Denote the annular frequency size by \(2^j\). The Besov norm is the \(\ell^q\) norm of \(2^{js}\|\Delta_j u\|_p\); on the cylinder use frequencies \((2\pi m/T,\xi)\). The lift of any homogeneous velocity function has exactly the same blocks as in one dimension (choose consistent cutoffs), and its norms gain a factor \(T^{1/p}\). Likewise for \(F^s_{p,2}\), using its \(L^p(\ell^2)\) norm. For \(q_0=\min(p,2)>1\), \(B^s_{p,q_0}\hookrightarrow F^s_{p,2}\): if \(p\le2\), apply pointwise \(\ell^2\le\ell^p\) and integrate; if \(p\ge2\), use the triangle inequality in \(L^{p/2}\) after squaring. We use also \(W^{2,p}\hookrightarrow X\) for \(s<2\); indeed the \(L^p\) norm of block \(j\ge1\) is bounded by \(C 2^{-2j}\) times the \(L^p\) norm of the ordinary Laplacian, by a uniformly \(L^1\)-bounded annular multiplier. The low block is bounded by the \(L^p\) norm itself. These multiplier bounds on the cylinder follow by periodizing the corresponding Euclidean convolution kernels in \(x\). Using restriction to one spatial period also gives the local-interval Sobolev norm if that convention is chosen.

Fix \(\psi\in C_c^\infty(\mathbb R)\) and a fixed smooth multiplier \(a\) with bounded derivatives up to two on the relevant compact supports (in particular \(a=1\) is allowed). For integers \(n\ge1\) set
\[
 r_n=2^{-n},\qquad u_n(v)=a(v)r_n\psi(v/r_n).
\]
Uniformly in \(n\), the elementary \(L^p\) scaling and Leibniz rule give
\[
 \|u_n\|_p\le C r_n^s,\qquad
 \|u_n''\|_p\le C r_n^{s-2}.
\]
Consequently, with \(D_j\) denoting the weighted block norm,
\[
 D_j(u_n):=2^{js}\|\Delta_j u_n\|_p
 \le
 \begin{cases}
 C 2^{-s(n-j)}, &0\le j\le n,\\
 C 2^{-(2-s)(j-n)}, & j>n .
 \end{cases}
 \tag{3}
\]
The low-frequency estimate uses just the \(\Delta_j\) convolution \(L^1\) bound, including \(j=0\); the high estimate factors out the second derivative on the annulus. For any finitely supported coefficients \((d_n)\), the triangle inequality blockwise and convolution with the summable geometric columns in (3) give
\[
 \Big\|\sum_n d_n u_n\Big\|_{B^s_{p,q}}\le C\|(d_n)\|_{\ell^q}.
 \tag{4}
\]
In particular \(N^{-1}\sum_{n=1}^{N}u_n=O_X(N^{1/q-1})\) for the Besov exponent \(q>1\), and analogously using \(q_0\) for \(H^{s,p}\). Its uniform and \(L^1_2\) norms are \(O(1/N)\): the single summands have respectively bounds \(C r_n\) and \(C r_n^2\) on a fixed compact. Neither cancellation nor disjointness of Fourier supports is assumed in (3)–(4).

### 3. Approximation and exact tuning at the given resonance velocity

A Galilean change reduces to \(c=0\): first apply the construction to \(f_0(v+c)\), then replace \(v\) by \(v-c\) in the stationary profile. Derivatives and \(X\) norms are translation invariant, and \(1+(v+c)^2\le C_c(1+v^2)\). It suffices to make (2) arbitrarily small before the translation.

We can approximate \(f_0\) in \(X(\mathbb R)\cap L^1_2(\mathbb R)\) by strictly positive Schwartz densities \(g\) of mass one. To verify this with positivity, first convolve with a nonnegative compactly supported smooth approximate identity. This converges in \(X\) by continuity of translations (finite \(p,q\), or \(F^s_{p,2}\)) and in \(L^1_2\) by weighted translation continuity. For each fixed convolution, all integer derivatives lie in \(L^p\) and the second moment is finite. Cutting off with a growing smooth cutoff taking values in \([0,1]\) then converges in \(W^{2,p}\) (apply the product rule and derivative bounds on the tail) and \(L^1_2\). Finally add a small positive Gaussian and divide by the resulting mass, which tends to one. All resulting profiles are Schwartz. This procedure works as well for \(B^s_{p,1}\) if used separately.

**Flattening.** Take a smooth \(0\le\chi\le1\) identically one on \([-1,1]\) and supported in \([-2,2]\). Define
\[
 \chi_N(v)=N^{-1}\sum_{n=1}^N \chi(v/r_n),\qquad
 \widetilde g_N(v)=g(v)+\chi_N(v)[g(0)-g(v)] .
\]
This is a convex mixture of two positive values and is exactly constant for \(|v|<r_N\), not merely approximately even. The difference is (4) with \(\psi(z)=z\chi(z)\) and multiplier \(a(v)=[g(0)-g(v)]/v\) smoothly extended at zero. Thus \(\widetilde g_N\to g\) in \(X\) and \(L^1_2\). Its integral converges to one; after division by its integral it remains positive and constant near zero. Choose one of these normalized profiles \(g_1\), as close to \(g\) as needed, and now keep \(g_1\) fixed.

**Susceptibility.** For a smooth profile constant near zero write \(\Lambda(g)=\int_{\mathbb R}g'(v)/v\,dv\); the integral is absolutely convergent for Schwartz data. Fix a nonzero nonnegative smooth \(\psi\) supported in \(1<|v|<2\), and for this step take
\[
 U_N(v)=N^{-1}\sum_{n=1}^N r_n\psi(v/r_n).
\]
Every summand has the same positive susceptibility:
\[
 \int_{\mathbb R}\frac{(r_n\psi(v/r_n))'}{v}\,dv
    =\int_{\mathbb R}\frac{\psi'(z)}{z}\,dz
    =\int_{\mathbb R}\frac{\psi(z)}{z^2}\,dz=:\lambda_*>0 .
 \tag{5}
\]
Its mass is \(r_n^2\int\psi\), hence \(M_N=\int U_N=O(1/N)\). Fix a smooth compactly supported unit-mass bump \(w\) away from zero. The function \(B_N=U_N-M_Nw\) has zero mass, is zero in a neighborhood of zero (for every finite \(N\)), and tends to zero in \(X\), \(L^1_2\), and uniformly. But \(\Lambda(B_N)\to\lambda_*\) by (5). With \(k=2\pi/T\), set
\[
 g_2=g_1+\frac{k^2-\Lambda(g_1)}{\Lambda(B_N)}B_N .
 \tag{6}
\]
For large \(N\) the coefficient in (6) is defined and bounded, of either sign. The support of \(B_N\) lies in one fixed compact on which \(g_1\) has strictly positive minimum, so \(g_2>0\) for large \(N\). It is Schwartz, of mass one, constant on some neighborhood of zero, and \(\Lambda(g_2)=k^2\) exactly. It can be made arbitrarily close to \(g_1\) in both required norms. The indices used to flatten and to tune are chosen successively, not under any uniform bound on the derivatives or susceptibility of the intermediate \(g_1\).

### 4. Realization by a smooth exact wave of the prescribed minimal period

Here is the classical energy-orbit step, included to specify the sign, exact minimal period, and topology. It also applies independently to any positive Schwartz density \(g\) of mass one, constant near zero, with \(\Lambda(g)=k^2>0\). For \(z\ge0\) put \(G_\pm(z)=g(\pm\sqrt{2z})\). Since \(g\) is constant near zero, \(G_+\) and \(G_-\) share a common positive constant germ there; extend them by that constant for \(z<0\). For \(|y|\) sufficiently small define
\[
 H(y)=\int_{\mathbb R}G_{\operatorname{sgn}v}(v^2/2-y)\,dv-1 .
\]
The choice at \(v=0\) does not matter, since there is an open plateau for both signs near \((v,y)=(0,0)\). The integral is smooth near \(y=0\): on a bounded velocity range the integrands are uniformly smooth; as \(|v|\to\infty\) each fixed-order derivative is dominated by an integrable power because \(g\) is Schwartz. Direct differentiation at zero gives \(H(0)=0\) and \(H'(0)=-\Lambda(g)=-k^2\). For a small oscillation \(\phi\) of \(\phi''=H(\phi)\), put
\[
 F(x,v)=G_{\operatorname{sgn}v}\left(v^2/2-\phi(x)\right),\qquad E(x)=-\phi'(x).
 \tag{7}
\]
Both signs agree throughout a fixed strip about \(v=0\) for sufficiently small \(\phi\). Differentiation of (7), including this strip, gives \(vF_x-EF_v=0\) and \(E'=1-\int F\,dv\). This verifies the electron sign in (1). The spatial average of \(E\) vanishes by periodicity.

For completeness set \(V(y)=-\int_0^y H(w)\,dw\). It equals \(k^2 y^2/2+O(y^3)\). Near zero the map \(Y(y)=y\sqrt{2V(y)/(k^2 y^2)}\), smoothly filled at zero, is an increasing smooth local diffeomorphism with derivative one at zero and inverse \(\Psi\). For a small \(a>0\) the smooth potential has exactly two turning points \(\Psi(-a)\) and \(\Psi(a)\) at energy \(k^2 a^2/2\). Start Newton's equation at the upper turning point with zero derivative. The solution completes one full oscillation with minimal period
\[
 P(a)=\frac{2}{k}\int_{-a}^a\frac{\Psi'(u)}{\sqrt{a^2-u^2}}\,du
       \ \longrightarrow\ 2\pi/k .
 \tag{8}
\]
This follows from the first integral \((\phi')^2/2+V(\phi)=k^2a^2/2\) and the smooth nonzero acceleration at the two distinct turning points for \(a>0\). Between them \(\phi\) is strictly monotone in each leg. As \(a\to0\), \(\phi,\phi',\phi''\) are uniformly \(O(a)\), by the two turning points, energy, and the equation. A period of \(\phi'\) is a period of \(\phi\): their difference after translation would be constant, and iteration and boundedness make that constant zero. Thus \(E\) has the same minimal period, and it is nonzero.

To enforce exactly \(T=2\pi/k\), let \(b=P(a)/T\) and set
\[
 F_T(x,v)=bF(bx,bv),\qquad E_T(x)=b^{-1}E(bx).
 \tag{9}
\]
Then \(T\) is the minimum period of the pair. Directly,
\[
 v\partial_x F_T-E_T\partial_v F_T
   =b[(bv)F_x-EF_v](bx,bv)=0,\qquad
 E_T'(x)=1-\int F_T(x,v)\,dv ;
\]
the latter uses the factor \(b\) in the density and the change of variables \(w=bv\). \(E_T\) still has mean zero, so neutrality gives \(\int_0^T\int F_T\,dv\,dx=T\). There are no added ions, external field, or alteration of (1). Since \(b\to1\) and the oscillator tends to zero with its first two derivatives, (7)–(9) converge to \(g(v)\) in \(W^{2,p}(\mathcal C_T)\) and \(L^1_2(\mathcal C_T)\). Indeed the derivatives in \(x,v\) through order two converge at every fixed \((x,v)\); near \(v=0\) all expressions use the common germ, and for \(|v|\) large they are uniformly bounded by \(C_A(1+|v|)^{-A}\) for any fixed \(A\), using \(v^2/2-\phi(x)\asymp v^2\), bounded \(b,b^{-1}\), and the Schwartz bounds. The zero-field profile \(g\) is fixed while taking this small-oscillation limit, so the constants need not be uniform over the flattening and tuning approximations.

Apply this construction to \(g=g_2\), using the embeddings and the homogeneous lift from §2. With sequential error budgets in §§3–4, followed by the fixed Galilean change, this gives (2) with all stated quantifiers.

### 5. Relation to previous results and limits of the claim

- [LZ] Z. Lin and C. Zeng, *Small BGK waves and nonlinear Landau damping*, Commun. Math. Phys. 306 (2011), 291–331, [journal DOI](https://doi.org/10.1007/s00220-011-1246-5), [full author text](https://arxiv.org/html/1003.3005). Theorem 1, (2), Theorem 2, and the discussion immediately before §2 specify the strict-index regimes. The nonlinear part of the present construction starts from the same smooth, locally even, exactly resonant situation as the old Proposition 1, Case 3, notably (13)–(14). The old construction of a wave from that type of germ is not claimed as new. Their Remark 2 also discusses earlier conditional velocity selection by Holloway and Dorning, with positive principal-value susceptibility and periods near the corresponding linear resonance. The new point is simultaneous positive approximation and exact resonance adjustment in the critical norm, preserving an arbitrarily prescribed speed. A single rescale of a packet in (5) has critical norm of order one rather than tending to zero; the tolerable cost in (4) comes from averaging over arbitrarily many distinct dyadic bands.
- [HD] J. P. Holloway and J. J. Dorning, *Undamped plasma waves*, Phys. Rev. A 44 (1991), 3856–3868, [DOI](https://doi.org/10.1103/PhysRevA.44.3856). Earlier conditional phase-velocity bifurcation; see Lin–Zeng Remark 2. The critical-norm endpoint and arbitrary-background claims are distinct.
- [GL] Y. Guo and Z. Lin, *The Existence of Stable BGK Waves*, Commun. Math. Phys. 352 (2017), 1121–1152, [DOI](https://doi.org/10.1007/s00220-017-2873-2), [full text](https://arxiv.org/html/1605.01463). Their fixed-ion Theorem 2(ii), (14)–(17), starts with a smooth flat germ satisfying exact susceptibility and additional conditions to infer spectral stability. In particular the plateau is already an old structural choice, not a novelty claim here. That theorem does not supply the critical-norm approximation of an arbitrary, possibly stable nonresonant background at a prescribed velocity.
- [BGHP] D. Bian, E. Grenier, W. Huang and B. Pausader, *Stability and instability of small BGK waves*, [arXiv:2601.10030v3](https://arxiv.org/html/2601.10030v3). Lemma 1.1 analyzes the marginality of limits in a smoothly energy-parameterized class; Proposition 1.5 constructs curves at already marginal, generic germs under Definition 1.2 (also Appendix D.2–D.4 for non-even germs, in the indicated energy-profile topology); Remark 1.6(ii) explicitly cites [LZ] for weaker-topology approximation. Their results about geometry and linear stability in the energy-profile topology do not give (2) in the endpoint spaces around arbitrary data. The [same authors' HMF preprint](https://arxiv.org/html/2612.06658) studies a different force law with only the first spatial Fourier mode.
- [Hadžić–Moreno, journal article](https://doi.org/10.1007/s00023-026-01692-1) studies embedded eigenvalues and stability around specified BGK waves; [Weder, arXiv:2606.16194v2](https://arxiv.org/html/2606.16194v2) investigates stability/scattering about existing waves. These are not endpoint density statements.
- The result here is for 1D, fixed ion density, and the stated nonhomogeneous unweighted \(X\) norms with a separate weighted \(L^1\) requirement. It does not claim density in the full \(B^s_{p,\infty}\) space or \(B^s_{p,1}\), higher-dimensional VP, or any assertion on the full nonlinear evolution of generic data.



## Part II: Real dielectric zeros exactly characterize BGK accumulation in critical \(B^{1+1/p}_{p,1}\)

### 1. Classification

Use the 1D repulsive electrostatic Vlasov–Poisson equations for electrons with unit fixed ion density, on the cylinder \(\mathcal C_T=(\mathbb R/T\mathbb Z)\times\mathbb R\). In the frame of a traveling wave of speed \(c\), the profiles satisfy
\[
 (v-c)f_x-Ef_v=0,\qquad E_x=1-\rho,\qquad
 \rho(x)=\int_{\mathbb R}f(x,v)\,dv,\qquad \int_0^T E=0 .
 \tag{1}
\]
The equations on profiles may be read distributionally. Take \(1<p<\infty\), \(s=1+1/p\). Suppose \(f_0(v)\ge0\), \(\int_{\mathbb R}f_0=1\), \(\int v^2 f_0<\infty\), \(f_0\in B^s_{p,1}(\mathbb R)\). For \(m\ge1\) let \(k_m=2\pi m/T\), and write
\[
 \Lambda_0(c)=\operatorname{PV}\int_{\mathbb R}\frac{f_0'(v)}{v-c}\,dv,\qquad
 \mathcal Z_T(f_0)=
 \{c\in\mathbb R:f'_0(c)=0,\ \Lambda_0(c)=k_m^2\text{ for some integer }m\ge1\}.
 \tag{2}
\]
Here the principal value uses symmetric inner truncation and the tail limit; both \(f_0'\) and \(\Lambda_0\) are continuous, as is shown below. In particular (2) makes sense for the whole indicated Besov class.

**Theorem.**
1. For any sequence of \(T\)-periodic nontrivial traveling waves \((f_n,E_n,c_n)\) of (1) with \(f_n\ge0\), finite kinetic energy, \(E_n\not\equiv0\), and \(\|f_n-f_0\|_{B^s_{p,1}(\mathcal C_T)}\to0\), the speeds are bounded and every cluster point belongs to \(\mathcal Z_T(f_0)\). This assumes no bound or convergence of the kinetic energies and no structural ansatz on the waves.
2. Conversely, for every \(c\in\mathcal Z_T(f_0)\), let \(m\) be the unique harmonic index in (2) for that \(c\). For every \(\varepsilon>0\) there is a classical positive traveling wave of exactly this speed and minimal period \(T/m\), so it is \(T\)-periodic, with \(E\not\equiv0\) and
\[
 \|f-f_0\|_{B^s_{p,1}(\mathcal C_T)}
 +\iint_{\mathcal C_T}(1+v^2)|f(x,v)-f_0(v)|\,dv\,dx<\varepsilon .
 \tag{3}
\]

Thus for fixed \(T\), even allowing arbitrary speeds, there are waves in every critical Besov neighborhood if and only if there is a real neutral dielectric zero at a spatial harmonic of \(T\). For any prescribed speed, the same equivalence holds with membership of that speed in (2). In the necessity direction “neighborhood” need not control the weighted \(L^1\) error; sufficiency gives the stronger error (3). The assertion for \(m\ge2\) is about \(T\)-periodic waves, not density of waves with minimal period \(T\). If there is no real neutral zero, in particular under the customary strict margin \(\Lambda_0(c)<k_1^2\) at every \(f'_0(c)=0\) with a uniform gap, there is a wave-free \(B^s_{p,1}\) ball. Not even linear stability away from the real axis is required for this rigidity criterion. A translated Maxwellian \(C e^{-a(v-u)^2}\) has \(f'_0(c)=0\) only at \(u\) and \(\Lambda_0(u)=-2a<0\); it is on this rigid side for every \(T\). Part I shows that every \(B^s_{p,q}\) neighborhood for finite \(q>1\), and the critical Sobolev neighborhoods, instead contain waves with every fixed speed and period. No claim about decay of all solutions in \(B^s_{p,1}\) is made.

### 2. Endpoint derivative and principal-value traces

Choose nonhomogeneous Fourier blocks \((\Delta_j)_{j\ge0}\) on \(\mathcal C_T\) with compact frequency support, on scale \(2^j\) (including a low block \(j=0\)); the homogeneous velocity lift uses their symbols at zero spatial frequency. For \(u\in B^s_{p,1}(\mathcal C_T)\), write \(u_j=\Delta_j u\), \(g_j=\partial_vu_j\). For a.e. \(x\) the fibre \(u_j(x,\cdot)\) is reproduced by convolution in \(v\) with \(K_j(v)=2^jK(2^jv)\), where \(\widehat K\) is compactly supported and is identically one on the entire projected vertical frequency support of the rescaled blocks. This follows first as an identity on the full cylinder, then by Fubini in \(L^p\). Hölder and Young in this one variable give, with \(p'=p/(p-1)\),
\[
 \begin{aligned}
 \|g_j(x,\cdot)\|_{L^p_v}&\le C2^j\|u_j(x,\cdot)\|_{L^p_v},\\
 \|g_j(x,\cdot)\|_{L^\infty_v}&\le C2^{j(1+1/p)}\|u_j(x,\cdot)\|_{L^p_v},\\
 \|g'_j(x,\cdot)\|_{L^\infty_v}&\le C2^{j(2+1/p)}\|u_j(x,\cdot)\|_{L^p_v}.
 \end{aligned}
 \tag{4}
\]
The series of derivatives converges in \(L^p(\mathcal C_T)\); horizontal derivatives do too by the ordinary full block Bernstein bound (periodized \(L^1\) convolution kernels). In particular \(u\in W^{1,p}\). The second estimate gives the uniform \(L_x^p\)-valued trace \(u_v(\cdot,c)=\sum_j g_j(\cdot,c)\). Each term is continuous in \(c\) in \(L_x^p\) by the third estimate; the summability in \(B^s_{p,1}\) gives continuity of the full trace in \(c\). The trace equals the corresponding \(L^p\) representative at a.e. \(c\), by convergence also in \(L^p_{x,v}\).

For \(0<\delta<R\) and a fibre \(g_j\) in (4), the symmetric integral
\[
 \int_{\delta<|w|<R}\frac{g_j(x,c+w)}{w}\,dw
 \tag{5}
\]
on \(|w|\le2^{-j}\) can be written with the odd difference \(g_j(x,c+w)-g_j(x,c-w)\) over \(w>0\). Its size there is at most \(2\cdot2^{-j}\|g'_j(x,\cdot)\|_\infty\). On \(|w|>2^{-j}\) Hölder gives \(C_p2^{j/p}\|g_j(x,\cdot)\|_p\), because the \(L^{p'}\) norm of \(w^{-1}\) on that outer set is \(C_p 2^{j/p}\). Together these are at most \(C2^{js}\|u_j(x,\cdot)\|_p\), independent of \(c,\delta,R\). For each fixed block, the omitted near part once \(\delta<2^{-j}\) is bounded by \(2\delta\|g'_j(x,\cdot)\|_\infty\), and the omitted far part once \(R>2^{-j}\) by \(C_pR^{-1/p}\|g_j(x,\cdot)\|_p\). Hence the block limits in (5) are in \(L^p_x\), uniform in \(c\). For finite truncations the replacement of the full \(u_v\) by its block series is legitimate by the bounded \(L^p_{x,v}\to L^p_x\) test given by the truncated kernel. Summing the block bounds and taking the limits, by an \(\ell^1\) tail estimate, proves
\[
 \begin{split}
 H_u(\cdot,c)&=\lim_{\delta\downarrow0,\ R\uparrow\infty}
       \int_{\delta<|v-c|<R}\frac{u_v(\cdot,v)}{v-c}\,dv
       \quad\text{in }L^p_x,\\
 \sup_{c\in\mathbb R}\big(\|u_v(\cdot,c)\|_{L^p_x}
                 +\|H_u(\cdot,c)\|_{L^p_x}\big)&\le C_{p,T}\|u\|_{B^s_{p,1}(\mathcal C_T)} .
 \end{split}
 \tag{6}
\]
For finite truncations each block expression is continuous in \(c\) in \(L_x^p\), by (4) and the finite integral, so the uniform limit is too. No bound on the absolute integral near \(v=c\) is used.

The one-dimensional version follows by the same argument with the \(x\) norm omitted. In one dimension the summation also gives uniform convergence of the function blocks themselves (use \(2^{j/p}\|u_j\|_p\)), so the derivative trace is the classical continuous derivative and \(B^s_{p,1}(\mathbb R)\) embeds into \(C_b^1(\mathbb R)\). Approximating by \(C_c^\infty(\mathbb R)\) in that norm and using (6) shows \(\Lambda_0(c)\to0\) as \(|c|\to\infty\), since this holds directly for a smooth compactly supported profile. This density follows, for example, by mollification and then cutoffs in \(W^{2,p}\); equivalence of the Besov topology and the dyadic norm gives continuity of translations by a finite-block approximation.

For orientation, in the convention with the upper-half-plane denominator \(v-z\), the boundary dielectric denominator is
\[
 D_m(c+i0)=k_m^2-\Lambda_0(c)-i\pi f'_0(c).
 \tag{7}
\]
Indeed for \(z=c+i\eta\) the real kernel is \(w/(w^2+\eta^2)\) and the imaginary kernel is \(\eta/(w^2+\eta^2)\). The former converges to the symmetric value: the same split and odd-difference estimate as for (5) dominate each block uniformly in \(\eta\), and the block tail is again summable. The latter is the Poisson approximate identity of mass \(\pi\), applied to continuous bounded \(f'_0\). Thus (2) is an exact real-root test, not an inequality proxy for it.

### 3. Necessity for arbitrary finite-energy traveling profiles

For one such profile in \(B^s_{p,1}(\mathcal C_T)\), \(f\) is integrable: on \(|v|\le1\) use local \(L^p\), and on \(|v|>1\) use \(f\ge0\) and the finite second moment. Thus \(E\in W^{1,1}(\mathbb R/T\mathbb Z)\) by the periodic Poisson equation, with the specified mean, and \(E\) is bounded. Even if the electric field is initially interpreted as a distribution, its derivative lies in \(L^1\) and its mean fixes the additive constant, giving this representative. Since \(f\in W^{1,p}\), (1) is a local \(L^p\) identity in the transport equation.

Two consequences hold with precisely the traces of (6). First,
\[
 E(x)f_v(x,c)=0\quad\text{in }L^p_x.
 \tag{8}
\]
To see this multiply the transport equation by \(\theta(x)\eta_\epsilon(v-c)\) for a smooth periodic \(\theta\) and unit-mass compact smooth approximate identity in \(v\). Integrating its \(f_x\) term by parts in \(x\) leaves at most \(C_\theta\|f\|_p\epsilon^{1/p'}\), because \((v-c)\eta_\epsilon(v-c)\) is bounded and supported on an interval of length \(O(\epsilon)\). The other term tends to the pairing with \(E f_v(\cdot,c)\) by continuity of the \(L^p_x\)-valued derivative trace and boundedness of \(E\). This proves (8).

Second, for fixed \(0<\delta<R\) use the transport equation on the annulus \(\delta<|v-c|<R\), divide by \(v-c\) there, and integrate in \(v\). This is valid against an \(x\) test function since the kernels are bounded on a finite interval and the transport equality is in local \(L^p\). The derivative of the annular density is \(E\) times the truncated integral in (6). The annular density converges to \(\rho\) in \(L^1_x\) since \(f\in L^1(\mathcal C_T)\), while the right side converges in \(L^p_x\). Thus \(\rho'=E H_f(\cdot,c)\) distributionally on the full period, without any junction assumption on the zero set of \(E\). Differentiate Poisson to get
\[
 E''=-E H_f(\cdot,c),\qquad
 \|E'\|_2^2=\int_0^T H_f(x,c) E(x)^2\,dx .
 \tag{9}
\]
For the integration by parts, \(E''\in L^p\) since \(E\) is bounded, so \(E\in W^{2,p}\) periodically (take periodic primitives and use the prescribed mean). In particular \(E\in H^1\). No pointwise differentiability of \(f_v\) in \(v\) was assumed in obtaining (8)–(9).

For the nontrivial sequence in the theorem define \(e_n=E_n/\|E_n'\|_2\), well-defined by zero mean and \(E_n\not\equiv0\). It has zero mean, \(\|e_n'\|_2=1\), \(\|e_n\|_\infty\le \sqrt T\), and a uniform \(1/2\)-Hölder bound from integration of \(e_n'\). By (6)
\[
 H_{f_n}(\cdot,c_n)=\Lambda_0(c_n)+r_n,\qquad
 \|r_n\|_{L^p_x}\to0 .
 \tag{10}
\]
The \(L^1_x\) norms on the left are uniformly bounded, and (9) gives \(1=\int_0^T H_{f_n}(x,c_n)e_n(x)^2\,dx\). If any subsequence had \(|c_n|\to\infty\), (10) and decay of \(\Lambda_0\) would force the right side to zero, a contradiction. This proves actual boundedness of the speeds. For a subsequence \(c_n\to c_*\), take a further subsequence on which \(e_n\to e\) uniformly. The limit is not zero, by the same energy identity, the uniform \(L^1_x\) bound in (10), and the fact that uniform convergence to zero would force the right side to zero. Its mean is zero.

On an interval \(I\) of positive length where \(|e|>d>0\), the \(E_n\) are nonzero for all large \(n\). From (8), (6) and homogeneous lifting,
\[
 |I|^{1/p}|f_0'(c_n)|
   \le \|(f_n-f_0)_v(\cdot,c_n)\|_{L^p_x}
   \le C_{p,T}\|f_n-f_0\|_{B^s_{p,1}(\mathcal C_T)}\to0.
\]
Consequently \(f'_0(c_*)=0\). Pass to the limit in the full periodic equation for \(e_n\) in (9) using (10), continuity of \(\Lambda_0\), and uniform convergence. It yields
\[
 e''+\Lambda_0(c_*)\,e=0 .
\]
Since \(e\not\equiv0\) is periodic with zero mean, at least one of its nonzero Fourier modes has \(\Lambda_0(c_*)=(2\pi m/T)^2\) for an integer \(m\ge1\). This proof uses the harmonic identity itself, not merely the lower bound from Poincaré's inequality.

### 4. Sufficiency at every real neutral velocity

Fix \(c\) with (2) and reduce to \(c=0\) by shifting velocity (translate back at the end; \(1+v^2\) changes by only a fixed equivalence). Let the resonant index be \(m\). We show that the possibly nonsmooth \(f_0\) can be approximated in \(B^s_{p,1}(\mathbb R)\cap L^1_2(\mathbb R)\) by positive Schwartz profiles \(g\) of unit mass that are genuinely constant near zero and satisfy \(\Lambda_g(0)=k_m^2\) exactly.

First take positive Schwartz unit-mass approximants \(g_j\to f_0\) in these norms: one may convolve with a nonnegative compact smooth approximate identity and then cut off the smoothed profile nonnegatively (convergence in \(W^{2,p}\) for that fixed smooth profile, which controls \(B^s_{p,1}\) since \(s<2\)). Add a tiny positive Gaussian and renormalize. By (6), \(g_j'(0)\to f'_0(0)=0\). With the smooth cutoff \(\chi\) identically one on \([-1,1]\), supported in \([-2,2]\) and taking values in \([0,1]\), set
\[
 g_{j,r}(v)=g_j(v)+\chi(v/r)[g_j(0)-g_j(v)] .
\]
It is positive and exactly flat for \(|v|<r\). Use dyadic \(r=2^{-n}\). On its support the change equals
\[
 -g_j'(0)\,r\,\psi_1(v/r)-r^2 a_j(v)\psi_2(v/r),\qquad
 \psi_1(z)=z\chi(z),\quad\psi_2(z)=z^2\chi(z),
 \tag{11}
\]
where \(a_j(v)=[g_j(v)-g_j(0)-g_j'(0)v]/v^2\) is smooth near zero. For any fixed smooth compact \(\psi\), \(r\psi(v/r)\) has uniformly bounded \(B^s_{p,1}\) norm by the low and high block estimates in Part I, (3), summed over frequency. The same bound holds with any fixed smooth multiplier whose derivatives through order two are bounded on the supports; the estimates are the \(r^s\) and \(r^{s-2}\) bounds in \(L^p\) of the packet and its second derivative. Therefore (11) has critical norm at most \(C|g_j'(0)|+C_j r\). Its \(L^1_2\) norm tends to zero as \(r\downarrow0\) for each \(j\). We can take \(r_j\downarrow0\) so that both errors vanish as \(j\to\infty\). The mass tends to one; after normalizing, the resulting profiles \(h_j\) still converge to \(f_0\) in both norms, remain positive and flat near zero, and by (6) have \(\Lambda_{h_j}(0)\to k_m^2\).

To make the last equality exact choose a fixed compact interval away from zero and within one half-axis on which \(f_0\) is strictly positive (existence follows from continuity, nonnegativity and unit mass). Take two nonnegative smooth bumps \(\eta_1,\eta_2\) of unit mass on disjoint sufficiently small subintervals inside it. Since \(v^{-2}\) is strictly monotone on that interval, the bumps can be chosen with different integrals against \(v^{-2}\). For \(B=\eta_1-\eta_2\) we have \(\int B=0\) and, by integration by parts on its support, \(\Lambda_B(0)=\int B(v)/v^2\,dv\ne0\). Set
\[
 \widehat h_j=h_j+\frac{k_m^2-\Lambda_{h_j}(0)}{\Lambda_B(0)}\,B .
 \tag{12}
\]
The coefficient tends to zero, not just stays bounded. Convergence \(h_j\to f_0\) in the one-dimensional uniform norm follows from the endpoint estimate in §2, so \(h_j\) has a common positive lower bound on the bump supports for large \(j\). Thus (12) preserves positivity for either sign of the coefficient, even if \(f_0(0)=0\) or \(f_0\) vanishes elsewhere. It preserves mass and flatness near zero and exactly imposes the resonance. It also preserves convergence in both norms. No nondegeneracy such as \(f_0''(0)\ne0\) is assumed.

For each fixed \(\widehat h_j\), apply the smooth energy-orbit construction of Part I, Section 4, with \(\kappa=k_m\). Specifically the two smooth energy branches use the common plateau near \(v=0\); the mean-density oscillator has \(H'(0)=-k_m^2\), so its small oscillations have minimal period tending to \(2\pi/k_m=T/m\). The exact spatial/velocity rescaling \(f(x,v)\mapsto b f(bx,bv)\), \(E(x)\mapsto b^{-1}E(bx)\), with \(b\) the original oscillator period divided by \(T/m\), preserves (1) in the zero-speed frame and sets the minimal period to \(T/m\) exactly. The resulting profiles approach \(\widehat h_j\) in \(W^{2,p}\) and \(L^1_2\) over the full \(T\)-cylinder (repeat the period \(T/m\) exactly \(m\) times); the smooth rapidly decaying velocity dependence and smallness of the potential with two derivatives justify the convergence. Since \(W^{2,p}\hookrightarrow B^s_{p,1}\), choose the oscillations sufficiently small after choosing \(j\). Translation back now gives (3), with the right mass and mean field by (1). This completes the equivalence.

### 5. Prior work and scope

- Z. Lin and C. Zeng [LZ], *Small BGK waves and nonlinear Landau damping*, Commun. Math. Phys. 306 (2011), 291–331, [journal](https://doi.org/10.1007/s00220-011-1246-5), [full text](https://arxiv.org/html/1003.3005). Theorem 2, equations (23)–(29), and their Appendix (Penrose criterion) are direct predecessors. They derive the field identity and exclude waves in a strict supercritical Sobolev space given their strict period condition, using a supercritical absolute trace/Hardy estimate. Proposition 1, Case 3 already realizes small waves from smooth locally even resonant germs; their Lemma 5 supplies existence near some smooth germs under period hypotheses. Remark 2 credits Holloway–Dorning's earlier conditional velocity bifurcation [HD] (Part I); the neutral dielectric resonance itself is not new. The result here gives the critical \(\ell^1\) summation, a necessary exact harmonic resonance for arbitrary finite-energy sequences and arbitrary speeds, and sufficiency at every such resonance for arbitrary (possibly nonsmooth or degenerate) critical Besov backgrounds. It does not redefine linear or nonlinear stability in terms of our stationary criterion; real neutral versus strictly stable or open-half-plane unstable are different distinctions.
- D. Bian, E. Grenier, W. Huang and B. Pausader [BGHP], [arXiv:2601.10030v3, 26 Nov 2026](https://arxiv.org/html/2601.10030v3). Their Lemma 1.1 already gives marginality at the fundamental harmonic and cosine shape for small centered one-well waves under uniform \(\mathrm{ED}\) and the specified \(L^1(e^{-1/2}de)\) energy-derivative convergence. Proposition 1.5 gives curves at smooth generic marginal germs. For nonsymmetric waves see their Definition D.1 and Appendix D.2–D.4, specifically the real-zero condition with Galilean shift, the regularity norm (D.11), and the stationary curves (D.4 subsection); the odd part has zero density and does not change that bifurcation condition. Some stationary arguments do not use their no-other-neutral-mode hypothesis. Neither real dielectric roots as a formal bifurcation condition nor curves at their regular germs are newly identified here. Their quoted results do not give an iff in \(B^{1+1/p}_{p,1}\) without an energy-profile/one-well hypothesis or nondegeneracy, for all harmonics and for every possible limit of arbitrary-speed sequences. Their [December Vlasov–HMF paper](https://arxiv.org/html/2612.06658) concerns a different interaction.
- Y. Guo and Z. Lin, [fixed-ion Theorem 2(ii), (14)–(17), Commun. Math. Phys. 352 (2017)](https://arxiv.org/html/1605.01463), starts with a smooth flat germ with exact susceptibility and additional conditions and proves spectral stability. The flat germ and already-resonant energy construction are standard here. The new scope of sufficiency is approximation at every rough/degenerate critical background meeting (2), including vanishing \(f_0\) at the resonance.
- Part I, Sections 2–4, provides the Littlewood–Paley packet estimate, approximation and exact oscillator construction used in this part.



## Part III: Linearly stable BGK waves are critically dense near strictly Penrose-stable homogeneous equilibria


**Abstract.** Every nonnegative Schwartz homogeneous equilibrium that is strictly Penrose stable at a specified period can be approximated in the critical Sobolev norms by positive finite-energy, same-period linearly stable BGK waves of any prescribed speed. Stability is the linear stability up to modulation of Bian–Grenier–Huang–Pausader, not nonlinear or subharmonic stability. The key is to construct generic marginal equilibria without crossing an unstable dielectric zero: an even multiscale bump changes the real susceptibility at a chosen speed by a fixed amount while changing the slope uniformly little; an odd multiscale slope removal has uniformly vanishing real susceptibility; a final localized dip makes just the selected fundamental mode neutral. The critical \(B^{1+1/p}_{p,1}\) nonexistence result for the original strictly stable background, established separately, gives the contrasting endpoint.

### 1. Setting and result

Write \(\mathcal C_T=(\mathbb R/T\mathbb Z)\times\mathbb R\) and use
\[
 f_t+v f_x-Ef_v=0,\qquad E_x=1-\int_{\mathbb R}f\,dv,\qquad \int_0^T E\,dx=0.
 \tag{1}
\]
For a real Schwartz profile \(g\), let
\[
 \mathcal C[g](z)=\int_{\mathbb R}\frac{g'(v)}{v-z}\,dv\quad(\Im z>0),\qquad
 \Lambda_g(u)=\operatorname{PV}\int_{\mathbb R}\frac{g'(v)}{v-u}\,dv.
\]
On the real axis use the upper half-plane continuation \(\mathcal C[g](u)=\Lambda_g(u)+i\pi g'(u)\). For \(m\ge1\) put \(k_m=2\pi m/T\) and \(D_{m,g}(z)=1-k_m^{-2}\mathcal C[g](z)\). Strict Penrose stability at period \(T\) means that every \(D_{m,g}\), \(m\ge1\), has no zero on the **closed** upper half-plane. Negative spatial harmonics give the conjugate condition. This is precisely (1.7) of [BGHP] in the velocity spectral variable \(z=-\theta/m\) for \(m>0\) after period normalization; it is stronger than mere absence of open-half-plane roots.

**Theorem.** Let \(f_0\in\mathcal S(\mathbb R)\) be nonnegative, \(\int f_0=1\), and strictly Penrose stable at period \(T>0\). Fix \(c\in\mathbb R\), \(1<p<\infty\), and put \(s=1+1/p\). Let \(X\) be \(B^s_{p,q}\) for \(1<q\le\infty\), \(H^{s,p}=F^s_{p,2}\), or the difference-quotient \(W^{s,p}=B^s_{p,p}\), with inhomogeneous conventions. For every \(\varepsilon>0\), (1) has a nonconstant classical traveling wave \((f,E)=(f_*(x-ct,v),E_*(x-ct))\) of **minimal spatial period \(T\)**, with \(f_*>0\), \(E_*\not\equiv0\),
\[
 \|f_*-f_0\|_{X(\mathcal C_T)}
       +\int_{\mathcal C_T}(1+v^2)|f_*(x,v)-f_0(v)|\,dx\,dv<\varepsilon.
 \tag{2}
\]
Its linearization in the traveling frame is stable up to modulation for neutral \(T\)-periodic perturbations with \(\langle v\rangle^3h\in L^\infty\), precisely in the sense of [BGHP, Theorem 1.7(S) and Theorem D.3(S′)]. In particular the dynamic electric field after subtracting their stationary and modulation terms belongs to \(L^2_t L^2_x\). The estimates are not asserted uniform along the approximating waves. The target \(f_0\) need not be even, single-humped, or have finitely many critical points, and the speed need not select any extremum.

This includes every translated Maxwellian at every \(T\) and every speed. For an arbitrary strictly Penrose-stable target as above, the critical \(\ell^1\)-endpoint theorem of Part II excludes *all* nontrivial traveling waves in a \(B^s_{p,1}(\mathcal C_T)\) neighborhood, since strict stability rules out real dielectric zeros there. That rigidity result is not proved anew here. No nonlinear stability, damping of the full field, stability for larger-period perturbations, or statement for Penrose-unstable targets is claimed.

We prove the theorem in the normalization \(T=2\pi,\ c=0\). For physical \(T,c\), put \(b=2\pi/T\); a normalized solution \((\widetilde f,\widetilde E)\) is carried to
\[
 f(t,x,v)=b\,\widetilde f(t,b(x-ct),b(v-c)),\qquad
 E(t,x)=b^{-1}\widetilde E(t,b(x-ct)).
 \tag{3}
\]
Equation (1), unit background and time are preserved by direct differentiation; the reverse scaling sends the target to \(g_0(w)=b^{-1}f_0(c+w/b)\) and sends its susceptibilities to \(\Lambda_{g_0}(u)=b^{-2}\Lambda_{f_0}(c+u/b)\), also for the complex trace. All norms in (2), and the linearized dynamics in the respective frames at their own periods, are carried by fixed bounded changes of variables. Thus we write \(k_m=m\) below.

### 2. Two elementary tools

**Uniform dielectric control and homotopies.** For Schwartz \(g\), \(\mathcal C[g]\) is continuous on the closed upper half-plane and tends uniformly to zero at infinity there. For clarity, write \(z=x+iy\). For \(|v-x|<1\), subtract \(g'(x)\) and use the ordinary derivative bound; the remaining constant integral \(\int_{-1}^1(w-iy)^{-1}\,dw\) has absolute value at most \(\pi\) (with its boundary value at \(y=0\)). For \(|v-x|\ge1\), use \(L^1\) control. This gives a bound linear in the Schwartz seminorms and the Plemelj limit. If \(y\) is comparable to \(|z|\), use \(\|g'\|_1/y\). Otherwise \(|x|\) is large and the local terms tend to zero by decay of \(g',g''\); in the nonlocal integral use \(|v-x|\ge|x|/2\) when \(|v|\le |x|/2\), and use the \(g'\) tail elsewhere. These arguments are uniform on compact Schwartz families. In particular, all sufficiently large \(m\) have \(D_{m,g}\) uniformly near 1, and strict Penrose stability for a single \(g\) yields
\[
 \inf_{m\ge1,\ \Im z\ge0}|D_{m,g}(z)|>0.
 \tag{4}
\]
It is open in the Schwartz topology. Also at the possibly infinite set of critical points,
\[
 \delta_g:=\inf_{m\ge1,\ u:\,g'(u)=0}|m^2-\Lambda_g(u)|>0
 \tag{5}
\]
for a strictly stable \(g\), either by (4) or by the boundedness/decay and compactness argument. There is no enumeration or simplicity assumption on those points.

For a continuous compact Schwartz path of real profiles starting strictly Penrose stable, if no \(D_m\) ever vanishes on the real axis, each \(D_m\) has zero winding count for open-half-plane zeros throughout. In detail, restrict to a large half disk where all functions are near 1 on the curved boundary and exterior; continuity and compactness give a uniform zero-free collar of the real segment. Move the segment slightly inside to apply the argument principle, using the same disk and collar throughout the path. The resulting integer count is constant for each \(m\). If the path is nonvanishing on the real axis up to but not including its last profile, the last profile has no *open*-half-plane zeros by Hurwitz applied for each \(m\); it is not identically zero because it tends to 1 at infinity. This is used below instead of counting critical points with a Penrose sign convention.

**Small norm of a multiscale packet.** If \(\psi\in C_c^\infty(\mathbb R)\), \(r_j=r_0 2^{-j}\) with a fixed dyadic \(r_0\le1\), and \(a\) is smooth with its first two derivatives bounded on the packet supports, each \(b_j(v)=r_j\psi(v/r_j)a(v)\) satisfies
\[
 \|b_j\|_p\le C r_j^s,\qquad \|b_j''\|_p\le C r_j^{s-2}.
\]
Taking the smaller of the direct \(L^p\) block bound and the second-derivative bound for a block \(\Delta_\ell\) of size \(2^\ell\), one gets \(2^{\ell s}\|\Delta_\ell b_j\|_p\le C\,2^{-\kappa|\ell+\log_2 r_j|}\), where \(\kappa=\min(s,2-s)>0\); the low block has the analogous direct bound. The kernels are uniformly summable in \(\ell+\log_2 r_j\). Discrete Young gives
\[
 \left\|\frac1N\sum_{j=1}^N b_j\right\|_{B^s_{p,q}}
       \le C N^{1/q-1},\qquad
 \left\|\frac1N\sum_{j=1}^N b_j\right\|_{L^1_2(\mathbb R)}
       \le C/N .
 \tag{6}
\]
Here \(1/\infty=0\) and the weight is \(1+v^2\). For the second bound use the \(O(r_j^2)\) integrals and dyadic summation. Taking \(q=\min(p,2)>1\) and using \(B^s_{p,q}\subset F^s_{p,2}\) proves the needed estimate in \(H^{s,p}\); the embedding follows by pointwise \(\ell^2\le\ell^p\) when \(p\le2\), or Minkowski in \(L^{p/2}\) when \(p\ge2\). For a homogeneous velocity profile lifted to the cylinder, the blocks can be chosen compatibly by restriction to spatial Fourier frequency zero, with only the fixed factor \((2\pi)^{1/p}\). Also \(W^{2,p}(\mathcal C_{2\pi})\subset X(\mathcal C_{2\pi})\) for \(s<2\) by the same second-derivative block estimate with the cylinder Laplacian. This size estimate is the known endpoint packet mechanism from Part I; the additional issue is preserving spectral stability at every stage below.

### 3. Making the chosen speed strictly below resonance without losing stability

Choose a fixed even nonnegative \(\psi\in C_c^\infty(\mathbb R)\) supported on \([-1,1]\) with \(\psi'(w)<0\) for \(0<w<1\), \(\psi''(0)<0\). For instance take \(\exp[-1/(1-w^2)]\) inside the interval and zero elsewhere. Set
\[
 Q_N(v)=\frac1N\sum_{j=1}^N r_j\psi(v/r_j),\quad
 q_N=\int Q_N=O(1/N),\quad
 \Gamma=-\int \psi'(w)/w\,dw>0.
\]
Its support is \(|v|\le r_1\) and \(\Lambda_{Q_N}(0)=-\Gamma\), independent of \(N\). Two further bounds are crucial:
\[
 \|Q_N'\|_\infty\le C/N,\qquad
 \sup_{|u|\ge r_1}|\Lambda_{Q_N}(u)|\le C/N .
 \tag{7}
\]
For the first use \(|\psi'(w)|\le C|w|\) on \(|w|\le1\), zero outside, and sum \(|v|/r_j\) over \(r_j\ge|v|\), a geometric series of bounded sum. At \(v=0\) each derivative is zero. For the second, the susceptibility of \(r_j\psi(v/r_j)\) is \(\Lambda_\psi(u/r_j)\). This is bounded everywhere by Sect. 2, and is \(O(|u/r_j|^{-2})\) for \(|u/r_j|\ge2\) by subtracting the constant kernel using \(\int\psi'=0\). Thus on the prescribed exterior one sums a bounded geometric series including the \(|u/r_j|=1\) endpoint.

Starting from the strictly stable target \(g_0\), first take an arbitrarily small convex admixture of a positive normalized Maxwellian if \(g_0\) vanishes anywhere. This yields a strictly positive strictly stable input by (4). Next make an arbitrarily small mass-zero Schwartz perturbation, if necessary, to a strictly positive, strictly stable \(g\) with \(g'(0)\ne0\). One may use a small multiple of \(v\chi(v)\) for a smooth even compact cutoff equal to one near zero; positivity follows from the positive minimum of the original target on this fixed support, and stability from (4). Choose \(r_0\) so small that \(g'\) has constant sign and is bounded away from zero on \([-r_1,r_1]\). Consider
\[
 g_{\lambda,N}=\frac{g+\lambda Q_N}{1+\lambda q_N},\qquad 0\le\lambda\le L ,
 \qquad L=(|\Lambda_g(0)|+2)/\Gamma .
\]
This is positive and of mass one. At zero \(\Lambda_{g_{L,N}}(0)=(\Lambda_g(0)-L\Gamma)/(1+Lq_N)<0\). For \(N\) sufficiently large, (7) keeps \(g'_{\lambda,N}\) of fixed nonzero sign throughout the chosen interval, for every \(\lambda\in[0,L]\). Outside it, the critical points are exactly the original ones, and the real susceptibility changes by \(O(1/N)\) uniformly there, including the effect of normalization (the original susceptibility is bounded). Thus (5) prevents every real dielectric zero along the path, for every spatial harmonic. The zero-count argument makes all \(g_{\lambda,N}\) strictly Penrose stable. By (6) and \(q_N=O(1/N)\) the final positive \(g_{L,N}\) is arbitrarily close to \(g\) in \(X\) and \(L^1_2\). Rename it \(g\). We have reduced to a strictly stable positive Schwartz \(g\) with \(\Lambda_g(0)<1\), for **any** originally specified speed, even when the original susceptibility there is above the fundamental threshold.

### 4. Making a plateau by changing the slope almost invisibly to the real dielectric trace

Choose a smooth even \(\chi\) supported on \([-1,1]\), \(0\le\chi\le1\), identically one on \([-1/2,1/2]\). Choose a new dyadic \(r_0\) so small that \(\Lambda_g(u)<1-\eta\) for \(|u|\le r_1\), for some \(\eta>0\). Define
\[
 P_N(v)=\frac1N\sum_{j=1}^N\chi(v/r_j)[g(0)-g(v)] .
\]
At \(t=1\), \(g+P_N\) is *exactly* constant on \(|v|\le r_N/2\); along \(0\le t\le1\), \(g+t P_N>0\) as a convex combination pointwise. Its mass differs from 1 by \(O(1/N)\) and (6) applies to its difference with \(g\), by writing \([g(0)-g(v)]/v\) as a smooth multiplier. The essential stronger estimate is
\[
 \sup_{u\in\mathbb R}|\Lambda_{P_N}(u)|\le C/N .
 \tag{8}
\]
To prove it, write \(g(0)-g(v)=-g'(0)v+v^2a(v)\) with \(a\) smooth. The linear term uses \(\psi_1(w)=w\chi(w)\), odd. Its real transform \(\Phi=\Lambda_{\psi_1}\) is smooth and odd (the derivative of \(\psi_1\) is even), and satisfies \(|\Phi(y)|\le C\min(|y|,|y|^{-2})\) for \(y\ne0\), by oddness at zero and the vanishing integral of a derivative at infinity. Thus \(\sum_{j=1}^N|\Phi(u/r_j)|\le C\) uniformly in \(u\), splitting the two geometric sums at \(r_j=|u|\); the sum vanishes at \(u=0\). The quadratic term is \(r_j^2[w^2\chi(w)a(r_j w)]_{w=v/r_j}\). Its transform has sup norm \(O(r_j)\): the profile in brackets has a common bounded \(C^2\) norm with fixed compact support, so its real transform is uniformly bounded by the subtraction argument in Sect. 2; the scaling supplies \(r_j\). Averaging proves (8).

Use mass-normalized \((g+t P_N)/(1+t\int P_N)\) for the homotopy. The susceptibility changes uniformly by \(O(1/N)\) including normalization. On the patch it is below \(1-\eta/2\) at **every** velocity for large \(N\), no matter how many derivative zeros were introduced. Outside the patch, all critical points are unchanged and (5) precludes crossings. The cutoff homotopy creates no instability: by Sect. 2 the whole path is strictly Penrose stable. Its final profile \(g_{\rm flat}\) has a positive constant plateau around zero, has strictly subfundamental susceptibility on the whole patch, and can be as close to \(g\) as desired. This flattening does not claim uniform smallness of the imaginary dielectric trace; the real bound together with the location of possible real zeros is what is needed.

### 5. Exact neutral resonance without crossing it

Use a new \(Q_M\) from Sect. 3, now with largest support radius \(\rho_1<r_N/4\), strictly inside the plateau of \(g_{\rm flat}\). Its mass is \(q_M>0\) and its center susceptibility is \(-\Gamma\). Put
\[
 g_\lambda=\frac{g_{\rm flat}-\lambda Q_M}{1-\lambda q_M},\qquad
 \lambda_*=\frac{1-\Lambda_{g_{\rm flat}}(0)}{\Gamma+q_M}>0,\qquad
 0\le\lambda\le\lambda_* .
\]
Choose \(M\) sufficiently large after fixing \(g_{\rm flat}\). Then \(\lambda_*\) stays bounded, \(1-\lambda q_M>0\), and the profiles stay positive: on the support, \(g_{\rm flat}\) is a positive constant and \(\lambda Q_M\le C/M\); outside it the numerator is \(g_{\rm flat}\). By (6) this adjustment, including mass normalization, is arbitrarily small in the required norms.

On \(|u|\ge\rho_1\), the derivative's zeros are exactly those of \(g_{\rm flat}\), since the profiles agree there up to a positive scalar. Their susceptibility remains away from all \(m^2\) by (5), with (7) controlling the exterior difference uniformly. For \(0<|u|<\rho_1\), there are **no** derivative zeros at \(\lambda>0\): the background is constant there and \(Q_M'\) is odd with a strict sign on each side (the largest packet alone has it, all smaller terms have the same weak sign). At the center
\[
 \Lambda_{g_\lambda}(0)=\frac{\Lambda_{g_{\rm flat}}(0)+\lambda\Gamma}{1-\lambda q_M},
 \qquad
 1-\Lambda_{g_\lambda}(0)=
 \frac{1-\Lambda_{g_{\rm flat}}(0)-\lambda(\Gamma+q_M)}{1-\lambda q_M}.
\]
It is strictly below 1 before the endpoint and exactly 1 there; hence no higher harmonic is neutral. At the endpoint \(g_*=g_{\lambda_*}\), \(g_*'(0)=0\) and \(g_*''(0)>0\), since \(Q_M''(0)<0\). It is even on a neighborhood of zero, positive, Schwartz, and of mass one. Its only real dielectric zero is the fundamental one at \(z=0\) (and its negative-harmonic conjugate). Before the endpoint every \(g_\lambda\) is strictly stable by the half-plane zero count, and at the endpoint every open half-plane remains zero-free by Hurwitz. Thus the resonance is reached from the stable side at the chosen speed with all other modes accounted for. The three stages can each be made smaller than any allocated error budget, with choices made in sequence, not uniformly over their derivatives.

### 6. From the new marginal profiles to stable finite-energy waves

This step uses the existing nonlinear stationary bifurcation and **linear** stability theorems of [BGHP]. Denote the even and odd parts of \(g_*(v)\) by \(F_0(v^2/2)\) and \(\operatorname{sgn}(v)G_0(v^2/2)\). The even energy profile is smooth at \(e=0\) and extends smoothly and positively a short distance into \(e<0\); the odd profile vanishes identically near \(e=0\), since \(g_*\) is locally even. Both are rapidly decreasing at infinity along with their derivatives in the variables used for the [BGHP] energy norms. For the even part this follows from smooth evenness at zero and differentiation of \(F_0(e)=g_{*,{\rm ev}}(\sqrt{2e})\) at \(e\ge1\); for the odd part it follows directly from the Schwartz \(v\)-derivative bounds and the zero neighborhood in their (D.6). Hence the full germ has finite (D.11), with its fundamental real zero, nonzero \(g_*''(0)\), and no other real neutral mode, as required in Definition D.1. The even part alone has the same fundamental susceptibility since the odd part's differentiated contribution divided by \(v\) is odd. The stationary construction of their Proposition 1.5 does not use (G3) for the even part, as stated explicitly in §D.4. The full germ satisfies (G3).

Write \(s\) for the wave amplitude parameter in this section (not the Sobolev index). Use the curve from the proof of Proposition 1.5 / Lemma 4.3(ii) with \(W=F_0+V^\sharp\). In their notation \(V^\sharp,V_s\) belong to a fixed finite-dimensional space supported in a fixed compact \(e\)-set, and
\[
 F_s=(1+s)F_0+sV^\sharp+s^2 V_s,\qquad
 \phi_s=s(1+\cos x)+O_{H^4}(s^2),\qquad
 0=\min\phi_s<\max\phi_s=O(s).
\]
One may use a smooth extension of \(F_0\) for the short negative interval in Lemma 4.3(ii); shrinking it makes its norm at most \(3/2\) times the original, as in the source. Now take the odd curve to be **constant** \(G_s=G_0\), admissible by §D.4 since it contributes no charge density. With \(\mathcal H_s=v^2/2-\phi_s(x)\), the distribution is
\[
 f_s(x,v)=F_s(\mathcal H_s)+\operatorname{sgn}(v)G_0(\mathcal H_s)
                                      \mathbf1_{\{\mathcal H_s>0\}} .
\]
Here \(G_0=0\) near zero, so there is no loss of smoothness at the separatrix; the potential solves the stationary Poisson ODE. Full positivity is not inferred from positivity of \(F_s\) alone. On passing energies outside the compact correction set, \((1+s)F_0\pm G_0>0\) because already \(F_0\pm G_0>0\); on the compact passing correction set the two unperturbed branches have a uniform positive minimum and the correction tends uniformly to zero. The trapped energies are in the short positive extension of \(F_0\) and the same compact continuity reasoning applies. Thus \(f_s>0\) everywhere and has rapidly decaying tails. The cosine term and one-well construction give nonzero field and minimal period \(2\pi\). Its mean field is zero by periodicity and its total mass is \(2\pi\) by the Poisson equation.

For the fixed germ, the even curve satisfies the small-box estimates (B1)–(B3) by (4.24) and the end of Proposition 1.5's proof. Adding unchanged \(G_0\) adds exactly its fixed norm in (B3) and zero to the free-profile variation in (B1), so the full wave lies in the box of (D.10)–(D.11) for every prescribed box size after taking \(s>0\) small enough. The centered one-well potential has nondegenerate extrema as in the proof of Lemma 4.3. Theorem D.3(S′) (or Theorem 1.7(S) if even) applies: the selected germ has no unstable half-plane root. This is where the dynamical conclusion is imported, not proved by the packet estimates. For this fixed germ \(f_s\to g_*\) in \(W^{2,p}(\mathcal C_{2\pi})\) and \(L^1_2\): the profiles are smooth and rapid, the compact corrections tend to zero with their derivatives, \(\phi_s\to0\) in \(H^6\), and composition by \(\mathcal H_s\) allows dominated convergence after up to two derivatives (the odd part is zero on a common energy neighborhood of the moving interface). Hence also in \(X\). The germ's strong norm need not have any uniform bound as its velocity scales shrink; for each germ the final nonzero amplitude is chosen *afterwards*. This proves (2).

A Maxwellian is a strict input for every period: its only critical point is its peak, where \(\Lambda<0\) (more generally at a global maximum with derivative zero, integration by parts gives \(\Lambda_g(u)=\int[g(v)-g(u)]/(v-u)^2\,dv<0\) for a nonconstant Schwartz profile). Thus each real-axis dielectric curve for the Maxwellian avoids the nonpositive real axis, and together with its limit 1 at infinity has zero winding. The theorem is not limited to that peak as a speed.

### 7. Prior results and scope

- [LZ] Z. Lin and C. Zeng, [Commun. Math. Phys. 306 (2011), 291–331](https://doi.org/10.1007/s00220-011-1246-5), [full text](https://arxiv.org/html/1003.3005), Theorems 1–2 and Proposition 1: arbitrary-speed small waves below the critical index, and rigidity in a stronger topology at stable backgrounds. See also their Remark 2 on conditional velocity selection due to Holloway and Dorning [HD] (Part I). Parts I and II supply critical Sobolev/Besov existence without a stability assertion and the exact \(B^{1+1/p}_{p,1}\) neutral-zero rigidity/existence criterion. The low-norm size calculation (6) is their tool; it does not preserve a dielectric zero count by itself.
- [BGHP] D. Bian, E. Grenier, W. Huang and B. Pausader, [arXiv:2601.10030v3, 26 November 2026](https://arxiv.org/html/2601.10030v3), Definitions 1.2, 1.4 and D.1, Proposition 1.5, Theorems 1.7 and D.3 and §D.4, give the one-well stationary and same-period linear dynamical results near an already chosen generic marginal tip. Their discussion of the boundary of the stable set in §§2.1 and 4.1 is in a strong dielectric norm; Remark 1.6(ii) points to earlier weak-topology existence, not stable critical approximation at fixed arbitrary speed. The new construction locates suitable *stable* tips arbitrarily close to an arbitrary strictly stable Schwartz profile in the critical norms while enforcing any chosen velocity and the fundamental harmonic. It does not use [BGHP] to assert that a Penrose-unstable tip produces stable waves, or that their strong-norm box covers a whole endpoint neighborhood.
- Y. Guo and Z. Lin, [Commun. Math. Phys. 352 (2017), 1121–1152](https://doi.org/10.1007/s00220-017-2873-2), [full text](https://arxiv.org/html/1605.01463), construct linearly stable waves from specially tuned already flat resonant germs. M. Hadžić and M. Moreno, [Ann. Henri Poincaré](https://doi.org/10.1007/s00023-026-01692-1), exclude embedded eigenvalues for prescribed BGK equilibria with suitable fixed ion backgrounds that may vary in space. R. Weder, [arXiv:2606.16194](https://arxiv.org/abs/2606.16194), treats scattering/stability about existing two-species equilibria. The December 2026 [HMF work](https://arxiv.org/abs/2612.06658) concerns a different interaction. None of these comparisons is a priority assertion about unpublished work. In particular we make no assertion about perturbations of twice the spatial period, which are different from those in [BGHP, Theorems 1.7 and D.3].

