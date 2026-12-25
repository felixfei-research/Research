See the [revised paper](proof.pdf) for the current proof.

# Relative entropy can increase in homogeneous inelastic hard-sphere gases

**Felix Dongting Fei**  
December 17, 2026; scope clarified December 24, 2026

**Abstract.** For the three-dimensional homogeneous inelastic hard-sphere Boltzmann equation, relative entropy with respect to the genuine radial homogeneous cooling profile can increase for smooth positive isotropic data of the same mass, mean velocity and temperature. This holds for every restitution coefficient \(0<e<1\), both with instantaneous-temperature normalization and in the distinct constant Gaussian anti-drift equation. For instantaneous normalization the initial entropy can be arbitrarily small and its lower right slope arbitrarily large; a separate construction gives increasing entropy arbitrarily close in \(L^1(1+|v|^3)\). For constant anti-drift, the leading positive contribution to the entropy rate comes from hot–cold collisions, for data converging to the reference in a weak exponential weight and each fixed Sobolev norm. In the known near-elastic attraction range the same data converge at long times to that reference.

Parts I and II treat the same instantaneous-temperature equation, including the local extension in the third-moment norm. Part III uses a different, constant drift and a different mechanism. The entropy comparisons are for the actual one-particle equation. Equation and section numbers are local to each part.

## Part I: Relative entropy can increase in a freely cooling granular gas

**Part summary.**

For a freely cooling homogeneous gas, Megías and Santos proposed that the relative entropy of the velocity law, after normalizing by its **instantaneous** thermal speed, is nonincreasing relative to the homogeneous cooling state. We disprove this for the spatially homogeneous physical hard-sphere Boltzmann equation in three dimensions. For every fixed restitution coefficient \(0<e<1\), we construct smooth, strictly positive isotropic initial data of the same mass, mean velocity and temperature as a smooth radial cooling profile, for which the entropy strictly increases for small positive times. The initial entropy can be arbitrarily small and its lower right slope arbitrarily large. A sparse population at large speed changes the instantaneous energy dissipation, a cubic relative-velocity moment, while the direct collision contribution to the entropy rate is uniformly controlled by the second moment. The entropy comparison follows for the actual weak solution; no formal entropy chain rule or approximation of the cooling profile is used.

### 1. The question and its scope

Megías and Santos, [*Kullback–Leibler Divergence of a Freely Cooling Granular Gas*, Entropy 22 (2020), 1308](https://doi.org/10.3390/e22111308), Eq. (8), normalize the velocities by the time-dependent thermal scale so that the second moment stays \(d/2\). Their Eq. (36) and §3.2 propose nonincrease of \(D(\varphi(\cdot,s)\|\varphi_{\mathrm H})\), with \(\varphi_{\mathrm H}\) the normalized homogeneous cooling state. Section 3.3.2 and [their companion simulation paper](https://arxiv.org/abs/2011.12792) support this using selected initial laws. They distinguish this reference from the Maxwellian, for which a failure was already known; Appendix C of the first paper gives a formal entropy-rate identity and the conclusion leaves open a counterexample. We keep the genuine cooling profile as reference and work in the exact nonlinear one-particle equation, not in a closure by finitely many moments.

A distinction from the earlier [García de Soria, Maynar, Mischler, Mouhot, Rey and Trizac, *Towards an H-theorem for granular gases* (2015), Eqs. (12), (30) and (42)](https://doi.org/10.1088/1742-5468/2015/11/P11009) matters here. That work derives a one-particle free-cooling equation with a **constant** rescaling/anti-drift coefficient \(B/2\), rather than the instantaneous-temperature rescaling coefficient of Eq. (8) in Megías–Santos. The two conventions agree for a suitable self-similar orbit or asymptotically, not on every transient. Our result does not assert failure of the fixed-anti-drift conjecture, of the stochastic thermostat conjecture, or of the distinct \(N\)-particle entropy result in the 2015 work.

### 2. Exact equation and reference state

Write \(e\) for the constant normal restitution coefficient. Let \(Q_e\) be the physical three-dimensional hard-sphere operator, with the time unit chosen to remove the common collision prefactor. Write \(u=v-w\), \(n\in\mathbb S^2\), and
\[
v'=v-\tfrac{1+e}{2}(u\cdot n)n,\qquad
w'=w+\tfrac{1+e}{2}(u\cdot n)n .
\]
For a test function \(\psi\) its weak form is
\[
\langle Q_e(f,f),\psi\rangle
=\tfrac12\iint f(v)f(w)
   \int_{\mathbb S^2}(u\cdot n)_+
    [\psi(v')+\psi(w')-\psi(v)-\psi(w)]\,dn\,dv\,dw .
\tag{1}
\]
In particular \( |v'|^2+|w'|^2-|v|^2-|w|^2=-(1-e^2)(u\cdot n)^2/2\). With standard surface measure, \(\int_{\mathbb S^2}(u\cdot n)_+^3\,dn=(\pi/2)|u|^3\). Thus the energy dissipation and the normalized gain coefficient are
\[
J_e(f):=-\langle Q_e(f,f),|v|^2\rangle
=c_e\iint f(v)f(w)|v-w|^3\,dv\,dw,\qquad
c_e=\frac{\pi(1-e^2)}8>0,\qquad
a(f):=\frac{J_e(f)}{2E},\quad E=\tfrac32 .
\tag{2}
\]
Multiplying the collision kernel by a different fixed positive normalization only changes the time unit and multiplies both \(Q_e\) and \(a\) by that constant.

For clarity, start with the unnormalized free solution \(F(t,V)\) with \(\partial_tF=Q_e(F,F)\). Set
\[
r(t)=\left(\frac{\int |V|^2F(t,V)\,dV}{E}\right)^{1/2},
\qquad \tau(t)=\int_0^t r(u)\,du,\qquad
f(\tau(t),v)=r(t)^3 F(t,r(t)v).
\]
Hard-sphere homogeneity gives \(\partial_t[f(\tau(t),\cdot)]=r(t)Q_e(f,f)+(\dot r/r)\nabla_v\cdot(vf)\). Also \(2E r\dot r=-r^3J_e(f)\), hence \(\dot r/r=-r a(f)\). The resulting equation is
\[
\partial_\tau f=Q_e(f,f)-a(f)\nabla_v\cdot(vf).
\tag{3}
\]
For finite smooth moments these identities follow also by change of variables in weak tests. Equation (3) conserves the reduced energy \(E\), and is the journal Eq. (8), with \(a(f)=\mu_2(s)/d\) and \(\tau=2s/\kappa\). In particular a positive sign in \(\tau\) has the same sign in the authors' collision time \(s\) and locally in physical time. No physical thermostat is introduced: the anti-drift in (3) is the result of continually normalizing velocities by the evolving temperature.

For the reference \(g\), use [Mischler and Mouhot, *Cooling process … II* (2006), Eqs. (1.5)–(1.6), (1.16), and Theorem 1.1](https://doi.org/10.1007/s10955-006-9097-8) ([open text](https://arxiv.org/html/math/0607536)). For each \(0<e<1\) their theorem covers the physical three-dimensional kernel in (1). Indeed the change of scattering direction \(\omega=\hat u-2(\hat u\cdot n)n\) on the hemisphere \(\hat u\cdot n>0\) replaces \((u\cdot n)\,dn\) by \(|u|\,d\omega/4\), the constant angular kernel in dimension three. The theorem provides a radial strictly positive smooth fixed-rescaling profile \(G\) with mass one, mean zero, and two-sided exponential bounds. Dilate \(G\) to energy \(E\): for \(g(v)=\ell^3G(\ell v)\) one has \(E(g)=\ell^{-2}E(G)\), and \(Q_e(g,g)=\ell^{-1}\nabla_v\cdot(vg)\) if the coefficient for \(G\) was one. The second-moment equation identifies this coefficient with \(a(g)\). We therefore use
\[
Q_e(g,g)=a(g)\nabla_v\cdot(vg),\qquad
k_1 e^{-k_2|v|}\le g(v)\le k_3e^{-k_4|v|},
\tag{4}
\]
for positive constants depending on the profile. The statement below applies to every radial, smooth profile satisfying (4). [Mischler and Mouhot (2009), Theorem 1.1 and the convergence result](https://doi.org/10.1007/s00220-009-0773-9) identify the unique, attracting rescaled profile for a nonempty interval of inelasticities near \(e=1\); normalized by \(E\) this is unambiguously the physical homogeneous cooling state. Hence the counterexample does not rely on any choice among competing profiles. We do not invoke uniqueness at stronger inelasticities.

### 3. A compact perturbation that detects the normalization drift

Let \(B(v)=-v\cdot\nabla\log g(v)\), a continuous radial function. It is not of the form \(b_0+b_1|v|^2\): integrating that radial differential equation would give
\[
g(r)=C r^{-b_0}\exp(-b_1r^2/2).
\]
The value \(0<g(0)<\infty\) would force \(b_0=0\); integrability would force \(b_1>0\); and the exponential lower bound in (4) rules out that Gaussian.

Thus three positive radii can be chosen on which the rows \((1,r^2,B(r))\) form a nonsingular matrix. Take three smooth radial probability bumps near these radii. The matrix of their integrals against \(1,|v|^2,B\) remains nonsingular by continuity. An exact linear combination gives a radial \(\chi\in C_c^\infty(\mathbb R^3)\) satisfying
\[
\int\chi=0,\qquad \int |v|^2\chi(v)\,dv=0,\qquad \int B\chi=1 .
\tag{5}
\]
For each sufficiently small fixed \(\epsilon>0\), \(f_\epsilon=g+\epsilon\chi\) is positive, radial and \(f_\epsilon\ge3g/4\). It has the required mass and energy (and zero momentum by radiality).

If \(f-g\) is smooth, compactly supported, of zero mass, and \(f>0\), put \(\psi_f=\log(f/g)\), which is itself smooth and compactly supported. An identity used throughout is
\[
A(f):=\int f(v)\,v\cdot\nabla\psi_f(v)\,dv
   =\int (f-g) B\,dv .
\tag{6}
\]
Indeed \(f\nabla\psi_f=\nabla(f-g)-(f-g)\nabla\log g\), and the integral of \(v\cdot\nabla(f-g)\) equals \(-3\int(f-g)=0\). This avoids assuming a pointwise derivative estimate on the cooling tail. For \(f_\epsilon\), \(A(f_\epsilon)=\epsilon\).

### 4. The sparse fast shell

Let \(\eta\) be a nonnegative radial \(C_c^\infty\) probability density supported in \(1<|v|<2\), with energy \(E_\eta=\int |v|^2\eta(v)\,dv>0\). Let \(\eta_R(v)=R^{-3}\eta(v/R)\) and \(\delta_R=R^{-5/2}\). Pick two fixed nonnegative smooth compact radial probability bumps \(\rho_0,\rho_1\) with energies \(E_0<E_1\). Form
\[
f_R=f_\epsilon+\delta_R\eta_R+\gamma_0(R)\rho_0+\gamma_1(R)\rho_1,
\tag{7}
\]
where the unique compensators satisfy
\(\gamma_0+\gamma_1=-\delta_R\) and \(E_0\gamma_0+E_1\gamma_1=-\delta_R R^2 E_\eta\). In particular \(\gamma_1=-\delta_R(R^2E_\eta-E_0)/(E_1-E_0)\) and \(\gamma_0=-\delta_R-\gamma_1\). Both are \(O(\delta_R R^2)=o(1)\). The laws \(f_R\) are smooth, radial, probability densities with energy exactly \(E\). For all large \(R\), the possibly negative corrections act where \(g\) has a positive minimum, so \(f_R\ge g/2\). Moreover \(\sup_R\|f_R\|_\infty<\infty\), and each \(f_R=g\) outside a compact set. These data have all moments and the same eventual exponential tail as \(g\).

Write \(\psi_R=\log(f_R/g)\). By (4) and the bounds just shown,
\[
|\psi_R(v)|\le C(1+|v|)
\tag{8}
\]
with \(C\) independent of \(R\); separately, for each \(R\), \(\psi_R\) is compactly supported. The contribution of the added shell to \(A(f_R)\) is small. In fact
\[
\left|\int \eta_R B\right|
=\left|\int \log g(v)\,\nabla_v\cdot(v\eta_R(v))\,dv\right|
\le C_\eta(1+R).
\tag{9}
\]
Here \(\|\nabla\cdot(v\eta_R)\|_1=\|\nabla\cdot(v\eta)\|_1\), and (4) bounds \(|\log g|\) linearly on the shell. Equations (5)–(7) therefore show \(A(f_R)=\epsilon+o(1)\).

The direct collision pairing remains bounded on both sides:
\[
\left|\langle Q_e(f_R,f_R),\psi_R\rangle\right|\le C' ,
\tag{10}
\]
uniformly in large \(R\). To see this, in (1) use (8), \(|v'|+|w'|\le \sqrt2(|v|+|w|)\), and \((u\cdot n)_+\le |v|+|w|\). The product is bounded by a constant times \(1+|v|^2+|w|^2\), integrable with uniform integral due to the exact mass and energy constraints. In contrast, restricting (2) to one velocity in the shell and the other in \(|w|\le1\) gives
\[
a(f_R)\ge C''\delta_R(R-1)^3\longrightarrow+\infty .
\tag{11}
\]
The constant is positive for each fixed \(e<1\) and contains the \(g/2\) mass of the unit ball. Equation (11) uses the true cubic dissipation moment, not the bound on the rate of single hard-sphere collisions. Together (6), (9), (10), (11) prove
\[
\Gamma_R:=\langle Q_e(f_R,f_R),\psi_R\rangle+a(f_R)A(f_R)\longrightarrow+\infty .
\tag{12}
\]
The parameters can be chosen with arbitrarily small initial entropy: for fixed \(\epsilon\), \(f_R\to f_\epsilon\) in \(L^1(1+|v|^2)\), \(\psi_R\to\psi_\epsilon\) pointwise and (8) bounds the logarithms uniformly. To pass to the entropy limit, split the difference into \(\int(f_R-f_\epsilon)\psi_R\) (bounded by weighted \(L^1\)) and \(\int f_\epsilon(\psi_R-\psi_\epsilon)\) (dominated convergence). Then \(D(f_R\|g)\to D(f_\epsilon\|g)\), which tends to zero as \(\epsilon\downarrow0\) because \(f_\epsilon-g\) is small on a fixed compact set.

### 5. Strict entropy increase for the actual solution

Fix one \(R\) large enough that (12) is positive. The homogeneous hard-sphere Cauchy theory of [Mischler, Mouhot and Rodríguez Ricard (2006), Theorem 1.2 and Proposition 3.1](https://doi.org/10.1007/s10955-006-9096-9) ([open text](https://arxiv.org/html/math/0607535)) gives a solution \(F(t)\) continuous in \(L^1_2\) at \(t=0\), with a locally bounded fourth moment since \(f_R\) has one. Interpolation gives continuity in \(L^1_3\) near zero. The energy is positive there, and the normalization in §2 preserves this continuity. For the fixed compact smooth \(\psi_R\), the collision pairing is continuous at zero by (1) and \(L^1_1\) continuity, and the drift coefficient is continuous by (2) and \(L^1_3\) continuity. Thus the weak evolution \(L_R(\tau)=\int f(\tau,v)\psi_R(v)\,dv\) has right derivative \(\Gamma_R\) at zero. Equivalently, to obtain only a lower derivative one can use \(L^1_2\) continuity and lower semicontinuity of the nonnegative cubic-dissipation integral, since the multiplier \(\int f(\tau) v\cdot\nabla\psi_R\) is continuous and strictly positive near zero. Finite small-time \(D(f(\tau)\|g)\) follows from the local \(L^p\) bound for some \(p>1\) (e.g. Mischler–Mouhot 2006 II, Theorem 1.3(i) in fixed-drift variables and a local dilation) and the moment bound in combination with the lower bound on \(g\) in (4).

Use the pointwise supporting inequality for the convex function \(z\log z-z+1\), applied with \(z=f(\tau,v)/g(v)\) and base point \(f_R(v)/g(v)>0\). Integration gives
\[
D(f(\tau)\|g)-D(f_R\|g)
\ge
\int \psi_R(v)[f(\tau,v)-f_R(v)]\,dv .
\tag{13}
\]
Consequently \(\liminf_{\tau\downarrow0}[D(f(\tau)\|g)-D(f_R\|g)]/\tau\ge\Gamma_R>0\). In particular the actual entropy increases relative to its initial value for every sufficiently small positive time. This establishes the counterexample without assuming an entropy chain rule for the full solution. For any prescribed positive entropy tolerance and any prescribed right-slope lower bound, first select \(\epsilon\) and then sufficiently large finite \(R\) as in §4. This proves the quantitative claims in the abstract.

### 6. Interpretation and limits

Thermal scaling puts most velocities on a moving scale. A small population of fast particles can dominate the instantaneous loss of temperature because collision frequency contributes one factor of relative speed and the energy loss contributes two. For these data the direct collision pairing at the initial state has only a quadratic growth bound: the logarithm of the exact reference density grows at most linearly. The difference of the moment orders allows the temperature normalization term to dominate with the opposite sign. The non-Gaussian score of the cooling profile supplies the required sign through a perturbation which does not change temperature.

The result negates the universal sign proposed in the instantaneous-temperature-normalized one-particle hard-sphere model; it does not invalidate simulations of the particular initial states in the source papers or preclude convergence to the cooling profile. It does not claim a counterexample to the exact finite-particle Markov statement, or to \(e=1\), for which (2) vanishes. The model used is specifically the physical three-dimensional hard-sphere operator; analogous statements in other dimensions/binary collision models need appropriate existence and tail bounds for the selected cooling profile. Part II proves the local strengthening in the third-moment norm. Part III addresses constant anti-drift separately.


## Part II: Local failure of the granular HCS entropy in the third-moment norm

### Statement

Consider the physical homogeneous inelastic hard-sphere model in three dimensions at any fixed restitution coefficient \(0<e<1\). Let \(g\) be a positive smooth radial HCS as in [Mischler–Mouhot 2006, Theorem 1.1](https://arxiv.org/html/math/0607536), normalized to unit mass, zero momentum, and second moment \(E=3/2\). Write \(Q_e\) for the hard-sphere operator, \(D(f\|g)\) for relative entropy, \(a(f)=c_e(2E)^{-1}\iint f(v)f(w)|v-w|^3\,dv\,dw\) with \(c_e>0\), and evolve
\[
\partial_\tau f=Q_e(f,f)-a(f)\,\nabla_v\cdot(vf).
\tag{S1}
\]
This is the instantaneous-temperature rescaling in [Megías–Santos 2020, Eq. (8) and §3.2](https://doi.org/10.3390/e22111308), not constant anti-drift. For every \(\zeta>0\) there is a positive smooth radial initial density \(f_0\) of the same mass, momentum and energy, agreeing with \(g\) outside a compact set, such that
\[
\|f_0-g\|_{L^1(1+|v|^3)}<\zeta,\qquad D(f_0\|g)<\zeta,
\qquad
\liminf_{\tau\downarrow0}
\frac{D(f(\tau)\|g)-D(f_0\|g)}{\tau}>0 .
\tag{S2}
\]
In particular this failure of the entropy sign does not require an unbounded initial cooling coefficient. The map \(a\) is Lipschitz on bounded subsets of the mass-one \(L^1(1+|v|^3)\) space, and the witness coefficients tend to \(a(g)\) as the neighborhood shrinks.

### First-order drift signal and second-order baseline rate

Write \(B(v)=-v\cdot\nabla\log g(v)\). The positive finite value of \(g(0)\) and its exponential lower bound show \(B\notin\operatorname{span}\{1,|v|^2\}\): the radial solution for an affine \(B\) would be a Gaussian times a power, with the power forced to vanish at zero, inconsistent with the lower tail bound. Fix a radial \(\chi\in C_c^\infty\) with \(\int\chi=\int |v|^2\chi=0\) and \(\int \chi B=1\); it is constructed from three bumps at radii where the evaluation matrix is nonsingular. For sufficiently small \(\epsilon>0\), put \(g_\epsilon=g+\epsilon\chi\), \(\psi_\epsilon=\log(g_\epsilon/g)\). The logarithms have one common compact support and \(\|\psi_\epsilon\|_{C^1}\le C\epsilon\).

For any smooth positive compact perturbation \(f\) of \(g\) preserving mass, set \(\psi_f=\log(f/g)\). The identity
\[
A(f):=\int f\,v\cdot\nabla\psi_f=\int(f-g)B
\]
follows from \(f\nabla\psi_f=\nabla(f-g)-(f-g)\nabla\log g\), integrating the first term by parts. In particular \(A(g_\epsilon)=\epsilon\). Define
\[
\Gamma(f)=\langle Q_e(f,f),\psi_f\rangle+a(f)A(f).
\]
The unperturbed profile satisfies \(Q_e(g,g)-a(g)\nabla\cdot(vg)=0\). Test this stationary equation against the new test \(\psi_\epsilon\) before subtracting it:
\[
\begin{aligned}
\Gamma(g_\epsilon)
={}&\langle Q_e(g_\epsilon,g_\epsilon)-Q_e(g,g),\psi_\epsilon\rangle\\
&+[a(g_\epsilon)-a(g)]\int g\,v\cdot\nabla\psi_\epsilon
+a(g_\epsilon)\int(g_\epsilon-g)v\cdot\nabla\psi_\epsilon.
\end{aligned}
\tag{S3}
\]
The weak collision formula gives an upper bound for the absolute value of the first line by \(C\|\psi_\epsilon\|_\infty\|g_\epsilon-g\|_{L^1_1}\): the collision kernel integrated in the angular direction is at most constant times \(|v|+|w|\). The cubic-moment formula similarly gives \(|a(g_\epsilon)-a(g)|\le C\epsilon\), using \(|v-w|^3\le 4(|v|^3+|w|^3)\) and the product expansion. The remaining integrals are \(O(\epsilon)\) and \(O(\epsilon^2)\), respectively, due to the common compact support and the \(C^1\) log estimate. Thus for a constant \(C_0\), independent of small \(\epsilon\),
\[
|\Gamma(g_\epsilon)|\le C_0\epsilon^2 .
\tag{S4}
\]
This subtraction is necessary: the separate collision and normalization terms can each be first order in \(\epsilon\).

### A shell with vanishing second-moment cost and fixed controlled cooling increment

Let \(\eta\) be a smooth radial probability density supported in \(1<|v|<2\), \(\eta_R(v)=R^{-3}\eta(v/R)\), with \(M_3=\int |v|^3\eta(v)>0\). Now use mass \(\delta_R=M\epsilon R^{-3}\), for a positive constant \(M\) chosen below. Set
\[
f_{\epsilon,R}=k_{\epsilon,R}+\delta_R\eta_R,\qquad
k_{\epsilon,R}=g_\epsilon+\gamma_0(R)\rho_0+\gamma_1(R)\rho_1 ,
\]
with fixed radial compact probability densities \(\rho_0,\rho_1\) of distinct energies, and solve the two linear conditions that \(f_{\epsilon,R}-g_\epsilon\) has zero mass and energy. The two coefficients are \(O(M\epsilon/R)\). Fix \(M\) and small \(\epsilon>0\) and take \(R\) large. These data satisfy \(f_{\epsilon,R}\ge g/2>0\), have uniformly bounded ordinary \(L^\infty\) norm, and agree with \(g\) outside a compact set for each \(R\) individually. Also
\[
\begin{aligned}
&k_{\epsilon,R}\to g_\epsilon \text{ in }L^1(1+|v|^3),\qquad
 f_{\epsilon,R}\to g_\epsilon \text{ in }L^1(1+|v|^2),\\
&\limsup_{R\to\infty}\|f_{\epsilon,R}-g\|_{L^1(1+|v|^3)}
\le \epsilon\|\chi\|_{L^1(1+|v|^3)}+M\epsilon M_3 .
\end{aligned}
\tag{S5}
\]
These statements use the exact mass-energy compensation and the fact that \(\int |v|^q\eta_R=R^q\int |u|^q\eta(u)\,du\).

Expansion of the two factors in the dissipation integral gives
\[
a(f_{\epsilon,R})\longrightarrow a(g_\epsilon)+\frac{c_e}{E}M_3 M\epsilon .
\tag{S6}
\]
Indeed, the term with both factors \(k_{\epsilon,R}\) converges by (S5) in \(L^1(1+|v|^3)\). Dividing the core-shell cross term before multiplication by \(2\delta_R\) by \(R^3\) leaves
\[
\iint k_{\epsilon,R}(w)\eta(u)|u-w/R|^3\,du\,dw\longrightarrow M_3
\]
by dominated convergence for \(g_\epsilon\) and the vanishing compact correction; the limiting core mass is one. The shell-shell term is \(O(\delta_R^2 R^3)=o(1)\). This gives (S6) with the factor \(c_e/(2E)\) in (S1) and the factor two from the cross term.

The direct collision entropy pairing has a different limit. Write \(\psi_{\epsilon,R}=\log(f_{\epsilon,R}/g)\). It tends pointwise to \(\psi_\epsilon\), is smooth and compactly supported for each \(R\), and satisfies the uniform \(C(1+|v|)\) envelope from the two-sided bounds for \(g\) and the comparison \(f_{\epsilon,R}\ge g/2\). For this envelope the integrated weak collision test in Part I, (1) is bounded by \(C(1+|v|^2+|w|^2)\). Therefore the difference replacing \(f_{\epsilon,R}f_{\epsilon,R}\) by \(g_\epsilon g_\epsilon\) inside the pairing tends to zero by the weighted \(L^1_2\) convergence and the product expansion. With the density factors fixed, the test evaluated at any fixed pre- and postcollisional velocities converges pointwise, and the same envelope gives dominated convergence in the three integration variables. It follows that
\[
\langle Q_e(f_{\epsilon,R},f_{\epsilon,R}),\psi_{\epsilon,R}\rangle
\longrightarrow
\langle Q_e(g_\epsilon,g_\epsilon),\psi_\epsilon\rangle .
\tag{S7}
\]
Also \(A(f_{\epsilon,R})\to A(g_\epsilon)=\epsilon\): the compact corrections vanish on the bounded part of \(B\), and \(\int \eta_R B=\int\log g\,\nabla\cdot(v\eta_R)=O(1+R)\), so the shell contribution vanishes.

Combining (S4), (S6), and (S7),
\[
\Gamma(f_{\epsilon,R})\ \longrightarrow\
\Gamma(g_\epsilon)+\frac{c_e}{E}M_3 M\epsilon^2 .
\tag{S8}
\]
Choose \(M\) so that \(c_e M_3 M/E>C_0+1\). The limit is at least \(\epsilon^2\). In particular, after fixing small \(\epsilon\), some finite sufficiently large \(R\) gives \(\Gamma(f_{\epsilon,R})>\epsilon^2/2\). First choosing \(\epsilon\) arbitrarily small and then taking this \(R\) gives the weighted proximity in (S2) from (S5). The entropy proximity follows from pointwise log convergence, the linear envelope, and \(L^1_2\) convergence, which give \(D(f_{\epsilon,R}\|g)\to D(g_\epsilon\|g)\). The latter is \(O(\epsilon^2)\) because the perturbation is supported in a fixed compact set with \(g\) bounded away from zero there, and \(z\log z-z+1\) vanishes to second order at one.

Finally the existence and weak short-time testing in Part I, Section 5, apply to each \(f_{\epsilon,R}\) (smooth with finite moments and the eventual HCS tail). The convex support inequality at its compact log test gives lower right Dini slope at least \(\Gamma(f_{\epsilon,R})\), proving the strict sign in (S2).

The key separation in (S6)–(S7) is convergence in the collision pairing versus a controlled nonzero change of the cubic moment. It shows the obstruction is local in the natural temperature-dissipation norm, but does not determine the sign for all substantially stronger perturbation norms or for the older fixed anti-drift formulation. No numerical certificate is used.


## Part III: Failure of the granular one-particle H conjecture with the original constant Gaussian thermostat

García de Soria, Maynar, Mischler, Mouhot, Rey and Trizac conjectured that the one-particle relative entropy with respect to the homogeneous cooling profile is nonincreasing in their constant anti-drift self-similar Boltzmann model. We construct counterexamples in that exact model, for every physical inelastic hard-sphere restitution coefficient \(0<e<1\), relative to its smooth radial cooling profile. The initial data can have precisely the reference mass, momentum and energy and converge to it in a weak exponential weight and in every fixed Sobolev norm. In the proven near-elastic attraction range, the reference is the actual long-time limit of these same data. The mechanism is a *direct collisional* increase: a hot–cold collision can increase the sum of the speeds while decreasing the sum of the squares, and the reference has a linear logarithmic high-velocity cost. The thermostat coefficient is not changed between states.

### 1. The original problem and the result

The unforced one-particle equation (30) of [García de Soria et al., *Towards an H-theorem for granular gases*, J. Stat. Mech. P11009 (2015)](https://arxiv.org/pdf/1508.06838v1#page=5) is
\[
           \partial_t f=Q_e(f,f)-a\nabla_v\cdot(vf),\qquad a=B/2>0
 \tag{1}
\]
with *constant* \(a\); the effective thermal scale is defined in their (12). We use the physical three-dimensional hard-sphere choice \(\gamma=1\) with constant restitution \(e\). Their central conjecture in §IV, particularly (42), is that the relative entropy to the steady profile in these variables is nonincreasing. Equations (30) and (31) are different models: we use the unforced constant Gaussian anti-drift (30), not the stochastically driven model (31). Equation (30) also differs away from self-similar trajectories from instantaneous-temperature normalization, which replaces \(a\) by the current cubic dissipation coefficient. Parts I and II give counterexamples for the instantaneous-temperature model.

Let \(g\) be a smooth radial positive stationary profile of mass one and zero mean for (1), with
\[
         C_1^{-1}e^{-C_2|v|}\ \le\ g(v)\ \le\ C_3e^{-C_4|v|}
             \qquad(v\in\mathbb R^3)
 \tag{2}
\]
for positive constants. Existence of such a profile at \(a=1\) for every \(0<e<1\) is [Mischler–Mouhot, *Cooling process for inelastic Boltzmann equations for hard spheres II*, Theorem 1.1](https://arxiv.org/pdf/math/0607536#page=8). A fixed spatial dilation in velocity gives it for any \(a>0\), by hard-sphere degree-one scaling: if \(g_1\) is the unit-drift profile, \(g_a(v)=a^{-3}g_1(v/a)\) gives \(Q_e(g_a,g_a)=a\nabla\cdot(vg_a)\). Let \(D(f\Vert g)=\int f\log(f/g)\) for mass-one \(f\).

**Theorem.** For each fixed \(e\in(0,1)\) and \(a>0\) there is an \(s_0>0\) and a sequence of smooth, strictly positive, radial mass-one initial densities \(f_R\) having energy \(\int |v|^2g(v)\,dv\) and agreeing with \(g\) outside a compact set, such that
\[
 \|f_R-g\|_{L^1(e^{s_0|v|})}+\|f_R-g\|_{H^k}+D(f_R\Vert g)\longrightarrow0
                     \quad\text{for every fixed }k\ge0.
 \tag{3}
\]
For every sufficiently large member of this sequence, the actual solution of (1) has
\[
        \liminf_{t\downarrow0}
        \frac{D(f(t)\Vert g)-D(f_R\Vert g)}{t}>0 .
 \tag{4}
\]
For the near-elastic range in Proposition 6.4 of [Mischler–Mouhot, *Stability, convergence to self-similarity and elastic limit*, Commun. Math. Phys. 288 (2009), 431–502](https://arxiv.org/pdf/math/0701449#page=58), \(g\) can be taken as their unique attracting profile; the solutions just constructed converge to it. Outside that known attraction range, the assertion is (4) relative to the displayed stationary cooling profile, not a new global convergence or uniqueness theorem.

### 2. The logarithmic cost of the steady tail

Write \(\chi(v)=-\log g(v)=\chi_0(|v|)\). By (2), \(|\chi_0(r)|\le C(1+r)\) and
\[
              \Gamma=\liminf_{r\to\infty}\frac{\chi_0(r)}r
                         \quad\text{satisfies }0<\Gamma<\infty .
 \tag{5}
\]
We do *not* assume or need a sharp radial tail equivalent. To find a usable shell, we also need a one-sided derivative bound. Write \(Q_e(g,g)=Q_e^+(g,g)-\nu_g g\), where \(Q_e^+\ge0\) and \(\nu_g(v)\le C(1+|v|)\) by unit mass and finite first moment. The radial stationary equation gives
\[
    a r\chi_0'(r)=3a+\nu_g(r)-Q_e^+(g,g)(r)/g(r)\le C(1+r).
\]
Thus \(\chi_0'(r)\le C\) for \(r\ge1\). This equation may be read first a.e.; its one-sided consequence extends by the smooth positive \(g\). Choose \(R\to\infty\) along any sequence with \(\chi_0(R)/R\to\Gamma\). On each outward shell \([R,R+1]\) we have both
\[
 \sup_{R\le r\le R+1}\chi_0(r)\le \chi_0(R)+C,\qquad
 \operatorname{osc}_{[R,R+1]}\chi_0=o(R).
 \tag{6}
\]
For the lower side of the oscillation bound, (5) supplies \(\chi_0(r)\ge(\Gamma-o(1))r\) for all \(r\ge R\), while \(\chi_0(R)=(\Gamma+o(1))R\). Thus even an unknown negative derivative cannot create a leading adverse drift signal across this shell.

### 3. Preparing the data

Choose a small fixed \(\lambda>0\), specified in §4, and let \(m_R=e^{-\lambda R}\), \(\eta_R=m_R R^2\). A smooth radial probability bump \(H_R\) is supported in \(R<|v|<R+1\). More precisely take a fixed nonnegative smooth function of \(|v|-R\), compactly supported in \((0,1)\) and not zero, and divide it by its three-dimensional integral. Its normalization is comparable to \(R^2\). Set
\[
   p_R=m_R H_R,\qquad B_R=e^{-2\lambda R}\,b(v/R),\qquad P_R=p_R+B_R ,
\]
where \(b\in C_c^\infty(\mathbb R^3)\) is radial, \(0\le b\le1\), identically 1 on \(|v|\le2\), zero for \(|v|\ge3\). The auxiliary \(B_R\) only supplies a polynomial-in-\(R\) volume of small positive density at possible outgoing velocities; its second moment is \(o(\eta_R)\). In particular
\[
 \|p_R\|_{L^1(1+|v|^2)}\asymp \eta_R,\qquad
 \|P_R\|_{L^1(1+|v|)}=o(\eta_R),\qquad
 \|B_R\|_{L^1(1+|v|^2)}=o(\eta_R).
 \tag{7}
\]
Fix two radial smooth compact probability bumps with different second moments. Take the unique real linear combination \(w_R\) of these bumps so that \(f_R=g+w_R+P_R\) has the mass and energy of \(g\); the coefficients are \(O(\eta_R)\) by invertibility of the two-by-two moment matrix. Radial symmetry gives zero momentum. Write \(G_R=g+w_R\). For sufficiently large \(R\), \(G_R\ge g/2\) everywhere by positivity of \(g\) on the fixed support. Thus \(f_R>0\) and both \(G_R-g\) and \(f_R-g\) are smooth and compactly supported. The second moment correction affects neither the positivity nor the exact exponential tails of \(g\) outside the modifications.

For any \(s_0<\lambda/2\) small enough also that \(g\in L^1(e^{s_0|v|})\), the tail perturbations converge to zero in this norm: the exponents are at most \((-\lambda+s_0)R+O(1)\) for the shell and \((-2\lambda+3s_0)R\) for the filler, in addition to polynomial volume factors. They also tend to zero in every fixed Sobolev norm, since the shell derivatives are polynomially bounded and the two amplitudes are exponentially small. The compact correction tends to zero in all these norms by its \(O(\eta_R)\) coefficients.

Let
\[
 \psi_R=\log(f_R/g),\qquad \psi_R^0=\log(G_R/g),\qquad
 d_R=\psi_R-\psi_R^0=\log(1+P_R/G_R)\ge0 .
 \tag{8}
\]
These functions are smooth and compactly supported for each fixed \(R\). We have
\[
  \|\psi_R^0\|_{C^1}=O(\eta_R),\qquad
  \psi_R\ge-C\eta_R,\qquad
  |\psi_R(v)|+|d_R(v)|\le C(1+|v|),\qquad
  d_R(v)\to0\quad\text{pointwise}.
 \tag{9}
\]
The uniform upper bounds use (2) and the uniform upper bounds on \(f_R,G_R\). On the fixed support of \(w_R\), \(g\) has a positive lower bound and a smooth logarithm. As a consequence \(D(f_R\Vert g)\to0\): integrate \(\psi_R\) against \(g\) by dominated convergence, and use (7), (9) for the tail and the compact correction. This completes (3).

### 4. An increase comes directly from binary collisions

For clarity use the impact-direction expression for the three-dimensional hard-sphere weak form. Write \(u=v-w,\ q=(1+e)/2\), let \(n\) be a unit impact vector, and put
\[
      v'=v-q(u\cdot n)n,\qquad w'=w+q(u\cdot n)n .
\]
The angular probability \(\omega_{\hat u}(dn)\) has density proportional to \((\hat u\cdot n)_+\) with respect to sphere area. A positive constant \(c_{\rm hs}\) includes the angular normalizer and the conventional collision time scale. Defining
\(\Delta\psi=\psi(v')+\psi(w')-\psi(v)-\psi(w)\), the weak quadratic form is \(c_{\rm hs}\,\iint f(v)f(w)|u|\int\Delta\psi\,d\omega_{\hat u}/2\), with the diagonal harmless. This is the same physical kernel as the constant angular kernel in the corresponding postcollisional-relative-direction parametrization in dimension three. The cross term between two distinct densities has the factor two from symmetry, so no \(1/2\) remains in that term.

For a fast \(v\) and a bounded \(w\), write \(t=\hat u\cdot n\in[0,1]\) on the impact hemisphere. Then the corresponding postcollisional speeds for the pair \((u,0)\), divided by \(|u|\), are
\[
      s_1(t)=\sqrt{1-q(2-q)t^2},\qquad s_2(t)=qt .
\]
They satisfy \(s_1+s_2>1\) at \(0<t<1\), since
\(1-q(2-q)t^2-(1-qt)^2=2qt(1-t)>0\).
Thus
\[
     A_e=\int (s_1(t)+s_2(t)-1)\,d\omega_{\hat u}(n)>0
 \tag{10}
\]
independently of \(\hat u\). Choose \(0<\lambda<\Gamma A_e/16\) in §3, further decreasing it if needed for (3). The geometric fact (10) concerns the *sum* of speeds, not the energy: the inelastic collision is still energy-dissipating.

Fix a bound \(W<\infty\) for the background velocity. For \(R\le|v|\le R+1\) and \(|w|\le W\), both \(|v'|\) and \(|w'|\) are at most \(2R\) for sufficiently large \(R\), by nonincrease of the sum of squares. Thus \(B_R(v'),B_R(w')=e^{-2\lambda R}\), and
\[
      \psi_R(v')+\psi_R(w')\ge \chi_0(|v'|)+\chi_0(|w'|)-4\lambda R.
 \tag{11}
\]
For each fixed \(\varepsilon>0\), by (5) we have \(\chi_0(r)\ge(\Gamma-\varepsilon)r-C_\varepsilon\) for every \(r\ge0\), so this works also when one outgoing speed is small. The actual speeds differ from \(|u|s_1,|u|s_2\) by at most \(|w|\) each: the pair starting at \((v,w)\) is the translated pair starting at \((u,0)\). Also \(|u|/R\to1\) uniformly in this bounded-\(w\) comparison. By (6) and the boundedness of \(f_R\), the incoming \(\psi_R(v)\) is at most \((\Gamma+o(1))R\); the incoming \(\psi_R(w)\) is \(O_W(1)\). These estimates and (10)–(11) show, first choosing \(\varepsilon\) small, then taking \(R\) large for this \(W\), that
\[
       \frac1R\int\Delta\psi_R\,d\omega_{\hat u}(n)
                       \ge \tfrac12 \Gamma A_e>0
              \quad(R\le |v|\le R+1,\ |w|\le W).
 \tag{12}
\]
A smaller fixed positive constant would suffice.

For any \(v,w\), (9) and the energy inequality give
\[
   |u|\int|\Delta\psi_R|\,d\omega_{\hat u}\ \le C(1+|v|+|w|)^2
 \tag{13}
\]
with \(C\) independent of \(R\). Hence the part of the cross integral between \(p_R\) and \(G_R\) on \(|w|>W\), in absolute value, is at most \(C\eta_R\int_{|w|>W} (1+|w|)^2g(w)\,dw\) for \(W\) above the compact correction, by (13). Choose \(W\) sufficiently large to make this smaller than half the positive coefficient from (12) and \(|u|/R\to1\) (the background mass inside \(W\) tends to that of \(g\)). With that \(W\) fixed take \(R\) large. Thus this cross term is bounded below by \(c_{g,e}\eta_R\). The tail self-interaction \(p_R\) with itself has absolute contribution \(O(m_R^2R^2)=o(\eta_R)\); all interactions involving \(B_R\) are \(o(\eta_R)\) by (7), (13) and the uniform bound on the total second moment. We have proved the direct positivity
\[
           \langle Q_e(f_R,f_R)-Q_e(G_R,G_R),\psi_R\rangle
                              \ge c_{g,e}'\eta_R
 \tag{14}
\]
for large \(R\) along the chosen sequence. Unlike the earlier instantaneous-drift construction, the hot–cold collision contribution here has the leading sign; the added filler prevents losing \(-\log g\) at the two outgoing velocities through the logarithm of the trial density.

### 5. The fixed drift and all remaining terms are smaller

For a smooth density \(F\) with compactly supported log ratio to \(g\), write
\[
       {\cal P}(F)=
       \langle Q_e(F,F)-a\nabla\cdot(vF),\log(F/g)\rangle .
\]
We use this as a weak pairing at the initial datum; no entropy chain rule for solutions is assumed. Let \(B_g(v)=v\cdot\nabla\chi(v)\). The drift pairings for \(f_R\) and \(G_R\) differ by exactly
\[
       a\int P_R(v)(B_g(v)-3)\,dv .
 \tag{15}
\]
Indeed in \(Fv\cdot\nabla\log(F/g)\) the term from \(Fv\cdot\nabla\log F\) is \(v\cdot\nabla F\), and its *difference* here integrates to \(-3\int P_R\), by compact support of \(P_R=f_R-G_R\); the other term is \(FB_g\). Thus (15) does not require assuming an absolute bound on the radial log derivative of \(g\). Integrate it by parts on the hot shell after subtracting the constant \(\chi_0(R)\):
\[
 \left|\int p_R B_g\right|=
 \left|\int\nabla\cdot(vp_R)(\chi(v)-\chi_0(R))\,dv\right|
      \le C m_R R\,\operatorname{osc}_{[R,R+1]}\chi_0
      =o(\eta_R).
\]
Here \(\|\nabla\cdot(vp_R)\|_1\le C m_R R\) by the explicit width-one bump. Similarly \(\|\nabla\cdot(vB_R)\|_1\le C e^{-2\lambda R}R^3\), and \(|\chi|\le C(1+R)\) on its support, so the filler's contribution to (15) is \(o(\eta_R)\). The term \(-3\int P_R\) is also smaller. This proves (15) is \(o(\eta_R)\) in absolute value, not just in sign.

By stationarity of \(g\), bilinearity of \(Q_e\), and \(\|\psi_R^0\|_{C^1}=O(\eta_R)\), the background pairing \({\cal P}(G_R)\) is \(O(\eta_R^2)\). The remaining collision test changes are
\[
 \langle Q_e(G_R,G_R),d_R\rangle
     = \langle Q_e(G_R,G_R)-Q_e(g,g),d_R\rangle
       +\langle Q_e(g,g),d_R\rangle.
\]
The first term is \(o(\eta_R)\) by (9), dominated convergence for each bilinear pairing with the fixed compact bump basis and \(g\), and the \(O(\eta_R)\) coefficients of \(w_R\). For the second term one needs a one-sided bound, not a fictitious uniform bound on the gain relative to \(g\). Because \(d_R\ge0\), \(Q_e^+\ge0\), \(\nu_g\le C(1+|v|)\), and \(g\,d_R\le gP_R/G_R\le2P_R\), we have
\[
       \langle Q_e(g,g),d_R\rangle
                 \ge -C\|P_R\|_{L^1(1+|v|)}=o(\eta_R)
                    \quad\hbox{as a lower bound}.
 \tag{16}
\]
Equations (14)–(16) give \({\cal P}(f_R)\ge c''_{g,e}\eta_R>0\) for all sufficiently large \(R\) in the sequence. In particular no varying normalization term is used to obtain the positive sign.

### 6. Actual solutions and the asymptotic reference

For each fixed \(R\), apply the usual homogeneous inelastic hard-sphere Cauchy theory [Mischler–Mouhot–Rodríguez Ricard, *Cooling process … I*, Theorem 1.2](https://arxiv.org/pdf/math/0607535#page=10) for finite third moment, zero momentum, and fixed restitution. Its physical solution \(F(\tau,v)\) is continuous in \(L^1_2\) for finite times. The change \(f(t,v)=e^{-3at}F((e^{at}-1)/a,e^{-at}v)\) gives the solution to precisely (1) by degree-one collision scaling, with the same continuity at zero. The weak pairing against each fixed \(\psi_R\) is continuously differentiable at the initial time: the collision pairing is continuous by (13) or the smaller bound for a bounded test and \(L^1_2\) continuity, and the drift test is bounded and has fixed compact support. Relative entropy is finite on a small time interval: e.g. the \(L^p,\ p>1\), control in [Mischler–Mouhot II, Theorem 1.3(i)](https://arxiv.org/pdf/math/0607536) for the fixed-drift rescaled solutions (change fixed scales for other \(a\)), together with the second moment and (2), suffices. Alternatively keep the following lower inequality with extended real entropy; it needs no global entropy chain rule.

For the convex function \(z\log z-z+1\), the supporting line at \(z=f_R(v)/g(v)>0\) gives
\[
 D(f(t)\Vert g)-D(f_R\Vert g)
                   \ge \int \psi_R(v)\,[f(t,v)-f_R(v)]\,dv.
\]
The quotient of the right-hand side by \(t\downarrow0\) tends to the positive \({\cal P}(f_R)\) just proved. This gives (4) for the actual Boltzmann solution.

Finally to identify the long-time reference where attraction is known, take \(a=\tau_e=1-e\) at mass one, as in [Mischler–Mouhot 2009, (1.29), Theorem 1.1(i), and Proposition 6.4](https://arxiv.org/pdf/math/0701449#page=58), or transfer by a fixed dilation to another \(a>0\). For \(e\) in the interval of Proposition 6.4, the mass-one zero-mean stationary state is unique, so by Theorem 1.1(i) it is the constructed radial \(g\). That proposition asks for bounded \(H^{k_1}\cap L^1(m^{-q_1})\) and small \(L^1(m^{-1})\) perturbation from \(g\), for a weight \(m=\exp(-a_1 |v|^s)\), \(0<s<1\), with the same mass and momentum. These are satisfied for all sufficiently large \(R\) by (3), including every fixed power of the subexponential weight. Its strict spectral decay in this range proves convergence to \(g\). Even with that asymptotic reference and even at the same initial temperature, the one-particle entropy first increases.

### 7. Precedence and limits

The target is García de Soria et al. (2015), §III Eq. (30) and §IV Eq. (42), in its constant anti-drift, physical hard-sphere, one-particle setting. Their perturbative quasi-elastic discussion following (43)–(44) explicitly does not settle functional-space regularity or uniformity; our localized perturbations are small in (3) but need not be small in a strong pointwise *relative* topology. We do not claim to negate the linear finite-\(N\) Markov entropy decrease proved there, the distinct diffusively driven equation (31), or the different Lyapunov functional constructed by Mischler–Mouhot (2009), Proposition 6.9. [Megías–Santos, *Kullback–Leibler Divergence of a Freely Cooling Granular Gas*, Entropy 22 (2020), 1308, Eq. (8)](https://doi.org/10.3390/e22111308) normalize by the instantaneous temperature; Parts I and II disprove the monotonicity in that formulation by changing the variable cooling coefficient with a fast tail. The present constant-coefficient counterexample uses (10)–(14) with no change in thermostat. The existence, exponential tail bounds and near-elastic stability of \(g\) are all old, assumed only in the exact scopes cited above; an exact value or a limit for its logarithmic slope is not required. There is no claim about elastic collisions, experiment, general dimension without the stated hard-sphere model, or every other entropy functional.

