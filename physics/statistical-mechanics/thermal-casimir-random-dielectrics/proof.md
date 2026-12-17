# From Random Dielectrics to the Thermal Casimir Force

Felix Dongting Fei · December 17, 2026

[Proof](proof.md) · [PDF](proof.pdf) · [LaTeX](proof.tex) · [Cite](citation.bib)

## 1. Question, model and result

Dean, Horgan, Naji and Podgornik [DHNP, last paragraph of the discussion, p. 13] ask whether the long-distance effective-medium description of the thermal van der Waals interaction survives when the dielectric varies in **all** directions. There are two readings to distinguish:

* The replacement by the bulk static effective tensor, [DHNP, (2)–(3)], is valid under the hypotheses below. The disorder can be strong, unbounded and long-range correlated. No mixing rate, independence of the slabs, or ergodicity under in-plane translations is needed.
* The scalar rule (32) there, special to layers, cannot simply be used with the one-point distribution in three dimensions. In fact with the same two phases, fractions and gap medium, even for macroscopically isotropic slabs, microstructure can take the large-distance interaction arbitrarily close to **either** ideal extreme in the theorem. We also give a distance-driven sign change of the force.

This concerns precisely the classical electrostatic Hamiltonian [DHNP, (4)] at temperature $T>0$, not the nonzero Matsubara frequencies. We treat the infinite-thickness model and a simultaneous large-volume limit. The interaction is normalized by infinite separation. We first state the results; §2 gives a Gaussian definition by removing cutoffs and checks its normalization.

Use coordinates $(x,z)$, $x\in\mathbb R^2$, with $z\ge0$ measured **into each slab** from its interface. The intervening space has thickness $d$ and scalar permittivity $\epsilon_0>0$. In slab $i$ the energy is
$$
 \tfrac12\int \nabla u\cdot a_i(x,z)\nabla u .
$$
Each $a_i$ is the restriction of a stationary ergodic measurable field of real positive definite symmetric $3\times3$ matrices, including the case of a scalar dielectric times the identity. Assume only
$$
 \mathbb E(\|a_i\|+\|a_i^{-1}\|)<\infty .                                \tag{1}
$$
For clarity, each marginal has a jointly measurable measure-preserving ergodic $\mathbb R^3$ action $\tau_y$ and $a_i(y)=a_i(\tau_y\omega_i)$; different marginals may have different actions. The joint law on the product of the marginal realizations is invariant under their simultaneous shifts by $(h,0)$, $h\in\mathbb R^2$. Write $\mathcal I$ for the invariant sigma-field of these shifts. Independent sampling suffices. The fields move with their respective interfaces when differentiating in $d$.

For a marginal, let $\mathcal V$ be the closure in the norm $(\mathbb E v\cdot a v)^{1/2}$ of gradients at $y=0$ of bounded smooth stationary potentials (one can use finite sums of smooth compactly supported convolutions of translates of bounded random variables). Define
$$
 p\cdot a^* p=\inf_{v\in\mathcal V}\mathbb E(p+v)\cdot a(p+v).           \tag{2}
$$
We use the energy completion of smooth configurations throughout. In particular, for singular weights (2) refers to that same completion, not an assertion that distinct possible Sobolev realizations agree. We verify its bulk meaning in §3. Locally bounded positive coefficients with locally bounded inverse, including continuous positive samples and ordinary finite-contrast mixtures, present no such local ambiguity.

For a constant matrix $A$ in the coordinates of its slab write
$$
 A=\begin{pmatrix}B&b\\ b^\top&c\end{pmatrix},\quad
 \sigma_A(n)=\sqrt{n^\top(cB-bb^\top)n},\quad
 r_A(n)=\frac{\sigma_A(n)-\epsilon_0}{\sigma_A(n)+\epsilon_0},
 \qquad n\in\mathbb S^1 .
$$
The sign of the mixed block $b$ is thus immaterial. Set
$$
 \mathcal H(A_1,A_2)=\int_{\mathbb S^1}
 {\rm Li}_3(r_{A_1}(n)r_{A_2}(n))\,\frac{dn}{2\pi},\qquad
 {\rm Li}_3(x)=\sum_{j=1}^\infty x^j/j^3 .                             \tag{3}
$$

**Theorem 1 (quenched Hamaker law).** Let $f_L(d)$ be the interaction free energy per area in the square $Q_L=(-L/2,L/2)^2$ with a Dirichlet lateral regulator, infinite depths and gap $d$. Almost surely the thermodynamic limit $f(d)=\lim_{L\to\infty} f_L(d)$ exists simultaneously for all $d>0$, locally uniformly with every derivative. For $j=0,1,\ldots$,
$$
 \lim_{d\to\infty} d^{2+j} f^{(j)}(d)
 =-\frac{k_B T}{16\pi}(-1)^j(j+1)!\,\mathcal H_\infty,\qquad
 \mathcal H_\infty=\mathcal H(a_1^*,a_2^*).                           \tag{4}
$$
The corresponding $d\downarrow0$ limit holds with
$$
 \mathcal H_0=\mathbb E[\mathcal H(a_1(0),a_2(0))\mid\mathcal I].          \tag{5}
$$
All limits also hold in every finite $L^p$ of disorder, $p\ge1$. Thus even without in-plane ergodicity the leading large-gap coefficient is deterministic. In the convention that negative pressure is attractive, the pressure $-f'(d)$ has large-gap coefficient $-k_B T\,\mathcal H_\infty/(8\pi)$ at scale $d^{-3}$. These are additive limit statements, also at zero coefficients.

**Theorem 2 (joint limits).** The same limits hold with $f_L^{(j)}$ in place of $f^{(j)}$, as $L\to\infty$ and $d\to\infty$ or $d\downarrow0$, provided $L/d\to\infty$. Finite slab depths $h_i$ with remote Dirichlet faces are also allowed when $h_i/d\to\infty$. Derivatives hold $L,h_i$ fixed before taking limits. For the joint limits one can alternatively periodize the samples laterally on $Q_L$ and use the zero-mode-subtracted periodic regulator of §2 (infinite depths). The almost sure claims hold along every prescribed sequence with these properties; for the Dirichlet joint limits the exceptional set can be chosen independently of the sequence.

For layers depending only on depth, with scalar permittivity $\epsilon$, (2) gives
$$
 a^*={\rm diag}(\mathbb E\epsilon,\mathbb E\epsilon,
                         1/\mathbb E\epsilon^{-1}).
$$
Thus $\sigma=\sqrt{\mathbb E\epsilon/\mathbb E\epsilon^{-1}}$ and (4) is [DHNP, (32)–(39)]. In particular the two limits are not consequences of averaging the bare permittivity. The leading large-gap range in (3) is
$$
 -3\zeta(3)/4\ \le\ \mathcal H_\infty\ \le\ \zeta(3).                   \tag{6}
$$
At every gap $-16\pi d^2 f(d)/(k_BT)$ also lies in (6); under (1) even for bounded scalar dielectrics convergence can be arbitrarily slow in mean absolute error (§7). Sharpness with identical constituent histograms in **both** slabs, and an example with short-gap attraction and long-gap repulsion, are proved in §6.

### Relation to previous work

[DHNP] gives the effective-tensor principle and layered local/bulk mechanisms; we do not assume (29)–(30). Non-specular scattering formulas are classical [LMR, (28); REGJK, (V.16)]. Composite mixing-rule and microstructure effects are known from [ES] and Sun–Hua–Goncharenko–Gao [PRA 87, 042509](https://doi.org/10.1103/PhysRevA.87.042509) (abstract). Repulsion and sign changes are also known [SM]. For scalar weights see [RR, Assumption 1, Theorems 3.1, 3.3] on bounded domains ($W^{1,1}$); for strong anisotropy and Sobolev conventions see [RZ, Theorem 3.4, Remark 3.5]. On fixed bounded domains under uniform ellipticity, [Rondi](https://arxiv.org/pdf/1411.1978), Theorems 3.1–3.2, gives boundary-map norm misfit lower semicontinuity under H-convergence and mean-zero $L^2$ Neumann-to-Dirichlet norm convergence; [Kenig–Lin–Shen](https://arxiv.org/pdf/1201.1440), Theorem 3.13, gives a periodic scalar symmetric Dirichlet-to-Neumann expansion. Here we prove the smooth-completion bulk argument and pass to the **noncommuting surface determinant and derivatives per area** for single realizations, without uniform reflection gap or ordering of large scales, distinguishing even equal-histogram three-directional geometries.

## 2. Gaussian interaction with no Fourier diagonality of the matter

Write $S$ for the lateral square, $H_S=\sqrt{-\Delta_S}$ with Dirichlet boundary, $D_S=\epsilon_0 H_S$, and $P_t^S=e^{-tH_S}$. On the full plane use the same notation with $S=\mathbb R^2$. Use the normalized boundary variable $X=D_S^{1/2}u(\cdot,0)$. Its squared norm is the minimum bulk energy **without** the factor $1/2$ on a semi-infinite gap medium at this trace, by scalar harmonic extension. For Dirichlet sides use smooth test functions compactly supported laterally and in depth, smooth up to $z=0$; a finite depth $h$ means support below $h$. For periodic sides use laterally smooth periodic tests with trace of mean zero, not requiring the potential itself to have mean zero at positive depth. Here $H_S$ and the boundary space omit the constant mode. Use the restriction of the coefficient to the square, with periodic repetition, no continuity required across its edges.

Define $\mathcal G_{a,S,h}$ as the closed space of pairs
$$
 (X,V)=(D_S^{1/2}u(\cdot,0),\,a^{1/2}\nabla u)
$$
obtained by completion in $L^2(S)\oplus L^2(S\times(0,h);\mathbb R^3)$. For a boundary vector $F$, minimize
$$
 \|X-F\|_2^2+\|V\|_2^2\quad\text{on }\mathcal G_{a,S,h}.              \tag{7}
$$
Let $C_{a,S,h} F$ be the minimizing $X$ and $R_{a,S,h}=I-2C_{a,S,h}$. Thus $C$ is a compression of an orthogonal projection, $0\le C\le I$, so $R$ is a self-adjoint contraction. This definition needs neither a pointwise normal derivative nor uniform boundedness of the Dirichlet-to-Neumann map. For a normalized surface stiffness matrix $A$ in a finite truncation, $C=(I+A)^{-1}$ and $R=(A-I)(A+I)^{-1}$. All operations on real spaces are complexified as needed. Squares below are open and axis-parallel in the chosen surface coordinates. Measurability for fixed boxes follows by projecting first onto spans from a countable smooth core, then passing to the limit; compact $C^1$ approximation suffices by local integrability in (1).

Suppress domain labels on the two slab reflections and the gap propagator. The interaction per area on a bounded square is
$$
 f_S(d)=\frac{k_B T}{2|S|}\log\det(I-R_1 P_d R_2 P_d)
       =-\frac{k_B T}{2|S|}\sum_{j\ge1}\frac{1}{j}
                  {\rm Tr}(R_1 P_d R_2 P_d)^j .                      \tag{8}
$$
We detail the normalization. On finitely many surface modes integrate first the slab variables of zero trace, retaining the two normalized surface stiffness matrices $A_1,A_2$. Write $A={\rm diag}(A_1,A_2)$ and $E$ for the off-diagonal block matrix with $P_d$ in both off-diagonal entries. The classical action of the gap at fixed endpoints has matrix $(I-E)(I+E)^{-1}$: its diagonal blocks are $\coth(dH_S)$ and off-diagonal blocks $-{\rm csch}(dH_S)$, from the scalar ODE. The Dirichlet fluctuation prefactor for mode $k>0$ is proportional to $(\sinh(kd))^{-1/2}$ by the Gaussian oscillator kernel [DHNP, (11)]. After removal of the extensive gap term and normalization at infinity this supplies $\det(I-P_d^2)^{-1/2}$. Thus the determinant in the free energy is
$$
 \det(I-P_d^2)\frac{\det(A+(I-E)(I+E)^{-1})}{\det(A+I)}
 =\det(I+{\rm diag}(R_1,R_2)E)=\det(I-R_1P_dR_2P_d).
$$
Here $\det(I+E)=\det(I-P_d^2)$; no commutation of the reflections with propagation is used.

To remove the cutoff use increasing eigenmode spaces and lift traces by a fixed smooth depth cutoff equal to 1 at zero. Include increasing finite spans dense among the zero-trace tests. The resulting closed span is exactly $\mathcal G$: smooth compact lateral traces have eigenmode expansions converging in $C^1$ (on squares, use smooth odd extensions), and each Dirichlet eigenmode times the lift is itself approximable by the core. For the latter, cut off in strips of width $\delta$ at the sides: because the eigenfunction vanishes there, the gradients stay bounded, giving convergence by local integrability, and the traces converge even in $H^1$. Periodic Fourier truncation is immediate. The finite minimizers therefore converge by orthogonal projection. Extend the finite reflections by zero on unused modes. Strong convergence and trace-class propagation give (8). Equivalently one can let depths tend to infinity first by exhaustion in the definition of $\mathcal G$.

The periodic convention removes the constant potential ambiguity. At infinite depth, constant shifts on an entire interface cost zero infimal energy in each slab: taper the constant in depth over a length $H$ with slope $O(1/H)$; the cost vanishes since $\int_{S\times(0,H)}\|a\|=O_S(H)$ almost surely by the one-dimensional ergodic theorem, first on countably many enclosing boxes. The gap zero-mode kernel, proportional to $d^{-1/2}\exp[-{\rm const}\,(u_1-u_2)^2/d]$, integrates to a separation-independent factor after dividing out the common constant shift. This motivates the mean-zero trace convention above; it is also an explicit finite-area regulator in its own right.

For complex $d$ with $\operatorname{Re}d>0$ the series is analytic. Schatten Hölder gives
$$
 \left|{\rm Tr}(R_1P_d R_2P_d)^j\right|
 \le {\rm Tr}\,P_{2j\,{\rm Re}\,d}
 \le C |S|/(j\,{\rm Re}\,d)^2 .                                       \tag{9}
$$
The first estimate takes the $2j$ propagation factors in Schatten class $2j$, all reflections in operator norm. The second follows by summing the square eigenfrequencies $\pi |m|/L$, $m\in\mathbb N^2$ positive in both coordinates, or $2\pi|m|/L$, $m\in\mathbb Z^2\setminus\{0\}$ for periodic sides, bounding the number of indices in each shell $l\le |m|<l+1$ by $Cl$ for $l\ge1$. In particular the series tail after rescaling by $(\operatorname{Re}d)^2$ is bounded uniformly by $C k_B T\sum_{j>J} j^{-3}$, even when there is no sample-independent bound $\|R_i\|<1$.

For real $d>0$, a convenient density for the $j$th trace is
$$
 \begin{split}
 k_{j,S,d}(x)
 &=\langle p_x,R_1P_dR_2(P_d R_1 P_d R_2)^{j-1}p_x\rangle,\qquad
 p_x=P_{d/2}\delta_x,\\
 |k_{j,S,d}(x)|&\le \|p_x\|^2=P_d(x,x)\le C d^{-2}.
 \end{split}                                                          \tag{10}
$$
Indeed integrating the rank-one operators $p_x\otimes p_x$ gives $P_d$. The diagonal bound follows from (9)'s sum and the uniform eigenfunction bounds or the plane multiplier. This is a bound for each fixed $j$; we use (9), **not** the absolute majorant in (10), to sum the traces. Formula (10) also makes sense on the plane.

## 3. Bulk limits for bounded energy

We supply the underlying compactness and variational argument. Write $a_t(y)=a(ty)$, $y=(x,z)$. There are two almost-sure local limits, as $t\to\infty$ with $A=a^*$ and as $t\downarrow0$ with $A=a(0)$. In the second case take the simultaneous Lebesgue points of the entries of $a$ and $a^{-1}$ at the origin; they hold with probability one by stationarity, Fubini and differentiation. Values on exceptional spatial null sets do not affect the statement. In either case the families of $\|a_t\|,\|a_t^{-1}\|$ along the limit are uniformly integrable on bounded sets. For the large scale this follows from the spatial ergodic theorem on expanding boxes applied to the variables and to their tails above integer thresholds. For the small scale it follows from local $L^1$ convergence. We use the multiparameter pointwise ergodic theorem in the usual form for box averages, giving conditional expectation on the invariant sigma-field, and hence expectation for ergodic actions; see also [RR, Theorem 2.2] for the ergodic case. Using a countable family of rational boxes and the tail bounds gives weak $L^1$ convergence locally against bounded tests for each of the countably many stationary integrable quantities below.

### 3.1 The cell flux

For (2) let $v_p$ be the minimizer. The space embeds in $L^1$ by (1) and all its vectors have zero mean by stationarity. Thus
$$
 \|\mathbb E a^{-1}\|^{-1}|p|^2\le p\cdot a^*p\le\|\mathbb E a\|\,|p|^2 .
$$
The minimizer depends linearly on $p$ by Hilbert projection. For $J_p=a(p+v_p)$, orthogonality and polarization give
$$
 \mathbb E J_p=a^* p,\qquad
 \mathbb E (J_p\cdot a^{-1}J_p)=p\cdot a^*p,\qquad
 {\rm div}_y J_p(\tau_y\omega)=0 .                                     \tag{11}
$$
The last identity is distributional almost surely. Indeed $J_p$ is integrable by (1), and testing orthogonality against gradients of convolutions with arbitrary bounded random variables, then using stationarity to move the shifts, tests the distributional divergence against each smooth compactly supported convolution kernel. Use a countable dense set of kernels. Only rational $p$ are needed in the lower bound. In particular (2) uses the mean flux for a prescribed mean field as in [DHNP, (3)].

### 3.2 Lower bound and trace

Let $u_t$ be smooth on fixed compact regions of the closed half-space for all sufficiently advanced scales. Suppose the energies $\int\nabla u_t\cdot a_t\nabla u_t$ on them are uniformly bounded and the traces are bounded in local $L^1$. On any bounded cylinder reaching the interface the gradients are equiintegrable by
$$
 \int_B|\nabla u_t|\le
 \left(\int_B\|a_t^{-1}\|\right)^{1/2}
 \left(\int_B\nabla u_t\cdot a_t\nabla u_t\right)^{1/2}.
$$
Integration in depth bounds the functions in $L^1$. After extraction they converge strongly in $L^1$ and weakly in $W^{1,1}$ locally on these cylinders, by compactness and weak compactness of the gradients. Their traces converge weakly in $L^1$ there by the bounded trace map; the local limits are the traces of the limiting $u$.

On the open half-space, every local weak limit of the energy measures dominates
$$
 \nabla u\cdot A\nabla u\,dy .                                         \tag{12}
$$
For a proof let $T_M$ be a smooth clipping of the identity equal to it on $[-M,M]$, bounded with $|T_M'|\le1$. At large scale use $J=J_p(\tau_{ty}\omega)$; at small scale use the constant $J=Ap$. Pointwise,
$$
 \nabla u_t\cdot a_t\nabla u_t
 \ge 2J\cdot\nabla T_M(u_t)-J\cdot a_t^{-1}J.
$$
Multiply by an interior nonnegative test and integrate. For the middle term integrate by parts using zero divergence. The bounded $T_M(u_t)$ converges in measure, and $J$ is uniformly integrable and converges weakly in $L^1$ to $Ap$, so the product passes to the limit. The last term converges weakly to $p\cdot A p$ by (11) or differentiation. Now let $M\to\infty$ in the limiting inequality and take the supremum in the density bound over countably many rational $p$. This gives (12); in particular the limiting gradient is square integrable when the energies are globally bounded. The clipping avoids a higher-moment hypothesis in this argument.

### 3.3 Recovery and the interpretation of (2)

For a smooth compactly supported $u$ up to the plane choose bounded smooth stationary potentials $\phi_i$ with gradients approximating $v_{e_i}$ of the three coordinate vectors in the cell norm, using a sequence of such triples with bounded derivatives for each triple. For fixed triple at large $t$ take
$$
 u_t(y)=u(y)+t^{-1}\sum_i\partial_i u(y)\,\phi_i(\tau_{ty}\omega).       \tag{13}
$$
Its gradient is $(I+\nabla\phi)\nabla u+O(1/t)$ with the gradients of the potentials as columns. The energy converges by the ergodic theorem to the corresponding integrated expected energy, and as the triple improves this tends to $\int \nabla u\cdot A\nabla u$. The support stays in a fixed compact set. The trace error has $L^2$ norm $O(1/t)$ and $H^1$ norm $O(1)$, hence order $O(t^{-1/2})$ after applying $D_S^{1/2}$, uniformly on containing squares by spectral Cauchy–Schwarz. At small scale use $u_t=u$. These arguments also verify (2) by ordinary affine bulk Dirichlet tests: on a fixed cube use (12) and the fixed trace for the lower bound, minimizing the constant quadratic form by the affine function; for the upper bound multiply the oscillating correction to the affine function by a smooth cutoff interior to the cube, then shrink the omitted strip after taking $t\to\infty$. For each fixed triple its strip energy tends to zero with strip volume. The resulting minimum per volume is $p\cdot a^*p$ for affine slope $p$.

## 4. Strong convergence of normalized surface responses

We prove the boundary step needed when the two media scatter transverse frequencies into each other. Extend operators on varying squares by zero on the orthogonal complement of the boundary space in $L^2(\mathbb R^2)$; in the periodic case this includes projecting out the average. We say $S$ exhausts the plane if it eventually contains every fixed compact set, without requiring nesting or a central position for the origin.

### 4.1 Vacuum preliminaries

As squares exhaust the plane, for either regulator and fixed $\rho>0$,
$$
 P_\rho^S\to P_\rho,\quad
 P_\rho^S\delta_0\to P_\rho\delta_0,\quad
 D_S^{\pm1/2}\phi\to D^{\pm1/2}\phi\qquad(\phi\in C_c^\infty)          \tag{14}
$$
strongly (the second and third assertions are in $L^2$). Here $D,P$ without subscripts of domain are plane operators. For Dirichlet squares the heat kernels at interior points converge to the plane kernel by killed Brownian motion, squeezed between growing centered squares and the plane. For periodic squares use the periodized heat kernel minus the constant mode $|S|^{-1}$; as the side grows only the direct image contributes on fixed compact sets. In both cases the heat kernel after projection is bounded in absolute value by $C/s$ at heat time $s$ by the diagonal sum or Cauchy–Schwarz. Subordination,
$$
 P_\rho^S=\frac{\rho}{2\sqrt\pi}\int_0^\infty
      s^{-3/2}e^{-\rho^2/(4s)} e^{s\Delta_S}\,ds ,
$$
gives local pointwise kernel convergence and weak convergence by testing. Strong convergence follows by testing the squared norms using $P_{2\rho}^S$; this works also for the column at zero. For the inverse quarter power of $-\Delta_S$ integrate the heat semigroup with weight $s^{-3/4}/\Gamma(1/4)$ against $\phi$; at large $s$ the $L^2$ bound $C s^{-1/2}\|\phi\|_1$ suffices. For the positive quarter power use the difference from projected identity with weight proportional to $s^{-5/4}$; the difference is bounded by $s\|\Delta\phi\|_2$ near zero. The same proofs hold for nested Dirichlet squares exhausting a fixed open square, with the limiting operators on that square (killed Brownian paths surviving to a fixed time are compactly contained there almost surely).

Uniformly in the squares one has
$$
 \|w\|_4\le C\|D_S^{1/2} w\|_2                                      \tag{15}
$$
on the trace space. For Dirichlet sides, harmonic extension by zero outside the cylinder shows $\|D^{1/2}\widetilde w\|_2\le\|D_S^{1/2}w\|_2$ for zero extension $\widetilde w$, and use the homogeneous Sobolev inequality in dimension two. For periodic sides apply the fractional Sobolev inequality on the unit torus and scale, using the mean-zero convention. If $X_S=D_S^{1/2} w_S\rightharpoonup X$ after extension, (14) tested on $D_S^{-1/2}\phi$ identifies the distributional limit of $w_S$ as $D^{-1/2}X$ (with its $L^4$ representative); this holds also with the fixed-square target.

### 4.2 The two scale limits

For almost every realization, along either scale limit of §3, any exhausting squares and any $h\to\infty$ (infinite depths for periodic sides), we claim
$$
 R_{a_t,S,h}\longrightarrow R_{A,\mathbb R^2,\infty}
 \quad\text{strongly}.                                               \tag{16}
$$
One can equally take $S=\mathbb R^2$. For a fixed plane datum $F$ take smooth almost minimizers of (7), using $F$ restricted and projected, or equivalently keeping the squared norm of $X-F$ on the whole plane. The normalized traces $X_t$ are bounded. Pass to a weak limit $X$. By (15), §3.2 and (14), the limiting potential $u$ has trace $D^{-1/2}X$ and the lower bound is
$$
 \|X-F\|^2+\int_{\mathbb R^3_+}\nabla u\cdot A\nabla u .
$$
Indeed first take the lower bound on each compact interior region, then exhaust. This pair is admissible for the limiting completion. To see this, a function on the half-space with square-integrable gradient differs from an $L^6$ function by a constant, by even extension and the homogeneous Sobolev theorem. The $L^6$ representative can be approximated in gradient norm by smooth compactly supported functions up to the plane (cut off on doubling annuli using Hölder, then smooth). Its trace lies in $L^4$ by (15) and the harmonic extension bound. The given trace in $L^4$ forces the constant to be zero.

Conversely each smooth compact limiting test has a recovery family by §3.3 and (14). On a periodic square subtract its trace average by a constant-in-$x$ depth taper with arbitrarily small weighted energy for each finite square, as explained after (8). The same depth bound used there works simultaneously for all finite squares and all rescalings $t$ by enclosing the scaled square in a countable family of bounded boxes. This subtraction does not change the projected normalized trace. Taking the infimum over limiting tests proves convergence of the minima. Uniqueness in (7) identifies $X$, and the two separate lower bounds force convergence of $\|X_t-F\|$, hence strong convergence of $X_t$. The almost minimizers differ from actual projections by a vanishing norm by Pythagoras. This proves (16).

For a constant tensor $A$ the half-space normalized response is explicit. Taking a Fourier mode with frequency $\xi\ne0$, the decaying solution has depth factor
$$
 \exp\left[-z\left(i b\cdot\xi+\sqrt{\xi^\top(cB-bb^\top)\xi}\right)/c\right].
$$
The outward flux multiplier is $|\xi|\sigma_A(\xi/|\xi|)$; the imaginary part cancels. Equivalently complete the square in the one-dimensional energy for this mode. Dividing by the vacuum multiplier $\epsilon_0|\xi|$ and applying (7), the reflection is the Fourier multiplier $r_A$ of (3).

### 4.3 Fixed coefficients and exhaustion

At **fixed** coefficients and gap, for Dirichlet squares and depths exhausting a larger square and depth, including the plane and infinity, the reflections likewise converge strongly to those on the target. Here require the subdomains contained in the target and eventually containing each compact subset up to the interface. For bounded target squares use increasing inner square approximations. To prove it, extend smooth functions of the smaller boxes by zero, and measure the same trace with the target $D_{\rm tar}^{1/2}$. This can only decrease its norm by the zero-extension argument of (15). Its weak limit is the same as for the varying normalized trace: both are identified from the unnormalized traces by (14), testing with the respective inverse half powers. The weak limit of these target pairs belongs to the closed target space $\mathcal G$, giving the lower bound of (7). Compact test functions give the upper bound by (14). Conclude as before. This argument does not require smoothness of the coefficient or density of smooth functions in a larger energy realization.

## 5. From local convergence to thermodynamic traces

Fix $j\ge1$. Write $\theta_x$ for the common plane shift on samples, and $k_j(d,\omega)$ for (10) on the whole plane at zero with infinite depths. We include the realization in kernel arguments when needed. Expressions involving the densities at zero use the continuous vacuum columns, so there is no issue of selecting diagonal representatives of an arbitrary measurable kernel.

### 5.1 Fixed gap

For each fixed positive $d$ we have almost surely for Dirichlet squares
$$
 \lim_{L\to\infty}\frac{1}{L^2}{\rm Tr}(R_1P_dR_2P_d)^j
   =\mathbb E[k_j(d,\cdot)\mid\mathcal I].                             \tag{17}
$$
Indeed, by translation (10) at $x$ is (10) at zero on $Q_L-x$ with sample $\theta_x\omega$. Let $B_m(\omega)$ be the supremum of the absolute difference of the density at zero from the plane value over squares containing $[-m,m]^2$. It tends to zero by (14), §4.3 and multiplication of finitely many strongly convergent uniformly bounded operators. This supremum is measurable: one may take rational centers and side lengths by increasing inner approximation and those same results. Use open containment of the compact inner square. The supremum is bounded by $2C d^{-2}$. The discrepancy averaged over $Q_L$ is bounded by the average of $B_m(\theta_x\omega)$ plus $O(d^{-2}m/L)$ from the side strip. Apply the plane ergodic theorem first for each fixed $m$, then let $m\to\infty$ by conditional bounded convergence. Applying the same ergodic theorem to the plane value proves (17).

Thus (8) has the asserted thermodynamic limit, first for all positive rational $d$ simultaneously by (9). The bound (9) makes $f_L$ a locally bounded analytic family on $\operatorname{Re}d>0$. Every convergent subsequence in the compact-open topology has the same analytic limit by the identity theorem; normal-family compactness gives convergence with all derivatives. The same statements hold for each individual normalized trace. This proves the first assertion of Theorem 1. There is no assumption that (17) is deterministic.

### 5.2 Local large- and small-gap limits

Dilation by $t$ sends the coefficient to $a_t$ and $S$ to $S/t$, depth $h$ to $h/t$. In (7) the bulk potential changes by the factor for energy-preserving dilation in three dimensions, and $X$ transforms unitarily in surface $L^2$: explicitly $u(y)\mapsto t^{1/2}u(ty)$ and $X(x)\mapsto t X(tx)$. Consequently for fixed $\rho>0$,
$$
 t^2 k_{j,S,t\rho}(0;\omega)=k_{j,S/t,\rho}(0;a_{1,t},a_{2,t}),         \tag{18}
$$
with the understood depth change. As $t\to\infty$ or $t\downarrow0$, provided the rescaled squares and depths exhaust, the right side converges almost surely by (14), (16) to
$$
 k_j^*(\rho;A_1,A_2)=
 \int_{\mathbb R^2}\frac{d^2\xi}{(2\pi)^2}
 e^{-2j\rho|\xi|}\big[r_{A_1}(\widehat\xi)r_{A_2}(\widehat\xi)\big]^j
 =
 \frac{1}{8\pi j^2\rho^2}
 \int_{\mathbb S^1}(r_{A_1}r_{A_2})^j\,\frac{dn}{2\pi}.                \tag{19}
$$
Use $A_i=a_i^*$ for large gaps and $A_i=a_i(0)$ for small. In particular this holds on the plane itself with the bound $C\rho^{-2}$ from (10). The results apply at a common shifted point for almost every $x$ in a given sample by Fubini.

### 5.3 Joint limits: moving observation points

A pointwise blow-up result does not by itself permit scanning a growing random sample. We give the uniform averaging argument. Fix $\rho>0$ rational, and in the Dirichlet case define the badness $B_m^\rho(\omega)$ as the supremum of the absolute difference of (18) and (19) over
$$
 \begin{array}{l}
 t>m\ \text{for the large scale},\qquad 0<t<1/m\ \text{for the small scale},\\
 t[-m,m]^2\subset S,\qquad h_i/t>m .
 \end{array}                                                         \tag{20}
$$
Use distinct suprema for the two scales. They are bounded by $2C\rho^{-2}$ and tend to zero almost surely: otherwise a sequence from the indicated sets contradicts (14), (16). They are measurable. Indeed in the **unscaled** left side of (18), keeping $S,h_i$ fixed, the gap enters only through the continuous vacuum factors including $p_0$. Thus take rational $t$ first, preserving the strict constraints. Then use inner rational approximations of the squares and depths as in §4.3, including infinite depths if needed. The small-gap target is evaluated at the original sample point and is independent of the box.

In the periodic case work along the prescribed sequence $t=d,L,h_i=\infty$. In (20) take just the countably many prescribed pairs $t,L$ and arbitrary positions of the square of side $L$ satisfying the containment. These suprema may be taken universally measurably on the canonical sample space. Here is a precise version of that point. Use the law of the two fields on the separable space of locally integrable matrix entries with local $L^1$ topology, restricting to the Borel full-measure subset with positive matrices almost everywhere and locally integrable inverses. Point values in the target can be taken by Lebesgue differentiation, using a default on failure. At fixed side the density (10) at zero is jointly Borel in the sample and the center when zero is interior: pull back to a fixed square and use integrals against translated smooth test functions for the finite-dimensional projections in (7), and then take limits, using the continuous periodic kernel columns. The projection of a Borel set in the product with the space of centers is analytic and hence universally measurable. Apply this to strict superlevels of the difference to get the assertion. Equivalently take measurable majorants equal almost surely, valid for all centers outside one null set of samples; this suffices under plane averaging by Fubini. The almost sure convergence to zero of these bounds uses (16), not any regularity in the coefficient under a moving periodization. If working with extra randomness beyond the fields, the same upper bounds can be pulled back; the targets in (19) are deterministic or field measurable.

On the complement of a side strip of width $mt$, the error between (18) translated to $x$ and the local target in (19) is bounded by $B_m^\rho(\theta_x\omega)$. For the average over $Q_L$ the strip costs $O(\rho^{-2}mt/L)$. Take the joint limit for fixed $m$; the limsup of the absolute discrepancy is bounded by the conditional expectation of $B_m^\rho$ given $\mathcal I$. Let $m\to\infty$. The plane ergodic theorem also averages (19), so the result for the rescaled trace per area is (19) at the deterministic bulk matrices, or the conditional expectation of (19) at the local matrices. No rate in a spatial ergodic theorem has been used.

Sum using (9). The resulting limit of $t^2 f_L(t\rho)$ is
$$
 -\frac{k_BT}{16\pi\rho^2}\,\mathcal H_\infty
 \quad\text{or}\quad -\frac{k_BT}{16\pi\rho^2}\,\mathcal H_0,            \tag{21}
$$
respectively. The almost-sure sets for the countably many positive rational $\rho$ and $j$ suffice. For complex $\rho$ in the right half-plane, (9) gives locally uniform bounds independent of $t,L,h_i$. Normal families as in §5.1 give all the joint derivative conclusions by evaluating at $\rho=1$. The ordered thermodynamic-then-gap limits follow also by a pathwise diagonal argument: for any sequence of gaps choose the Dirichlet sides sufficiently large at each gap to approximate the thermodynamic quantity and its given derivative to $o(t^{-2-j})$, with $L/t\to\infty$. The Dirichlet joint conclusion holds off one common null set. Alternatively use conditional bounded convergence in (17) with (18). Finally (9) and Cauchy's inequalities give deterministic bounds for all the rescaled derivatives, proving the moment assertions.

### 5.4 Beyond bulk ergodicity

If the marginals are merely stationary, the same statements hold with each bulk tensor computed in the corresponding full-translation ergodic component. The coefficient in (4) can then be random. Indeed work with canonical field laws as above and apply the ergodic decomposition theorem to each marginal separately. The bulk tensor is measurable, for example by the limiting affine energies of §3.3 on integer cubes with countable smooth tests, and invariant under the plane shifts almost surely since it is measurable with respect to the full invariant sigma-field. Apply the marginal conclusions of §§3–4 in almost every component, hence on a set of full marginal probability. The two such sets suffice for the joint trace argument; dependence of the components across slabs causes no problem. Conditional averaging of the large-scale target now returns that same invariant random coefficient. In particular, universal deterministic self-averaging would be false without a hypothesis: one can take an entire slab at a randomly chosen constant permittivity and the other at a fixed value different from the gap medium.

### 5.5 Layer check

For scalar layers the gradient of any test potential along tangential translations on the canonical layer process vanishes. The tangential energy is therefore the arithmetic mean times the squared tangential field. For the normal direction the harmonic bound in (2) is attained in the closure: the orthogonal complement in $L^2(\epsilon)$ of the vertical derivatives consists of fields $w$ with $\epsilon w$ translation invariant, by the same distributional test as in (11). Ergodicity makes these products constant, so the derivatives span the entire mean-zero subspace after closure. The minimizing total unit normal field is proportional to $\epsilon^{-1}$. If the realization has extra randomness, conditional averaging onto the layer field preserves the stationary gradient test class and cannot increase (2), so this computation is unchanged.

## 6. Contrasts invisible to the dielectric histogram

### 6.1 Identical fractions, isotropic bulk, opposite limits

Take phases $1,M$ with $M>1$, each at fraction $1/2$, and let $\epsilon_0=\sqrt M$. The layered rule (32) of [DHNP] applied blindly to these marginals gives exactly $\sqrt M$, hence a zero reflection. Nevertheless (6) is sharp with these fractions as $M\to\infty$. Indeed $\operatorname{Li}_3$ is increasing on $[-1,1]$ (use the derivative series or its integral) and has endpoint values $-3\zeta(3)/4,\zeta(3)$, proving (6).

Tile space by unit cubic cells. In each cell put an inner cube of side $s=2^{-1/3}$, with center independently displaced from the cell center by a vector uniform in $[-\delta,\delta]^3$, $0<\delta<(1-s)/4$. Use a common uniform random shift of the cell lattice. This is stationary and ergodic under all translations: integer shifts are ergodic on the independent marks, and arbitrary translations act transitively on the phase torus. It is invariant in law under the cubic symmetries, so the effective tensor in (2) is a scalar times identity (coordinate reflections eliminate off-diagonal entries and permutations equalize the diagonal entries). Make two materials:

1. In $U$ the high phase is the inner cubes.
2. In $V$ the high phase is the connected exterior.

Their scalar bulk coefficients satisfy
$$
 1\le A_U\le C,\qquad c_1 M\le A_V\le M                                 \tag{22}
$$
with $c_1>0$ independent of $M$. For $U$ take a smooth cutoff in each cell, equal to 1 on the possible inner-cube locations and vanishing in a neighborhood of its cell boundary. Add to the affine potential of slope $p$ the periodic correction $-p\cdot(y-y_{\rm cell})$ times that cutoff, where $y_{\rm cell}$ is the cell center. This bounded stationary correction, with bounded derivatives, is admissible by convolution; the total gradient vanishes in all high cubes and is bounded by $C|p|$ elsewhere. For $V$ choose a strip of phases in coordinate two close enough to cell boundaries that it misses every possible inner cube. Its indicator $J$ has positive mean $c_1$ and is independent of the first spatial coordinate. Thus $\mathbb E J v_1=0$ for every cell-gradient test and by closure every $v\in\mathcal V$, using stationarity under shifts in direction one. Consequently $\mathbb E a |e_1+v|^2\ge M\mathbb E J(1+v_1)^2\ge Mc_1$. These proofs apply on the underlying marked spaces; conditioning the tests onto the coefficient field would give the same infimum. Uniform rescaling or rotation of the cells does not change these scalar coefficients, directly by (2) or the bulk tests of §3.

Thus $U,U$ or $V,V$ gives $\mathcal H_\infty\to\zeta(3)$, while $U,V$ gives $\mathcal H_\infty\to-3\zeta(3)/4$. Here the large-gap limit is taken at each fixed contrast; no uniform error estimate in $M$ is used. The interaction is not determined by the constituents and fractions. The two opposite geometries are different **materials** in the sense of their spatial laws.

We can in addition arrange independent $U,V$ and plane ergodicity of the pair. Rotate the two cell lattices generically so that no nonzero pair of reciprocal lattice vectors (allowing either one zero) has sum with zero projection onto the interface. Such choices exist by excluding countably many null sets of rotations. Plane translations are then ergodic on the joint phase torus, by Fourier series. Functions with zero conditional mean given the phases have correlations tending to zero under large plane shifts: approximate by functions depending only on the phases and finitely many marks, subtracting their conditional means. For these functions the mark sets at widely separated shifts are disjoint uniformly in the phases, so the claim follows by conditional independence and then $L^2$ approximation. The phase subspace is invariant, hence the full plane action is ergodic.

Now let $r=(\sqrt M-1)/(\sqrt M+1)$. The two pointwise reflection signs are independent and equiprobable with magnitude $r$. Therefore
$$
 \mathcal H_0=\tfrac12({\rm Li}_3(r^2)+{\rm Li}_3(-r^2))
             =\tfrac18{\rm Li}_3(r^4)>0 .
$$
At every sufficiently large but finite $M$, the pressure in this same system is consequently attractive for all sufficiently small gaps and repulsive for all sufficiently large gaps almost surely. There is a sign change by analyticity on $(0,\infty)$. This claim is about the electrostatic model; the small-gap law is not a claim that a static approximation suffices for all physical frequencies.

### 6.2 Anisotropy and the orientation order

For completeness, at the level of (3) there is a strict angular order with no small-anisotropy assumption. If both Schur matrices $cB-bb^\top$ have distinct eigenvalues, $\mathcal H$ is strictly decreasing in the angle $\alpha$ between their major axes, $0<\alpha<\pi/2$. If either is scalar it is constant. Indeed write the integrand as $F(f(\theta),g(\theta-\alpha))$ where $f,g$ are the respective reflections measured from their major axes. They are even and $\pi$-periodic, strictly decreasing on $(0,\pi/2)$ in the nonscalar case, with dependence strictly increasing in $\cos(2\theta)$. For $F(u,v)={\rm Li}_3(uv)$,
$$
 F_{uv}=\sum_{j\ge1}(uv)^{j-1}/j>0 \quad (|u|,|v|<1).
$$
Differentiate the angular integral in $\alpha$ and pair $\theta-\alpha=x$ with $\theta-\alpha=-x$ for $0<x<\pi/2$. Up to a positive factor the result integrates
$$
 -g'(x)\big[F_v(f(x+\alpha),g(x))-F_v(f(x-\alpha),g(x))\big]<0 .
$$
This is an order of the **limiting coefficients**, not interchange of an angle derivative with the random-medium limit.

As an illustration even identical scalar constituent processes up to rotation can exhibit a long-distance sign switch with orientation. Start with equal-width layers of $1\pm\eta$, $0<\eta\ll1$, normal along the first tangential axis. The bulk tensor is $\operatorname{diag}(1-\eta^2,1,1)$, so for $\epsilon_0=1-\eta^2/4$ the reflection is $-\eta^2\cos(2\theta)/8+O(\eta^4)$ uniformly, measuring now from the layering normal. The aligned and orthogonal integrals have opposite signs by the leading squared term. For true three-direction variability one may multiply each laminate by $1+\delta b(y)$ where $b$ is a bounded smooth periodic function with $|b|\le1$ varying in all coordinates and of the same lattice periodicity, and shift the entire periodic sample uniformly. By (2) the new tensor is between $(1-\delta)$ and $(1+\delta)$ times the old in quadratic-form order, so both strict signs persist for suitably small $\delta>0$ at fixed $\eta$. Use independent copies at the desired orientations. The geometric possibility of orientation-dependent repulsion for homogeneous birefringent materials is prior [SM]; this realization uses scalar microstructure and the proved limiting tensor law.

## 7. Two qualifications: finite-gap energy bounds and lack of rates

### 7.1 Energy range at every gap

The same range (6) actually bounds $-16\pi d^2 f(d)/(k_BT)$ at every gap in the thermodynamic limit. We do **not** infer a two-sided sharp finite-gap pressure bound by differentiating inequalities. Here is the determinant argument. On a finite square put $W=R_1 P_d R_2 P_d$. Then
$$
 \det(I-P_d^2)\le\det(I-W)\le\det(I+P_d^2).
$$
The lower bound follows from (9) term by term for the real log, using the actual trace of the gap propagator. For the upper, take finite mode cutoffs. One has $|\det(I-W)|\le\prod_i(1+s_i(W))$ by expanding the determinant as traces of exterior powers and bounding each trace by its trace norm. For decreasing singular values, exterior-power **operator** norms give $\prod_{i\le l}s_i(W)\le\prod_{i\le l}s_i(P_d)^2$ for each $l$. This log-majorization implies $\sum\log(1+s_i(W))\le\sum\log(1+s_i(P_d)^2)$: for the decreasing logs $x_i$ of the singular values compare $\sum_i(x_i-u)_+$ by taking the maximum of partial sums minus $lu$, then integrate against the second derivative of $\log(1+e^u)$. Zeros contribute nothing. Pass to trace-norm limits. The two ideal determinants give the endpoints by the square mode sums per area as $L\to\infty$ and (9). Sharpness at fixed $d$ follows also from §6.1 by taking ever finer samples $a(ty)$ at fixed contrast first: their thermodynamic energy is $t^2 f(td)$ by dilation. All permittivities, including the gap, can be scaled by a common constant without changing any reflection, so one may fix the gap permittivity to one.

### 7.2 No prescribed convergence rate

Even for bounded scalar dielectrics there is no arbitrary-data rate in mean absolute error. Given any positive $\rho(d)\to0$, one can choose a single law for which neither $d^2 f(d)$ nor $d^3 f'(d)$ approaches its large-gap limit with $L^1$ error $O(\rho(d))$. This is possible with three-direction variability and bounded contrast. We specify the construction because using a fixed correlation length in a general effective-medium argument could mask this limitation.

Use gap 1, second slab 4, and first slab
$$
 a(x,z)=b(z)\,[1+\delta c(x+\Phi)]
$$
where $c$ is smooth periodic of period one varying in both coordinates with $0\le c\le1$, and $\Phi$ uniform on the two-torus independent of the stationary layers $b\in\{1,4\}$ with equal probabilities. The layers will be ergodic, so the product action is ergodic in three dimensions. By (2), $a^*$ dominates the layered tensor with tangential entry $5/2$ and normal entry $8/5$. Hence $\sigma_{a^*}\ge2$: for any $A$, $\sigma_A(n)^2=c_A\min_s(n,s)^\top A(n,s)$ with $c_A=A_{33}$, so this quantity is monotone in the tensor order. The large-gap coefficient is at least $\operatorname{Li}_3(1/5)>0$.

On the event $b=1$ throughout $0<z<H$, bound the first reflection on any lateral Dirichlet square by
$$
 0\le R_1\le R^+=
 \frac{(1+\delta)\coth(H H_S)-1}{(1+\delta)\coth(H H_S)+1}.
$$
Indeed one compares (7) first with the unit medium and then with tests zero beyond depth $H$ in the medium $1+\delta$. More explicitly the infimum of (7) is $\|F\|^2-\langle F,CF\rangle$; increasing the energy or restricting tests increases $R$. The upper comparison is the elementary finite-depth flux with remote Dirichlet boundary. The second reflection is $3I/5$, so the determinant now uses $W=(3/5)P_d R_1 P_d$ by cyclicity. Both $-\log\det(I-W)$ and
$$
 \partial_d\log\det(I-W)=2\,{\rm Tr}\,H_S W(I-W)^{-1}
$$
are monotone in the positive reflection. The latter uses the order of $(I-W)^{-1}$ and positivity of $H_S$, testing first on finitely many modes; differentiation uses $W'=-H_S W-W H_S$ and trace-class propagation. Hold $H$ fixed in taking the derivative.

Take $H=K d$ at evaluation and pass to area limits. The resulting upper bounds on $-d^2 f(d),d^3 f'(d)$ can both be made arbitrarily small by choosing a fixed small $\delta>0$ and fixed large $K$. Indeed the mode integrals rescaled by $x=d|\xi|$ use $w=(3/5)e^{-2x}((1+\delta)\coth(Kx)-1)/((1+\delta)\coth(Kx)+1)$ with integrands proportional to $-x\log(1-w)$ and $x^2 w/(1-w)$, dominated and tending to zero. Thus both errors on this event exceed a fixed positive constant, by (4).

Finally take increasing $d_j\to\infty$ with $\rho(d_j)\le 4^{-j}$ and $l_j=2K d_j>1$. Use independent renewal lengths having probabilities $2^{-j-1}/l_j$ at $l_j$ for $j\ge1$ and residual mass at 1, with independent fair marks 1 and 4. Use the stationary two-sided version: choose the interval at zero by length bias and a uniform position within it, and the other marked intervals independently from the original law. This is the suspension of the independent marked shift under the length function of finite mean $\bar l$, with normalized product of base measure and length measure. It is stationary and ergodic: a translation-invariant event is constant along the length coordinate almost everywhere and induces a shift-invariant event. The probability the current interval has length $l_j$, mark 1 and remaining length at least $K d_j$ is $2^{-j-1}/(4\bar l)$. The claimed failure of the rates follows.

## References

* [DHNP] D. S. Dean, R. R. Horgan, A. Naji, R. Podgornik, [The effects of dielectric disorder on van der Waals interactions in slab geometries](https://arxiv.org/pdf/0907.3113v1#page=13), Phys. Rev. E **81**, 051117 (2010), [DOI](https://doi.org/10.1103/PhysRevE.81.051117). Numbering and question location here use the linked preprint; see especially (2)–(4), (11), (24), (29)–(39), (53), discussion.
* [LMR] A. Lambrecht, P. A. Maia Neto, S. Reynaud, [The Casimir effect within scattering theory](https://arxiv.org/pdf/quant-ph/0611103v1#page=8), formula (28).
* [REGJK] S. J. Rahi, T. Emig, N. Graham, R. L. Jaffe, M. Kardar, [Scattering Theory Approach to Electrodynamic Casimir Forces](https://arxiv.org/pdf/0908.2649v1#page=20), (V.13)–(V.16) and finite-temperature prescription.
* [ES] R. Esquivel-Sirvent, G. C. Schatz, [Mixing rules and the Casimir force between composite systems](https://arxiv.org/pdf/1103.6267v1), Phys. Rev. A **83**, 042512 (2011).
* [SM] D. A. T. Somers, J. N. Munday, [Conditions for repulsive Casimir forces between identical birefringent materials](https://doi.org/10.1103/PhysRevA.95.022509), Phys. Rev. A **95**, 022509 (2017).
* [RR] M. Ruf, T. Ruf, [Stochastic homogenization of degenerate integral functionals and their Euler-Lagrange equations](https://www.numdam.org/item/10.5802/jep.218.pdf), J. Éc. polytech. Math. **10** (2023), 253–303, Assumption 1, Theorems 2.2, 3.1, 3.3.
* [RZ] D. Reggiani, C. I. Zeppieri, [Stochastic homogenisation of strongly anisotropic degenerate integral functionals](https://cvgmt.sns.it/media/doc/paper/7276/RegZep26.pdf#page=7), §3.
