# The equilibrium relaxation threshold in the Hairer–Mattingly heat chain

**Felix Dongting Fei**  
December 17, 2026

**Abstract.** For the finite Hairer--Mattingly chain with quadratic nearest-neighbour coupling, homogeneous pinning \(V(q)=|q|^{2k}/(2k)\), \(k>1\), and two Langevin end baths at a common temperature, the true Gibbs semigroup relaxes exponentially in mean-zero \(L^2\) exactly for \(\Gamma=1-2n(1-1/k)\ge0\), where \(n\) is the greatest distance to the nearer bath. Both frictions may be arbitrary positive constants. For \(\Gamma>0\) the semigroup is compact at positive times; at \(\Gamma=0\) the resolvent is noncompact despite the gap. For \(\Gamma<0\), zero is in the semi-Fredholm essential spectrum. We also give a critical essential-spectrum inclusion and separate results for exponential reference weights at unequal temperatures, without identifying those weights with the nonequilibrium invariant measure.

Part I treats positive \(\Gamma\), Part II the critical true Gibbs operator-norm bound, Part III the zero essential-spectrum inclusion at negative \(\Gamma\), and Part IV the nonzero critical essential-spectrum curve. Equation and section numbers are local to each part. Reference-weight results outside equilibrium are labeled separately from assertions in the true invariant Gibbs space.

## Part I: Compact resolvent in the positive-exponent branch of the Hairer–Mattingly oscillator-chain conjecture

### 1. Exact model and results

For \(N\ge2\) put \(B=\{0,N\}\), \(n=\lfloor N/2\rfloor\) and
$$
H(q,p)=\sum_{i=0}^N\big(\tfrac12p_i^2+\tfrac1{2k}|q_i|^{2k}\big)
       +\tfrac12\sum_{i=0}^{N-1}(q_{i+1}-q_i)^2,\qquad
\Gamma=1-2n(1-1/k).
\tag{1}
$$
We take the actual homogeneous pinning, \(k>1\), harmonic nearest-neighbor springs, and positive finite parameters \(\gamma_b,T_b\) at the two ends. The Markov generator is
$$ L=X_H+\sum_{b\in B}\gamma_b(T_b\partial_{p_b}^2-p_b\partial_{p_b}). \tag{2} $$
All interior coordinates have only Hamiltonian dynamics. In (1), n is the largest distance of any site to its nearer bath. For an odd number 2n+1 of sites this is exactly the n of Hairer–Mattingly (2.9), (2.13); the same nearest-bath convention is used for even lengths.

**Theorem A.** If \(\Gamma>0\), i.e. \(1<k<2n/(2n-1)\), the actual semigroup of (2) is compact for every \(t>0\) on every exponentially weighted reference space
$$
\mathcal H_\beta=L^2(e^{-\beta H}\,dq\,dp),\qquad
0<\beta<2\min_{b\in B}T_b^{-1}.
\tag{3}
$$
In particular its generator has compact resolvent there. At equal temperatures T the choice \(\beta=1/T\) is exactly the invariant-measure Hilbert space. This gives the positive-exponent compactness branch of [Hairer–Mattingly, CPAM 62 (2009), §2.2, (2.13), pp. 1005–1007](https://www.hairer.org/papers/Anharmonic.pdf#page=7) for the true equilibrium \(L^2\), and also establishes compactness at unequal temperatures in the specific spaces (3).

**Theorem B.** In the same \(\Gamma>0\) range, at any temperatures there is a unique invariant probability \(\mu\). For each \(\theta\in(0,\min_b T_b^{-1})\) the Markov laws converge to \(\mu\) exponentially in total variation with weight \(1+\exp(\theta H)\), with finite \(\mu\)-moment of \(\exp(\theta H)\). At equilibrium the semigroup has an exponential operator-norm gap on the mean-zero subspace in \(L^2(\mu)\). Part I does not address \(\Gamma\leq 0\). None of the reference-weight results establishes compactness or an \(L^2\) gap for the true nonequilibrium invariant measure.

The key point behind the positive result is a uniform lower bound on dissipation from **every** sufficiently high-energy initial state, including states with multiple hot sites. It uses the differentiated velocity equations once, not a breather approximation, single-site reduction or differentiation of the potential to arbitrarily high order.

### 2. Uniform deterministic dissipation through both ends

For use with probability tilts and the adjoint, allow real friction coefficients \(\vartheta_b\) of any sign and fixed positive \(\sigma_b\), writing the stochastic equations as
$$
dq_i=p_i\,dt,\qquad
dp_i=-\partial_{q_i}H\,dt-\mathbf1_{i\in B}\vartheta_i p_i\,dt
       +\mathbf1_{i\in B}\sigma_i\,dW_i.
\tag{4}
$$
Here (2) has \(\vartheta_b=\gamma_b\) and \(\sigma_b^2=2\gamma_bT_b\). Temporarily suppress the noise. For a reference \(E\to\infty\) let
$$
A=E^{1/(2k)},\quad \tau=A^{1-k},\quad \varepsilon=A^{-2(k-1)},\qquad
x_i(s)=A^{-1}q_i(\tau s),\quad y_i(s)=A^{-k}p_i(\tau s).
$$
Writing \(F(x)=|x|^{2k-2}x\) and \(d_i^{\mathrm{deg}}\) for the degree of site i in the path, the fast equations are
$$
x_i'=y_i,\qquad
y_i'=-F(x_i)+\varepsilon\sum_{j\sim i}(x_j-x_i)
       -\mathbf1_{i\in B}\tau\vartheta_i y_i .
\tag{5}
$$
Use all starting states whose scaled energy \(H_A=H/E\) belongs to [1/2,2]. Along (5), \(H_A\) is at most \(2e^{2\tau\max|\vartheta_b|}\) for \(0\le s\le1\) by the exact energy identity; in particular all scaled coordinates and \(F'(x_i)\) stay uniformly bounded. There is also a uniform positive lower bound on \(\sum_i(|y_i(0)|^2+|y_i'(0)|^2)\) for all large E. Otherwise compactness of the possible initial x and y, (5), and \(\tau,\varepsilon\to0\) would give \(y_i(0)\to 0\) and \(F(x_i(0))\to 0\) at every site; thus the normalized initial energy would tend to zero.

Let \(d_i=\min(i,N-i)\), and define \(z_i=\varepsilon^{d_i}y_i\). Since F is \(C^1\) for \(k>1\), differentiating (5) is legitimate even for the noninteger powers. It gives
$$
z_i''=-(F'(x_i)+\varepsilon d_i^{\rm deg})z_i
      +\sum_{j\sim i}\varepsilon^{\,1+d_i-d_j} z_j
      -\mathbf1_{i\in B}\tau\vartheta_i z_i'.
\tag{6}
$$
Every off-diagonal coefficient is \(1,\ \varepsilon,\ \text{or }\varepsilon^2\). We claim uniformly on the stated initial shell, for all large E,
$$
\int_0^1 (|z_0(s)|^2+|z_N(s)|^2)\,ds
 \ge c\sum_i(|z_i(0)|^2+|z_i'(0)|^2).
\tag{7}
$$
If not, send \(E\to\infty\) along a sequence violating any positive uniform c and divide each solution of (6) by the Euclidean norm of its initial vector (z(0),z'(0)). This norm is nonzero by the preceding lower bound. Bounded coefficients give uniform bounds and equicontinuity of the normalized z and z', by the first-order system and Gronwall. Pass to uniform limits of both and weak-* limits of the diagonal coefficients in \(L^\infty(0,1)\). The limits solve (6) in the distribution sense with only couplings from deeper sites to shallower sites retained. The two boundary functions are identically zero by the vanishing left side of (7). In their equations the single deeper neighbor has coefficient exactly one, so the next sites on both sides are identically zero. Induction forces all sites to vanish: for 2m+1 sites one reaches the same middle site from the two ends, and for 2m sites each middle site is reached from its nearer end (their same-depth coupling disappears). Thus the limiting initial norm would be zero, contrary to one. This proves (7). No sign or smoothness in time of a limiting diagonal coefficient was needed.

Since \(d_0=d_N=0\), \(d_i\le n\) and \(\varepsilon \le 1\), the initial lower bound and (7) give
$$
\int_0^1 (|y_0|^2+|y_N|^2)\,ds\ge c\varepsilon^{2n}.
\tag{8}
$$
In physical time this is a lower bound \(c\tau E^\Gamma\) in every deterministic window of length \(\tau\) begun on the stated shell. Indeed, \(A^{2k}\varepsilon^{2n}=E^\Gamma\). Both ends matter for the index n.

### 3. Stochastic windows and uniform killing of energetic initial states

Now restore the noises in (4), and keep the reference scaling based on \(E=H(q(0),p(0))\). For a fixed physical \(t>0\), divide [0,t] into complete windows of length \(\tau\) and a remainder. In each complete window the scaled additive Brownian perturbation of the y-equations has sup norm bounded by
$$ C A^{-k}\tau^{1/2}\sup_{0\le s\le1}|\widehat W(s)| $$
where \(\widehat W\) is a standard two-component Brownian increment in scaled time. A window whose starting point satisfies \(H/E\in[1/2,2]\) inherits (8), with a smaller constant, whenever this quantity is at most a fixed small multiple of \(\varepsilon ^n\). In detail, compare on a fixed enlarged scaled compact set with the deterministic path from the same initial state. The drift in (5) has Lipschitz constant bounded independently of E there. Its integral equation gives a sup path difference at most a fixed constant times the scaled noise sup by Gronwall, first up to exit from the enlarged set. On the stated noise event this estimate prevents exit; reducing the noise multiple makes the boundary-velocity \(L^2\) difference less than half the deterministic lower bound for its norm. Thus the stochastic integral over the window is at least \(c_0\tau E^\Gamma\).

A Brownian sup bound and a union bound show that the event of excessive noise in at least one of the complete windows has probability at most
$$
C_t(1+A^{k-1})\exp\{-c A^{\,3k-1-4n(k-1)}\}
=C_t(1+A^{k-1})\exp\{-c A^{\,k-1+2k\Gamma}\}.
\tag{9}
$$
The bound applies to the raw Brownian sup events, so the start points need not be independent. In the range here the final power is positive. If the path stays on the energy shell throughout, the number of complete windows gives \(I_t\ge(c_0t/2)E^\Gamma\) for large E, where
$$ I_t=\sum_{b\in B}\int_0^t p_b(s)^2\,ds. $$

An excursion out of the shell cannot make \(I_t\) small except with vanishing probability. Itô's formula gives
$$
H_t-H_0=\frac12\sum_b\sigma_b^2 t-\sum_b\vartheta_b\int_0^t p_b^2\,ds+M_t,
\quad [M]_t=\sum_b\sigma_b^2\int_0^t p_b^2\,ds .
\tag{10}
$$
Fix \(a_t=c_0t/4\). We have \(0<\Gamma<1\). On \(\{I_t\le a_tE^\Gamma\}\), a prior exit from [E/2,2E] requires a martingale excursion of size \(\ge E/4\) while its quadratic variation is at most \(C_tE^\Gamma\), for large E. Stop at the exit, at time t, or when the quadratic variation reaches that bound; the elementary exponential martingale inequality gives probability \(\le 2e^{-c_tE^{2-\Gamma}}\). Using (9) for paths that do not exit establishes
$$
\sup_{H(x)=E}\mathbb P_x\{I_t\le a_t E^\Gamma\}\longrightarrow0,
\qquad
\lim_{R\to\infty}\sup_{H(x)\ge R}\mathbb E_x e^{-c I_t}=0\quad(c>0).
\tag{11}
$$
All constants may depend on t and the fixed finite model parameters including the \(\vartheta_b\); no positive-friction inequality was used. This permits precisely the two damping signs needed next.

### 4. Compactness on the exact Hilbert spaces

For clarity, use the true positive semigroup and its conjugate rather than inferring the domain from a formal differential expression. Let \(P_t\) be the Markov semigroup of (2). The processes in (4) are nonexplosive for any fixed real friction; this follows by localization of (10), whose drift is bounded by \(C(1+H)\), and Gronwall. Their pathwise additive-noise solution maps are also global \(C^1\) diffeomorphisms for every continuous noise path. To see the stronger pathwise assertion, subtract the additive noise from p, obtaining the ordinary nonautonomous variables \((q,\bar p)\). The derivative of \(H(q,\bar p)\) consists of the friction term and the extra term \(\nabla_qH\cdot(\sigma W)\), hence has absolute value bounded by \(C_{W,t}(1+H(q,\bar p))\) on each finite interval. The same estimate holds with reversed drift and reversed noise path. Local \(C^1\) dependence and the standard Jacobian ODE then apply in both time directions.

Multiplication by \(\exp(-\beta H/2)\) is the unitary map from (3) to flat \(L^2\). Itô and Girsanov give its exact conjugated semigroup on initially compactly supported bounded test functions:
$$
\widetilde P_t g(x)=e^{C_\beta t}
  \mathbb E_x^{\vartheta}\!\left[e^{-\int_0^t V_\beta(p(s))\,ds}\,g(X_t)\right],
\quad
C_\beta=\frac{\beta}{2}\sum_b\gamma_bT_b,\quad
V_\beta(p)=\frac{\beta}{2}\sum_b\gamma_b(1-\beta T_b/2)p_b^2,
\quad
\vartheta_b=\gamma_b(1-\beta T_b).
\tag{12}
$$
In fact after factoring \(\exp(\beta(H_t-H_0)/2)\), the change of measure has martingale coefficient \((\beta/2)\sigma_bp_b\). Its stopped exponential is a true martingale under an energy cutoff. On the event of survival up to t that change of measure agrees with (4) with the displayed \(\vartheta\). Since the latter process is nonexplosive, letting the cutoffs tend to infinity gives expectation one of the unrestricted exponential by monotone convergence on the survival events. This justifies (12) for the exact semigroup. For (3), \(V_\beta\ge c_\beta\sum_b p_b^2\) with \(c_\beta >0\).

Here it is important to bound both rows and columns. Denote the expectation operator in (12), without \(e^{C_\beta t}\), by \(K_t\). For a fixed noise path the stochastic flow has Jacobian determinant \(\exp(-t\sum_b\vartheta_b)\), since the drift divergence is the constant \(-\sum_b\vartheta_b\). Change variables by this flow for nonnegative tests, and reverse the noise increments. The reversed path \(W(t-s)-W(t)\) has the Brownian law. The reversed drift is \(-X_H+\sum_b\vartheta_b p_b\partial_{p_b}\), and the killing integral is unchanged under time reversal. Consequently the Lebesgue adjoint of \(K_t\) is \(e^{t\sum_b\vartheta_b}\) times this reversed killed semigroup. Momentum reflection \(p\mapsto-p\) changes \(-X_H\) back into \(X_H\), leaves \(V_\beta \) fixed and turns the reversed system into (4) with friction coefficients \(-\vartheta_b\). Thus (11) applies to both row functions:
$$
\|K_t1\|_\infty+\|K_t^\ast1\|_\infty<\infty,\qquad
\|{\bf1}_{\{H>R\}}K_t1\|_\infty+\|{\bf1}_{\{H>R\}}K_t^\ast1\|_\infty\to0 .
\tag{13}
$$
The change of variables also proves the column assertion for kernels before appealing to a transition density.

By the Schur bound for positive kernels, (13) gives bounded operators on \(L^2\) and shows that \(K_t\) is the norm limit as \(R\to \infty \) of \(\chi_RK_t\chi_R\), with \(\chi_R=\mathbf1_{\{H\le R\}}\). The conjugated Markov extension is strongly continuous: on compactly supported continuous test functions the stochastic representation gives convergence of the inner product with the initial test, and the Schur bound is \(\le \exp(ct)\), tending to one as \(t\downarrow0\). The resulting norm convergence on these tests extends by density. This identifies the generator as the closed Markov semigroup generator on the given weight.

Here is a separate local compactness argument covering the genuine noninteger potential without \(C^\infty\) Hörmander assumptions. Fix R. For an outer cutoff S truncate only the scalar on-site force \(F(q)\) outside a large bounded interval containing the q-coordinates in \(\{H\le S\}\), using a globally Lipschitz \(C^1\) extension; do not change the nearest-neighbor linear couplings. Run this process with the same two Brownian paths. Up to the exit of the original path from \(\{H\le S\}\), the original and truncated trajectories agree. In defining \(\chi_RK_t\chi_R\) also restrict to paths with no such exit and right Brownian sup at most M. The discarded positive subkernel has row bound tending uniformly to zero on the starting compact as \(S,M\to\infty\), and is dominated in columns by \(K_t\). For the exit bound one can use the pathwise energy/Gronwall estimate above, uniformly for compact starts and bounded noise sup; the Brownian sup tail is uniform. Its Schur norm therefore tends to zero.

The retained subkernel is pointwise dominated as a measure by the truncated transition kernel restricted to right paths of \(\sup\le M\) (the killing factor is \(\le 1\)). Condition on the entire right Brownian path and subtract its additive displacement from \(p_N\). The left noise stays Brownian. In the order \((p_0,q_0,p_1,q_1,\ldots,p_N,q_N)\) the remaining drift has exactly the chain structure of [Delarue–Menozzi, JFA 259 (2010), Assumption (A), Eq. (1.1), Theorem 1.1](https://doi.org/10.1016/j.jfa.2010.05.002): row i depends on the preceding coordinate and later coordinates only, and its derivative with respect to the preceding coordinate is the constant 1 for every successive row. The additive left diffusion is nondegenerate in its first coordinate, the drift is globally Lipschitz in space, and the conditional time-dependent offsets are bounded on the right-path event. Weak uniqueness follows from the Lipschitz drift. Their upper bound gives a bounded density at the fixed t, uniformly over these right paths; adding back the terminal right displacement is a coordinate translation. Hence the retained kernel is bounded and supported in a product of compact sets and is Hilbert–Schmidt. The local norm approximation now proves that \(K_t\) and therefore \(P_t\) on (3) are compact at each \(t>0\). Finally, for any large real z, the resolvent-integral tail \([\delta,\infty)\) equals \(e^{-z\delta}P_\delta\) times a bounded operator, hence is compact, while the initial integration interval has norm \(O(\delta)\). This proves Theorem A.

### 5. Exponential convergence, and the true equilibrium gap

For \(V=e^{\theta H}\), \(\theta\in(0,\min_b T_b^{-1})\), use the row formula (12) with \(\beta=2\theta\). Then \(P_tV/V\) tends uniformly to zero off expanding compacts and is globally bounded at each fixed t by \(e^{C_{2\theta}t}\). In particular \(P_1V\le aV+b\) for some \(a<1,b<\infty\). Iterating gives \(P_mV\le a^m V+b/(1-a)\) at integer m. We record minorization since the exact force is not \(C^\infty\).

First the deterministic physical-friction flow attracts every point to zero, uniformly for starts in any compact after large enough time. The Lyapunov function H is proper and nonincreasing. The only invariant subset of \(\{p_0=p_N=0\}\) is the origin: constant \(q_0\) and its equation force constant \(q_1\), and so on until all positions are constant; the strictly convex potential with unique minimum zero then forces the origin. LaSalle's conclusion also follows directly by compactness of a limiting orbit, and Lyapunov stability at the minimum upgrades pointwise attraction to uniform attraction on compacts by a finite-cover argument. Over any fixed finite time, both noises having sufficiently small sup norm gives uniform closeness to this deterministic flow on compact starts by the additive integral equation. This is an event of positive probability. Consequently every compact has a uniform positive chance to enter an arbitrary sufficiently small fixed neighborhood U of zero at any sufficiently large deterministic time.

There is a minorization from U over one additional fixed time, say one. At zero and zero noise the linearized drift, in the coordinate order of §4, is a lower-Hessenberg matrix D with all subdiagonal entries equal to one. Its Krylov vectors \(e_1,De_1,\ldots,D^{d-1}e_1\) span the whole space of dimension \(d=2(N+1)\): each next vector has its last new coordinate nonzero and no coordinate farther down. Thus the derivative of the one-time endpoint with respect to the left driving path is onto on Cameron–Martin paths. More explicitly its range is generated by integrations of \(e^{(1-s)D}e_1\) against deterministic controls; a covector annihilating these analytic functions annihilates all the Krylov vectors. Piecewise-constant controls are dense, so choose d orthonormal piecewise-constant controls with invertible endpoint derivative. Write the left Brownian motion as its finite Gaussian projection on their integrals plus an independent residual Gaussian path. The residual has positive probability of arbitrarily small sup norm: the coefficients of the orthogonal projection are finite linear combinations of Brownian increments, so a sufficiently small sup norm of the original path forces the residual to have small sup norm. The right path, independently, also has positive probability of small sup norm.

For \(x\in U\) and all residual and right paths with sufficiently small sup norms, the endpoint as a function of these d Gaussian coefficients is \(C^1\) on a fixed small coefficient ball and its derivative is uniformly close to the invertible derivative at the zero path. This follows from the additive integral equation and the continuous derivative of the drift on a fixed local compact. Also the endpoint at zero coefficients is uniformly close to zero. The inverse function argument with the common linear derivative (or contraction in the coefficient ball) then shows all these images contain the same smaller ball about zero, and the determinants are bounded above by a common constant. Change of variables on the coefficient ball and the strictly positive Gaussian density there imply a uniform lower bound by a fixed multiple of Lebesgue measure on the smaller image ball. Multiplying by the fixed positive probability of the two other path restrictions gives the claimed minorization. This proof uses only \(C^1\) of F.

Choose the Harris level set for the uniform drift bound \(b/(1-a)\), and choose a sufficiently large integer skeleton step m for the just-proved compact-start entrance followed by the one-unit minorization. The [Hairer–Mattingly Harris theorem](https://www.hairer.org/papers/harris.pdf#page=2) gives exponential weighted total variation convergence and the V-moment. The bound \(P_sV\le e^{C_{2\theta}s}V\) gives the continuous-time version. Pointwise convergence for bounded test functions also rules out any other invariant probability by dominated convergence, without assuming it has the V-moment.

At equal temperatures the Gibbs law is invariant (directly, the Hamiltonian part preserves H and volume and the end Ornstein–Uhlenbeck parts preserve the Maxwell factors). Markov contraction on its \(L^2\) and the preceding convergence on bounded functions imply strong convergence to equilibrium throughout \(L^2(\mu)\). The already compact \(P_1\) restricted to the mean-zero subspace cannot then have a peripheral eigenvalue; compactness and contractivity give spectral radius strictly below one on that subspace. This yields the claimed exponential operator-norm gap and completes Theorem B.

### 6. Prior work and scope boundaries

* Hairer–Mattingly (2009), (2.5)–(2.13) and §2.2, already derived the exponent from a fast localized oscillator, and made the spectral prediction for the actual invariant measure. Their §5 proves invariant-measure existence for the three-oscillator model, not the present positive-branch spectral compactness across arbitrary chain lengths. Parts II–IV address \(\Gamma<0\) and \(\Gamma=0\) independently of Part I. At unequal temperatures the spaces (3) carry exponential reference weights, not the true invariant law.
* [Cuneo–Eckmann–Hairer–Rey-Bellet, EJP 23 (2018), article 55](https://doi.org/10.1214/18-EJP177), C1–C5 and the main theorem, already provide the geometric Lyapunov/Harris machinery and high-energy dissipation for networks when interaction growth is at least pinning growth (C5). The present fixed quadratic interactions and pinning degree \(2k>2\) violate that assumption. Earlier strongly coupled anharmonic chains also have compactness in exponential weights, but in the opposite growth regime. The new high-energy estimate here is (7)–(11) at the HM exponent for the weak rescaled coupling and all starting states, with both friction signs.
* [Dymov–Lokutsievskiy–Sarychev, Proc. Steklov Inst. Math. 327 (2024), 78–95, arXiv:2406.19499](https://arxiv.org/html/2406.19499), §§1,4–5, already analyze propagation of Lie derivatives in deterministically damped oscillator chains; they explicitly do not compute an oscillator energy-decay rate and discuss the gap in stochastic mixing when pinning dominates. [Menegaki, JSP 181 (2020), 53–94](https://doi.org/10.1007/s10955-020-02565-5), uses weak anharmonicity and bounded-Hessian perturbations of a harmonic system. Neither is (11) or the compact resolvent of (2) at superquadratic homogeneous pinning. The conditional local density theorem, the Harris criterion, and the Schur estimate are existing ingredients, not separate novelty claims. Targeted author continuations, spectral/observability literature and public AI-research searches did not reveal the same positive-branch result; no universal priority is inferred.


## Part II: Exponential relaxation at the critical Hairer–Mattingly breather exponent

### 1. The critical question

Consider the path with sites \(0,\ldots,N\), \(N\ge 2\), and baths \(B=\{0,N\}\). Write
\[
\begin{split}
H(q,p)&=\tfrac12\sum_{i=0}^N p_i^2+U(q),\\
U(q)&=\sum_{i=0}^N\frac{|q_i|^{2k}}{2k}
       +\tfrac12\sum_{i=0}^{N-1}(q_{i+1}-q_i)^2,\\
X_H&=p\cdot\nabla_q-\nabla U\cdot\nabla_p,\qquad
S=\sum_{b\in B}\gamma_b(T\partial_{p_b}^2-p_b\partial_{p_b}),\qquad
L=X_H+S .
\end{split}                                                    \tag{1}
\]
There is no other noise, damping, spring or forcing. Each \(\gamma_b>0\) and the common temperature \(T>0\) are fixed and finite. Thus the independent Brownian terms in the equations for the two bath momenta have coefficients \(\sigma_b=\sqrt{2\gamma_b T}\). Use the original physical time and the observable semigroup \(P_t f(z)=\mathbb E_z f(Z_t)\) of this Langevin system. Let
\[
\mu(dz)=Z^{-1}e^{-H(z)/T}\,dq\,dp,\qquad
n=\max_i\min(i,N-i)=\lfloor N/2\rfloor,\qquad
\Gamma=1-2n(1-1/k).
\]
This is [HM, (1.4)–(1.5)], with the homogeneous pinning and quadratic coupling studied there. For \(2n+1\) sites the exponent is exactly [HM, (2.9), (2.13)]. Page 6 of the older author PDF compares \(2m\) sites with \(2m+2\), whereas page 6 of arXiv:0712.3884v2 compares \(2m\) with \(2m+1\). The actual distance of either middle site to its nearer bath is \(m-1\), as in the chain of \(2m-1\) sites. We therefore use the adjacent pairs \((3,4),(5,6),(7,8),\ldots\) with a common critical exponent within each pair.

**Theorem.** At \(k=2n/(2n-1)\), that is \(\Gamma=0\), for every such finite chain there exist \(C,c>0\) such that
\[
\|P_t f-\mu f\|_{L^2(\mu)}
       \le C e^{-ct}\|f-\mu f\|_{L^2(\mu)}\qquad(t\ge0).             \tag{2}
\]
Here \(\mu f=\int f\,d\mu\). There is no claim of uniformity in length or parameters, of an optimal rate, or of convergence in an unknown nonequilibrium invariant space.

The difficulty is not resolved by a negative essential-spectrum ray. That ray does not exclude additional spectrum near the imaginary axis, or a large resolvent for a nonnormal generator. Also, at criticality the deterministic dissipation estimate of [HP3] only gives a positive constant per unit physical time, not a divergent cost that overwhelms the constant in the weighted Feynman–Kac formula. We instead show that a long near-isometry would require an escaping probability whose end momenta are Maxwellian, independent of all the other variables, even though the fast Hamiltonian flow produces a nonvanishing translation of those very momenta. The proof below is independent of the essential-spectrum constructions.

### 2. The true semigroup and its local properties

We work with the strongly continuous contraction semigroup on \(L^2(\mu)\) and its actual closed generator, again denoted by \(L\). Its adjoint semigroup is \(J P_t J\), \(J f(q,p)=f(q,-p)\). Compactly supported smooth tests are in both generator domains, with actions \(X_H+S\) and \(-X_H+S\). The constant 1 is also in both domains with image zero. For time one we will use
\[
{\bf1}_K P_1\text{ is compact for each compact }K,\qquad
\|P_1 h\|_2=\|h\|_2\ \Longrightarrow\ h\text{ is constant}.         \tag{3}
\]
For completeness Appendix A proves all these facts for the exact, possibly noninteger power, using only \(C^1\) drift. Global compactness is neither used nor implied.

It suffices to work over the reals: the squared norm of a complex function is the sum of the squared norms of its real and imaginary parts, and the operators are real. If (2) fails, the norm of \(P_t\) on the closed mean-zero subspace is 1 at every \(t>0\), since a strict decrease at one time gives (2) by iteration and contractivity. By density and centering, choose real \(f_j\in D(L)\), \(\mu f_j=0\), \(\|f_j\|_2=1\), such that \(\|P_j f_j\|_2\to1\). One can take compact smooth functions minus their means and normalize. For \(0\le s\le j\), put \(g_s=P_s f_j\), suppressing \(j\) in \(g\), and form the probability
\[
m_j=\int_0^j\|g_s\|_2^2\,ds\sim j,\qquad
d\nu_j=\frac1{m_j}\int_0^j g_s^2\,ds\,d\mu.                       \tag{4}
\]
For every compact \(K\), \(\nu_j(K)\to0\). Indeed, for any choice \(1\le s_j\le j\), the vectors \(h_j=P_{s_j-1}f_j\) are centered and bounded, and
\[
0\le\|(I-P_1^*P_1)^{1/2}h_j\|_2^2\le1-\|P_j f_j\|_2^2\to0 .
\]
Every weak subsequential limit is therefore centered and norm-preserved by \(P_1\), hence zero by (3). By the compactness in (3), \(\|{\bf1}_K g_{s_j}\|_2\to0\). This is uniform over the stated times by the arbitrary choice of \(s_j\), and the first unit of time has vanishing weight in (4). In particular \(R=1+H\to\infty\) in \(\nu_j\)-probability.

### 3. Approximate invariance and the Maxwell constraint

For real \(g\in D(L)\) put \(\mathcal D(g)=-\langle g,Lg\rangle\ge0\). We first verify
\[
 \sum_{b\in B}\gamma_b T\|\partial_{p_b}g\|_2^2\le\mathcal D(g),
 \qquad
 \|g-\Pi g\|_2^2\le(\min_b\gamma_b)^{-1}\mathcal D(g),             \tag{5}
\]
where \(\Pi\) averages just the bath momenta against the product \(M_T\) of two \(N(0,T)\) laws. They are independent of the remaining variables under \(\mu\). No assumption about a global generator core is needed. For real compact smooth \(h\), the equilibrium mixed increment
\[
(2u)^{-1}\mathbb E_\mu[(g(Z_u)-g(Z_0))(h(Z_u)-h(Z_0))]
 =\left\langle g,\frac{2I-P_u-P_u^*}{2u}h\right\rangle
\]
tends to \(-\langle g,S h\rangle\) as \(u\downarrow0\). The two corresponding squared increments tend to \(\mathcal D(g),\mathcal D(h)\), respectively, by stationarity and the generator definition. Consequently
\[
|\langle g,-S h\rangle|^2\le\mathcal D(g)\langle h,-S h\rangle .
\]
Expand in the normalized product Hermite basis of \(M_T\), where \(-S\) has eigenvalues \(\lambda_a=\sum_b\gamma_b a_b\), \(a\in\mathbb N_0^2\), and let \(g_a\) be the coefficients in the other variables. We can test the last inequality with any finite Hermite sum with square-integrable coefficients: first cut off the Hermite polynomials smoothly in the Gaussian variables, which converges also after \(S\) by Gaussian tails, and approximate the coefficients by compact smooth functions since \(S\) does not differentiate them. Testing with the finite truncations of \(g\) gives \(\sum_a\lambda_a\|g_a\|_2^2\le\mathcal D(g)\). The Hermite derivative in variable \(p_b\) lowers degree with factor \(\sqrt{a_b/T}\). Thus the truncated derivatives converge in \(L^2\) to the weak derivatives, and the degree-zero projection is \(\Pi\). This proves (5).

Since \(g_s\) is differentiable in \(L^2\) with derivative \(Lg_s\), the integrated loss satisfies
\[
\int_0^j\mathcal D(g_s)\,ds=\tfrac12(1-\|P_j f_j\|_2^2)\le\tfrac12 .     \tag{6}
\]
Write \(v=p_B=(p_0,p_N)\), \(w=(q,(p_i)_{i\notin B})\), and let \(\bar\nu_j\) be the \(w\)-marginal of \(\nu_j\). Then
\[
\|\nu_j-\bar\nu_j\otimes M_T\|_{\rm TV}\longrightarrow0.             \tag{7}
\]
Indeed, replacing \(g_s^2\) by \((\Pi g_s)^2\) in (4) makes a product with \(M_T\) at cost \(O(m_j^{-1/2})\) in \(L^1\) by factoring the difference of squares and using (5)–(6) and Cauchy–Schwarz in space and time. The marginal changes by no more.

We also claim that for every \(\varphi\in C_c^1\)
\[
|\nu_j(X_H\varphi)|\le C m_j^{-1}\|\varphi\|_\infty+
                 C m_j^{-1/2}\|\nabla_v\varphi\|_\infty .          \tag{8}
\]
Here and below \(\nu_j(h)\) denotes an integral. To prove this first take compact smooth \(\varphi\). For \(g\in D(L)\) the nonnegative Jensen difference
\[
u^{-1}\{P_u(g^2)-(P_ug)^2\}
\]
has integral tending to \(2\mathcal D(g)\). Tested against \(\varphi\) it tends weakly in the sense of this pairing to
\(\int g^2 L^*\varphi\,d\mu-2\int \varphi g Lg\,d\mu\): indeed \((P_u^*\varphi-\varphi)/u\) converges pointwise to \(L^*\varphi\) and is bounded by \(\|L^*\varphi\|_\infty\) by the reversed Markov representation and Itô's formula, while \((P_u g)^2\) is differentiable at zero in \(L^1\). This gives
\[
\left|\int g^2 L^*\varphi\,d\mu-2\int\varphi g Lg\,d\mu\right|
\le 2\mathcal D(g)\|\varphi\|_\infty .
\]
Integrate at \(g=g_s\); the second term is the time derivative of \(\int\varphi g_s^2\,d\mu\). Hence \(|\nu_j(L^*\varphi)|\le3\|\varphi\|_\infty/m_j\). Gaussian integration by parts gives
\[
\nu_j(S\varphi)
=-\frac{2}{m_j}\sum_b\gamma_b T\int_0^j
  \int g_s\,\partial_{p_b}g_s\,\partial_{p_b}\varphi\,d\mu\,ds .
\]
This weak product rule follows by the same \(L^2\) Hermite approximations in (5); the derivatives are measurable in time by these approximations. Equations (5)–(6) bound its absolute value by \(C m_j^{-1/2}\|\nabla_v\varphi\|_\infty\). Now \(L^*=-X_H+S\) on tests yields (8), which extends by mollification on a common compact support and by linearity to complex \(C_c^1\) tests. In particular, (8) does not require second derivatives of the fast Hamiltonian flow.

### 4. Fast Hamiltonian transport without synchronizing energy shells

Let \(\phi_t\) be the undamped, noiseless Hamiltonian flow of (1). Set
\[
R=1+H,\quad A=R^{1/(2k)},\quad \alpha=\frac{k-1}{2k}=\frac1{4n},
\quad \tau=R^{-\alpha},\quad\varepsilon=\tau^2,\quad
\Phi_r(z)=\phi_{r\tau(z)}(z),\quad V_r(z)=v(\Phi_r(z)).
\]
This is an auxiliary deterministic flow; time in (2) has not been changed. Since \(X_H\tau=0\), \(\Phi_r\) is the flow of \(\tau X_H\). In the scaled variables \(x=q/A,\ y=p/\sqrt R\), it solves
\[
x_i'=y_i,\qquad
y_i'=-F(x_i)+\varepsilon\Delta x_i,\quad
F(x)=|x|^{2k-2}x,\quad \Delta x_i=\sum_{l\sim i}(x_l-x_i).          \tag{9}
\]
Primes denote differentiation in \(r\). The scaled energy \(\tfrac12\sum_i y_i^2+\sum_i|x_i|^{2k}/(2k)+\tfrac{\varepsilon}{2}\sum_{i=0}^{N-1}(x_{i+1}-x_i)^2\) equals \(1-1/R\). Scaled trajectories, the force, and its first derivative are uniformly bounded. The variational matrices of (9) at fixed scaling are therefore bounded uniformly for \(0\le r\le1\).

There is a uniform physical derivative bound
\[
\sup_{z,\;0\le r\le1}\|D_v V_r(z)\|<\infty .                       \tag{10}
\]
For \(b,b'\in B\), differentiating first at fixed physical time \(r\tau\) and then including the changing time gives
\[
\partial_{p_{b'}}(V_r)_b=
  \left.\partial_{y_{b'}(0)}y_b(r)\right|_{\text{fixed scaling}}
  +r\,\dot p_b(r\tau)\,\partial_{p_{b'}}\tau .                     \tag{11}
\]
The first term uses the same momentum scale at input and output, which cancels. In the second term the dot is physical Hamiltonian time, \(|\dot p_b|\le C\sqrt R/\tau\) by (9), and \(\partial_{p_{b'}}\tau=-\alpha \tau p_{b'}/R\). Thus this term is bounded by \(C|v|/\sqrt R\le C'\).

For \(u\in\mathbb R^2\) define \(\psi(z)=e^{iu\cdot v}\) and, for fixed \(0\le r\le1\),
\[
G_r(z)=\tau(z)\int_0^r\psi(\Phi_l(z))\,dl .
\]
The exact identity \(X_H G_r=\psi\circ\Phi_r-\psi\) follows by the flow property and \(X_H\tau=0\). Also \(\|G_r\|_\infty\le1\) and \(\|\nabla_v G_r\|_\infty\le C(1+|u|)\) by (10). Apply (8) with \(\varphi=\chi(R/M)G_r\), where the smooth cutoff equals 1 up to 1 and vanishes beyond 2 on the positive axis. This is \(C_c^1\), the cutoff is invariant under \(X_H\), and its bath derivatives are \(O(M^{-1/2})\) for \(M\ge1\). Let \(M\to\infty\) for each \(j\), using bounded convergence on the difference of exponentials. We obtain
\[
\left|\nu_j(e^{iu\cdot V_r})-\nu_j(e^{iu\cdot v})\right|
\le C(1+|u|)m_j^{-1/2}\quad(j\text{ large}).                      \tag{12}
\]
In particular, by (7) and the continuity theorem for characteristic functions, \(V_r\) converges in law under \(\nu_j\) to \(M_T\) at every fixed \(r\in[0,1]\). This step is not a claim that a stationary measure of the noisy process is stationary after a state-dependent time change.

### 5. The fast motion is asymptotically a bath translation

In this section convergence in probability is with respect to \(\nu_j\). The tightness of \(V_r\) and escape of \(R\) imply \(y_b(r)\to0\) in probability for each fixed \(r\in[0,1]\), including zero. The second derivatives of \(y\) in (9) are uniformly bounded, since \(F\) is \(C^1\). For \(0<r\le1\) Taylor's formula yields
\[
|F(x_b(0))|\le \frac{|y_b(r)-y_b(0)|}{r}+Cr+C\varepsilon .
\]
Taking first \(j\to\infty\) and then \(r\downarrow0\) proves \(x_b(0)\to0\) in probability at both ends.

For \(0\le a\le1\), put \(z^a=(w,av)\) and \(R_a=R(z^a)=R-(1-a^2)|v|^2/2\). Then \(R_a/R\to1\) in probability uniformly in \(a\), since \(v\) is tight. For the trajectories starting at \(z^a\), each with its own scaling \(R_a\), the initial scaled end positions and end velocities thus tend uniformly to zero in probability. In (9) the neighbors stay bounded and their force on an end is \(O(R_a^{-2\alpha})\). By Gronwall and \(F(0)=0\), the scaled end positions and velocities tend to zero in probability uniformly over \(a,r\in[0,1]\). As \(F'(0)=0\), the first term of (11), evaluated at \(z^a\), tends to \(\delta_{bb'}\) uniformly in probability. Explicitly, the corresponding variational equation for the \(y_b\)-row is the time integral of \(-F'(x_b)\) times the \(x_b\)-row plus \(\varepsilon\) times its discrete Laplacian, added to the initial row; all the position rows are uniformly bounded. The second term of (11) is \(O(|v|/\sqrt{R_a})=o_{\mathbb P}(1)\). Integrating \(D_v V_r(w,av)v\) over \(a\) gives
\[
V_r(w,v)=v+D_r(w)+o_{\mathbb P}(1),\qquad D_r(w)=V_r(w,0).           \tag{13}
\]
The flow in \(D_r\) uses the energy of \((w,0)\), not that of \((w,v)\).

For each fixed \(r,u\), boundedness of the complex exponential, (13), and (7) show
\[
\nu_j(e^{iu\cdot V_r})
=e^{-T|u|^2/2}\,\bar\nu_j(e^{iu\cdot D_r})+o(1).
\]
By (12) the left side tends to \(e^{-T|u|^2/2}\), which never vanishes. Therefore \(D_r\) tends in distribution to zero for every \(r\). Bounded convergence in \(r\) now gives
\[
\int \int_0^1\min(1,|D_r(w)|^2)\,dr\,d\bar\nu_j(w)\longrightarrow0.     \tag{14}
\]
No unbounded-moment convergence has been used.

### 6. Every high-energy state contradicts (14)

We give the deterministic argument, including why large boundary spikes cannot invalidate the bounded test in (14). For any starting point of (9) at sufficiently large \(R\), put \(d_i=\min(i,N-i)\) and write \(Z_i=\varepsilon^{d_i}y_i\) for the weighted velocities in this section only. With \(\deg i\) the degree on the path, one differentiation gives
\[
 Z_i''=-(F'(x_i)+\varepsilon\deg i)Z_i
         +\sum_{l\sim i}\varepsilon^{\,1+d_i-d_l}Z_l .             \tag{15}
\]
All coefficients are bounded. Write \(B_0^2=\sum_i(|Z_i(0)|^2+|Z_i'(0)|^2)\). There is \(c_0>0\) such that \(B_0^2\ge c_0\varepsilon^{2n}\). Indeed, otherwise along a high-energy sequence every \(y_i(0),y_i'(0)\) would tend to zero, forcing every \(F(x_i(0))\to0\) by (9); this contradicts the normalized energy tending to 1.

The two-end observation estimate of [HP3, §2], here for zero damping, reads
\[
c_1 B_0^2\le\int_0^1(|Z_0|^2+|Z_N|^2)\,dr,\qquad
\sup_{0\le r\le1}\sum_i |Z_i(r)|^2\le C_1 B_0^2 .                \tag{16}
\]
For clarity the second estimate is immediate by Gronwall. If the first failed as \(R\to\infty\), divide (15) by \(B_0\), take a violating sequence, and extract uniformly convergent subsequences of the normalized velocities and their first derivatives by bounded coefficients, Gronwall and equicontinuity. The scaled \(x_i\) also admit uniform limits by (9), so the diagonal coefficients converge. In the limit the only surviving off-diagonal coefficients are 1 from neighbors with depth larger by one. Both boundary functions vanish identically, so their equations force the next functions to vanish, and induction propagates inward. For odd length the two inductions reach the same central site; for even length the two equal-depth central sites are each reached from a nearer end. No unit initial vector can survive. This proves (16) for all sufficiently large \(R\).

Since \(Z_b=y_b\), \(b\in B\), we have \(\int_0^1 |V_r|^2dr\ge c_1 R B_0^2\) and \(\sup_r |V_r|^2\le C_1 R B_0^2\). At the critical exponent
\[
R B_0^2\ge c_0 R\varepsilon^{2n}
        =c_0 R^{1-4n\alpha}=c_0.
\]
Thus for a fixed \(\eta>0\), uniformly over all sufficiently energetic starts,
\[
\int_0^1\min(1,|V_r|^2)\,dr\ \ge\
\frac{c_1 R B_0^2}{1+C_1 R B_0^2}\ \ge\ \eta .                    \tag{17}
\]
This uses the upper as well as the lower estimate in (16), and includes starts with many energetic sites. Apply (17) to \((w,0)\). Its energy tends to infinity in \(\bar\nu_j\)-probability because \(R_0=R-|v|^2/2\to\infty\) in \(\nu_j\)-probability. This contradicts (14).

Consequently there is a physical time \(t_0>0\) with \(\|P_{t_0}\|_{L^2_0(\mu)}<1\). For any \(a\) strictly between this norm and 1, \(\|P_t\|_{L^2_0(\mu)}\le a^{\lfloor t/t_0\rfloor}\), proving (2). This establishes the claimed operator-norm relaxation, not just exclusion of zero from an essential-spectrum set.

### Appendix A. Gibbs invariance, domains and compact localization

The drift is \(C^1\) and the noise is additive. For a continuous driving path on a fixed time interval subtract its additive displacement from \(p\), writing \(\bar p=p-\sigma W\) with the increments inserted only in the bath entries. The resulting ordinary differential equation has
\[
\left|\frac{d}{dt}\left(\tfrac12|\bar p|^2+U(q)\right)\right|
\le C_{t_*,\|W\|_\infty}\big(1+\tfrac12|\bar p|^2+U(q)\big)
\quad(0\le t\le t_*),
\]
because the Hamiltonian terms cancel except for the displacement times \(\nabla U\), and \(|\nabla U|\le C(1+U)\). The same bound holds with the Hamiltonian sign reversed and for either sign of the friction. This proves pathwise nonexplosion, uniform compact containment for bounded path norms and compact starts, and the usual continuous dependence on the path and initial point; differentiability in finite-dimensional additive controls follows by the variational equation. The deterministic drift flow with zero driving path is a global diffeomorphism since it is also complete backwards.

The Hamiltonian flow preserves \(H\) and volume and the bath Ornstein–Uhlenbeck semigroup is reversible for \(M_T\), so each preserves \(\mu\). Their alternating products with step \(t/l\) converge to the Langevin semigroup. Here are details to justify also the adjoint. With a common continuous Brownian realization of modulus of continuity \(\omega_W(h)\), on a compact set a step of size \(h\) in either order equals the initial state plus the sum of the two drifts times \(h\), plus \(\sigma\Delta W\), with error \(O(h^2+h\omega_W(h))\). For the OU step this follows by integration by parts of its deterministic exponential kernel against \(W\); for the Hamiltonian step it follows by local Lipschitz continuity. The exact integral equation has the same step expansion. Take a compact ball containing the exact path in its interior with a positive margin. Up to the first discrete exit, these expansions on a slightly enlarged ball and the discrete Gronwall inequality give error \(O_t(h+\omega_W(h))\), precluding exit for small \(h\). This applies as well with Hamiltonian sign reversed. Thus the product limits hold pointwise on bounded continuous input, and in \(L^2(\mu)\) by domination. The adjoint products have reversed order and reversed Hamiltonian sign. Passing to the limit proves invariance and the asserted adjoint identity, since momentum reflection changes exactly the Hamiltonian sign in law. Markov contraction and density extend the identities to \(L^2\); path continuity and density give strong continuity. Itô's formula on smooth compact tests for the two processes gives the generator actions and domains stated in §2. All subsequent use of \(D(L)\) is for this closed generator, not a formal closure chosen in advance.

For (3) it is convenient to give a direct short-interval density argument. Order the \(d=2(N+1)\) variables as
\((p_0,q_0,p_1,q_1,\ldots,p_N,q_N)\). The drift Jacobian has zero entries in columns \(j<i-1\) in row \(i\), and every entry in position \((i,i-1)\), \(i\ge2\), is 1. Fix compact starting set \(K\) and restrict both Brownian paths to have sup norm \(<M\) on \([0,1]\). Along all such paths the drift Jacobian is uniformly bounded. Write \(U_*(1,s)\) for the fundamental matrix of the linearization from \(s\) to 1. The iterated-integral expansion of this matrix gives
\[
 (U_*(1,1-r))_{i1}=\frac{r^{i-1}}{(i-1)!}+O_{K,M}(r^i),
 \qquad 0\le r\le1 .                                               \tag{A1}
\]
Indeed it takes at least \(i-1\) factors to reach row \(i\) from column 1; at exactly that length the unique path uses only the unit subdiagonal. The remaining terms are bounded by the corresponding tail of an exponential series.

Choose real orthonormal polynomials \(P_0,\ldots,P_{d-1}\) of degrees \(0,\ldots,d-1\) on \([0,1]\) with Lebesgue measure, and use the \(d\) controls
\[
u_l(s)=h^{-1/2}P_{l-1}((1-s)/h)\,{\bf1}_{[1-h,1]}(s),
\qquad l=1,\ldots,d .
\]
Decompose the left Brownian path into the independent standard Gaussian coefficients \(a_l=\int u_l\,dW_0\) times the paths \(\int_0^\cdot u_l(s)ds\), and an independent residual path. This follows directly from Gaussian covariance. Condition on the residual and the right path. For a fixed starting point, the time-one endpoint \(E(a)\) is \(C^1\) in the coefficients; the \(l\)-th derivative column equals
\(\sigma_0\int_0^1 U_*(1,s)e_1 u_l(s)ds\).
By (A1), multiplying derivative row \(i\) by \(h^{-i+1/2}\) gives the fixed matrix with entries
\[
\frac{\sigma_0}{(i-1)!}\int_0^1 r^{i-1}P_{l-1}(r)\,dr
\]
up to \(O_{K,M}(h)\). This matrix is invertible by the polynomial bases. Fix \(h>0\) small enough that the scaled derivative is within half the least singular value of the fixed matrix in operator norm on the entire retained set. For fixed residual and right paths, the allowed \(a\)'s form an open convex set, since the norm constraint is on an affine function of \(a\). Integrating the derivative on line segments proves injectivity there; the unscaled Jacobian determinant is bounded away from zero for this fixed \(h\).

Change of variables in the Gaussian coefficients therefore bounds the retained transition subkernel by a constant times Lebesgue measure on a common compact endpoint set. It is likewise bounded relative to \(\mu\) there. Integrating out the conditioning preserves the bound, so the operator with starting cutoff \({\bf1}_K\) and retained paths is Hilbert–Schmidt (the joint measure with starting law \({\bf1}_K\mu\) has bounded density relative to \(\mu\otimes\mu\)). For the discarded paths, Cauchy–Schwarz bounds the squared output at a starting point by the probability of the discarded Brownian event times \(P_1|f|^2\). Integration and invariance show the discarded norm is at most the square root of that probability, tending to zero as \(M\to\infty\). This proves compact localization.

Finally, for every starting point \(x_0\), the kernel from all starts in some neighborhood of \(x_0\) dominates a positive multiple of Lebesgue measure on a common ball about the deterministic time-one endpoint from \(x_0\). To see this, use the preceding derivative at zero paths and zero coefficients with \(K\) a compact neighborhood of \(x_0\). On a small fixed coefficient ball, the derivative remains uniformly close to that invertible derivative for all nearby starts and small residual and right paths by continuous dependence of the variational equation. The corresponding endpoints at zero coefficients are uniformly close to the deterministic endpoint. The contraction mapping argument with the fixed inverse derivative then puts a common smaller endpoint ball in every image: the map \(a\mapsto a-D E_0(0)^{-1}(E(a)-y)\), with \(E_0\) the zero-residual, zero-right-path map at \(x_0\), has Lipschitz constant at most \(1/2\) and displacement at zero below half the coefficient radius for all \(y\) in that smaller ball. Upper bounds on the determinant and a Gaussian density lower bound on the coefficient ball give the conditional minorization. The event of sufficiently small residual and right paths has positive probability: each control has bounded variation, so \(|\int u_l\,dW_0|\le C_h\|W_0\|_\infty\) by integration by parts, and the original Brownian paths have positive small-ball probabilities.

Equality in the time-one \(L^2\) contraction means zero conditional variance of \(f(Z_1)\) given the start, for \(\mu\)-almost every start. Every starting neighborhood in the preceding minorization has positive \(\mu\)-measure and hence contains such a start. Thus \(f\) is almost everywhere constant on the associated endpoint ball. The deterministic time-one map is onto, so these balls cover the entire connected phase space. Overlapping balls have the same constant, and a countable subcover yields a single constant almost everywhere. This finishes (3).

### 7. Scope and related work

* [HM] M. Hairer and J. C. Mattingly, [Slow energy dissipation in anharmonic oscillator chains](https://doi.org/10.1002/cpa.20280), Comm. Pure Appl. Math. 62 (2009), 999–1032. We use the [older author PDF](https://www.hairer.org/papers/Anharmonic.pdf) and [arXiv:0712.3884v2](https://arxiv.org/pdf/0712.3884v2), equations (1.4)–(1.5), (2.9), (2.13), §2.2, Theorems 3.11, 3.13 and Remark 3.12; the [Wiley](https://onlinelibrary.wiley.com/doi/10.1002/cpa.20280) and [Warwick repository](https://wrap.warwick.ac.uk/id/eprint/27730/) records were used only for bibliographic and abstract information. The critical spectral-gap prediction is theirs; the two author-text versions differ on even lengths as described in §1. In particular their lack of compact resolvent at the quartic threshold for three or four sites is compatible with (2). The proof here does not replace the actual chain by their one-dimensional comparison diffusion.
* Part I, Section 2, gives the weighted-velocity observation in (15)–(16). Part III establishes zero essential spectrum at negative \(\Gamma\); Part IV gives a nonzero critical essential inclusion. Neither spectral inclusion is used to infer the norm bound proved here.
* [Cuneo, Eckmann, Hairer, Rey-Bellet](https://arxiv.org/pdf/1712.09413), Condition C5 and Theorem 2.13 parts 2–3, require interaction growth at least as large as pinning growth; here the respective powers are \(2<2k\). [Dymov, Lokutsievskiy, Sarychev](https://arxiv.org/pdf/2406.19499), §§4–5, study deterministic degenerate damping and discuss the difficulty of stochastic mixing for dominant pinning, rather than this \(L^2\) bound.
* [Menegaki](https://arxiv.org/pdf/1909.11718), §1 and Theorem 1.2, and [Lu](https://arxiv.org/pdf/2607.13953), Assumptions 2.2 and 2.5, concern weakly anharmonic perturbations; the unbounded Hessian in (1) is outside those regimes. Finite Gaussian projections and conditional changes of variables, also used by Lu, are not claimed as novel; in Appendix A they are only used locally with a fixed length. [Germain, La and Menegaki](https://arxiv.org/pdf/2606.01358), §12.1, review the strong-pinning obstruction citing [HM].
* [Dietert, Hérau, Hutridurga and Mouhot](https://arxiv.org/pdf/2209.09340), Hypothesis 3, (1.10), establish exponential stabilization under geometric control and several other hypotheses, including coercivity on the full velocity space modulo the single velocity equilibrium. That assumption fails for (1): \(S\) acts only on the two bath momenta and annihilates arbitrary functions of the interior momenta. Here we use only the bath-momentum Maxwell projection and extract additional information from the fast Hamiltonian flow.
* [Eckmann and Hairer, *Spectral properties of hypoelliptic operators*](https://www.hairer.org/papers/cusp.pdf), Comm. Math. Phys. 235 (2003), §5.2, Assumption 3 and Theorem 5.5, prove compact resolvent and a spectral cusp for a model with auxiliary bath variables and interactions that grow faster than the pinning. Their Remark 5.4 gives an early qualitative explanation of slow transmission when pinning dominates, not the threshold of (1). [Hairer, *How hot can a heat bath get?*](https://arxiv.org/pdf/0810.5431), §1 and Theorem 1.1, gives total-variation rates with energy-dependent prefactors for two oscillators with a noise-only endpoint (an infinite-temperature bath), with a different exponential-relaxation threshold at \(k=4/3\) in the superquadratic range; it does not give an equilibrium \(L^2\) result for (1).
* [Becker and Menegaki](https://doi.org/10.1016/j.jfa.2021.109286), J. Funct. Anal., article 109286 ([arXiv:2009.06572](https://arxiv.org/pdf/2009.06572), Theorem 1), and [Becker, Menegaki and Yu](https://arxiv.org/pdf/2309.00945), §1.3 and §3, study spectral gaps and their dependence on length for harmonic chains and variants (including longer-range interactions in the latter). Their energies are quadratic; (2) concerns superquadratic pinning and does not estimate how the gap scales with length.

The comparisons concern the stated models and results; they are not an assertion of absolute priority.


## Part III: Zero essential spectrum at the Hairer–Mattingly breather threshold

**Part summary.**

Consider the finite chain of Hairer–Mattingly [HM] with quadratic nearest-neighbour springs, homogeneous pinning \(V(q)=|q|^{2k}/(2k)\), \(k>1\), and two end Langevin baths. Let \(n\) be the greatest graph distance of a site from its nearer bath. For every chain length with an interior site, \(0\) belongs to the semi-Fredholm essential spectrum of the generator on the exponential weights used by [HM, §3] whenever \(k>2n/(2n-1)\). This covers the entire negative-exponent branch of the [HM, §2.2] conjecture in those spaces, including true invariant-measure \(L^2\) for equal-temperature baths. The proof follows exact high-amplitude Hamiltonian breathers and uses a positive periodic quadratic energy for transverse fluctuations. Normalizing the monodromy logarithm by the anisotropic symplectic matrix before estimating it permits growth of the oscillatory displacements of inner sites, including the regime below \(k=3/2\). No assertion is made about the unknown unequal-temperature invariant-measure space. Part IV gives a critical essential-spectrum inclusion, not an absence statement near zero.

### 1. Model, quantifiers, and statement

Index the \(N+1\) sites by \(0,\ldots,N\), \(N\ge2\). There are no external springs or forcing. Write
\[
H(q,p)=\sum_{i=0}^N\Big(\tfrac12p_i^2+\tfrac1{2k}|q_i|^{2k}\Big)
       +\tfrac12\sum_{i=0}^{N-1}(q_{i+1}-q_i)^2,
\quad
L=X_H+\sum_{b=0,N}\gamma_b(T_b\partial_{p_b}^2-p_b\partial_{p_b}).
\tag{1}
\]
Here \(X_H\) is the Hamiltonian vector field, \(\gamma_b,T_b>0\), and \(L\) is the closed Markov generator on \(\mathcal H_\beta=L^2(e^{-\beta H}\,dq\,dp)\) with \(0<\beta<2\min_b T_b^{-1}\). This is the model in [HM, (1.4)–(1.5), §2 and §3.2]. The semigroup and domain conventions are detailed in Appendix A. Use \(\sigma_{\rm e}\) in the [HM, Definition 3.1] sense: the set where the shifted operator is neither upper nor lower semi-Fredholm.

Set \(c=\lfloor N/2\rfloor\), \(n=\min(c,N-c)=\lfloor N/2\rfloor\), and
\[
\Gamma=\frac{2n}{k}+1-2n,\qquad k_*(n)=\frac{2n}{2n-1}.
\tag{2}
\]
For odd chain length \(2n+1\) this is the parameter in [HM, (2.9), (2.13)]; for even length we use the distance of an actual middle site to its **nearer** endpoint, as required by the two end responses. Thus a chain with \(2m\) sites has \(n=m-1\); the opposite bath is one step farther away. This geometric convention avoids reading an inconsistent comparison of even lengths in the prose following [HM, (2.9)] as a definition.

**Theorem 1.** For every \(N\ge2\), every \(k>k_*(\lfloor N/2\rfloor)\), and all bath and weight parameters just specified, \(0\in\sigma_{\rm e}(L:\mathcal H_\beta\to\mathcal H_\beta)\). In the equal-temperature case \(T_0=T_N=T,\ \beta=1/T\), this proves the negative-exponent prediction of [HM, §2.2] on the true Gibbs space, and rules out uniform exponential \(L^2\) relaxation on the mean-zero space.

Theorem 3.11 and Remark 3.12 of [HM] already prove this for three and four sites at \(k>2\), and give noncompactness at \(k=2\) for both lengths. Theorem 3.13 proves it for at least five sites at \(k>3/2\), and yields only noncompactness at \(k=3/2\). The new spectral range is \(2n/(2n-1)<k\le3/2\) for \(N+1\ge5\); the four-site case here supplies the same unified proof, not a new conclusion. In particular, for seven sites the onset proved here is \(k>6/5\). No uniform estimate as \(N\to\infty\) is used or claimed. For unequal temperatures \(\mathcal H_\beta\) is their exponential reference space, not presumed equivalent to \(L^2\) of a nonequilibrium steady state. Positive-\(\Gamma\) compactness and the presence of a gap at \(\Gamma=0\) are not proved.

Multiplication by \(e^{-\beta H/2}\) gives a unitary conjugation to flat \(L^2\). Set \(a=\beta/2\), \(a_b^*=T_b^{-1}-a>0\). In this representation the generator and its Hilbert adjoint have expressions
\[
\begin{split}
\widetilde L^+ &= X_H+\sum_b\gamma_bT_b D_b(a,a_b^*),\\
\widetilde L^- &=-X_H+\sum_b\gamma_bT_b D_b(a_b^*,a),\\
D_b(u,v)&=\partial_{p_b}^2+(u-v)p_b\partial_{p_b}-uv\,p_b^2+u .
\end{split}
\tag{3}
\]
In particular the adjoint Gaussian exponent switches separately at each bath, not globally if \(T_0\ne T_N\).

### 2. A family of exact periodic orbits and its phase chart

Let \(F(q)=V'(q)=|q|^{2k-2}q\) and \((\Delta q)_i=\sum_{j\sim i}(q_j-q_i)\) on the finite path. We first remove the baths and work with the exact Hamiltonian dynamics. Use an amplitude \(A\to\infty\), \(\varepsilon=A^{-2(k-1)}\), \(\omega(A)=A^{k-1}\nu(\varepsilon)\), and an angular variable \(\theta\) of period \(2\pi\). We construct
\[
Q_i(A,\theta)=A v_i(\varepsilon,\theta),\qquad
P_i(A,\theta)=\omega(A)\partial_\theta Q_i(A,\theta),
\qquad
\nu(\varepsilon)^2v_i''+F(v_i)=\varepsilon\Delta v_i.
\tag{4}
\]
All \(v_i\) are even and half-period antisymmetric, and \(v_c(0)=1\). At \(\varepsilon=0\) the sites other than \(c\) vanish and \(v_c=v_*\), the unit-amplitude oscillator with \(\nu_*^2v_*''+F(v_*)=0\), frequency normalized to unit angular phase, \(\nu_*=\nu(0)>0\). It is positive on \((-\pi/2,\pi/2)\) with simple zeros at \(\pi/2+\pi\mathbb Z\).

Here are details of the continuation and the tail exponents. The implicit function theorem is applied from even half-antisymmetric \(C^2\) functions to the corresponding \(C^0\) functions, with the extra scalar condition \(v_c(0)=1\). The composition \(F:C^0\to C^0\) is \(C^1\) since \(k>1\). The linearized off-centre operators \(\nu_*^2\partial_\theta^2\) are invertible on this symmetry class, seen by solving the Neumann–Dirichlet problem on \([0,\pi/2]\). At the centre the homogeneous linearized solution with value one and zero derivative at zero is \(v_*+(k-1)\theta v_*'\), obtained by amplitude differentiation of the free oscillator at fixed \(\theta\). Its value at \(\pi/2\) is nonzero. The linearization without the amplitude condition is therefore invertible at fixed \(\nu\). Varying \(\nu\) gives a linear response \(v_*/((k-1)\nu_*)\) in \(v_c\), which changes its value at zero by a nonzero amount; consequently the joint derivative including the amplitude condition is invertible. Thus \(\nu\) and \(v_i\) are \(C^1\) in \(\varepsilon\) up to zero in the indicated spaces.

For \(i\ne c\) let \(d_i=|i-c|\). Then
\[
v_i=O(\varepsilon^{d_i}),\quad
\partial_\varepsilon v_i=O(\varepsilon^{d_i-1}),\quad
\varepsilon^{-d_i} v_i\longrightarrow w_{d_i}
\quad\text{in }C^2_\theta,
\quad
w_0=v_*,\ \nu_*^2w_j''=w_{j-1}.
\tag{5}
\]
The \(w_j\) use the same symmetry class. To prove the estimates, apply the bounded inverse of \(\partial_\theta^2\) in the off-centre equations and absorb the diagonal \(\varepsilon v_i\) terms and \(F(v_i)=o(\|v_i\|_\infty)\). The vector of off-centre \(C^2\) norms is then bounded by \(C\varepsilon\) times its adjacency matrix product plus \(C\varepsilon\) at the sites adjacent to \(c\). The finite path Neumann series has no path of length less than \(d_i-1\) from that forcing and gives \(O(\varepsilon^{d_i})\). Differentiating the equations gives the same inequality for the derivative norms, with source \(O(\varepsilon^{d_i-1})\), including the bounded derivative of \(\nu\) and any centre-neighbour term. For a source at distance \(d_j\), a path to \(i\) has length \(r\ge|d_i-d_j|\), whence \(d_j-1+r\ge d_i-1\). The same series proves the derivative bound. Divide by \(\varepsilon^{d_i}\) and iterate outwards; contributions from the diagonal, the farther neighbour, and the local nonlinearity are \(O(\varepsilon)\), \(O(\varepsilon^2)\), and \(O(\varepsilon^{d_i(2k-2)})\), respectively. This proves the limits. On \([0,\pi/2]\) the inverse with Neumann–Dirichlet end data changes strict interior sign and yields a nonzero boundary derivative when its source has strict interior sign. Thus every \(w_j\) has alternating strict sign there and only the simple zeros forced by symmetry.

Put \(b_i(A)=A\varepsilon^{d_i}\) for \(i\ne c\). From (5),
\[
\begin{split}
\|Q_i\|_{C^2}+A\|\partial_A Q_i\|_{C^2}&\lesssim b_i,\\
\|P_i\|_{C^1}+A\|\partial_A P_i\|_{C^1}&\lesssim \omega b_i,\\
|Q_i(A,\theta)|&\gtrsim b_i\,\operatorname{dist}(\theta,\pi/2+\pi\mathbb Z),\\
|A\partial_A Q_i(A,\theta)|&\lesssim b_i\,\operatorname{dist}(\theta,\pi/2+\pi\mathbb Z).
\end{split}
\tag{6}
\]
The last two bounds follow from the simple fixed zeros, the \(C^1\) convergence of normalized profiles, and the same exact zeros for the amplitude derivative. This is useful when \(V''\) is Hölder rather than Lipschitz at zero.

The map \((A,\theta)\mapsto(Q_c,P_c)\) is a \(C^1\) coordinate chart for all sufficiently large \(A\), with \(\theta\) modulo \(2\pi\). In fact
\[
\det\frac{\partial(Q_c,P_c)}{\partial(A,\theta)}
=A\omega\left(v_*v_*''-k(v_*')^2+O(\varepsilon)\right)
=-\frac{A\omega}{\nu_*^2}\left(1+O(\varepsilon)\right).
\tag{7}
\]
The last identity uses the conserved energy of \(v_*\) with amplitude one. To check injectivity, the even orbit is strictly decreasing in displacement on \(0<\theta<\pi\), and increasing on \(\pi<\theta<2\pi\); the \(C^2\) convergence and the nonzero turning accelerations preserve this property. Its turning values are exactly \(\pm A\). On each fixed-displacement branch of a fixed sign of momentum, (7) implies strict monotonicity of the momentum in \(A\). Therefore these loops do not intersect and form an injective chart with the displayed Jacobian. In particular
\[
|\partial_{p_c}A|\lesssim\omega^{-1},\qquad
|\partial_{p_c}\theta|\lesssim(A\omega)^{-1}.
\tag{8}
\]

The bath momentum of the orbit has order
\[
P_b=O(\omega b_b)=O\big(A^{\,2d_b-(2d_b-1)k}\big).
\tag{9}
\]
It goes to zero uniformly in the phase when \(k>k_*(n)\). At equality it stays bounded; the nonzero limiting profile at a bath with \(d_b=n\) is \(\nu_* w_n'\), whereas the farther bath, if any, has zero limiting profile. Formula (5) derives the amplitude rather than assuming that the forced slow sites remain at bounded displacement.

### 3. Exact transverse dynamics in a growing breather

In the central chart keep \(A,\theta\), and for each other site let \(r_i=q_i-Q_i(A,\theta)\), \(s_i=p_i-P_i(A,\theta)\). Put \(r_c=0\) in the residual discrete Laplacian. This notation \(s_i\) denotes a momentum displacement, not the phase. The branch split at the centre gives two intervals, denoted \(\mathfrak s\in\{\mathrm L,\mathrm R\}\), each with one bath. On a side let \(K_{\mathfrak s}\) be its positive definite spring matrix, including the spring to the fixed centre residual \(r_c=0\): thus \(r^T K_{\mathfrak s}r\) is a sum of squared differences plus \(r_{\rm nearest}^2\). Let \(\mathfrak r=r_{c-1}+r_{c+1}\). Since the background orbit solves the full Hamiltonian equations, the following identities are exact:
\[
\begin{split}
X_H A &=\mathfrak r\,\partial_{p_c}A,\qquad
X_H\theta=\omega+\mathfrak r\,\partial_{p_c}\theta,\\
X_H r_i&=s_i-\mathfrak r\,\partial_{p_c}Q_i,\\
X_H s_i&=-(K_{\mathfrak s}r)_i-[F(Q_i+r_i)-F(Q_i)]
                              -\mathfrak r\,\partial_{p_c}P_i .
\end{split}
\tag{10}
\]
The derivatives in the last two lines are through the central chart alone. Indeed the only residual forcing of the true central \((q_c,p_c)\) relative to (4) is \((0,\mathfrak r)\). This avoids replacing the centre by a free oscillator in an error term that can grow at long-chain thresholds.

Call a site \(i\ne c\) growing if \(1-2d_i(k-1)>0\); otherwise call it bounded. Define
\(\Omega_i=b_i^{k-1}\) on growing sites, \(\Omega_i=1\) on bounded sites, \(u_i=\Omega_i r_i\), and \(Y_{\mathfrak s}=(u_i,s_i)_{i\in\mathfrak s}\). For all large \(A\), \(\Omega_i\ge1\). Let \(\Lambda=\max_i\Omega_i\) (equal to one if no site grows). Since the largest growing shift, if present, is \(b_{c\pm1}=A^{3-2k}\),
\[
\epsilon_F(A):=\Lambda/\omega\longrightarrow0.
\tag{11}
\]
This is valid for every fixed \(k>1\): when \(1<k<3/2\) the exponent in \(\Lambda/\omega\) is \(-2(k-1)^2\), and when \(k\ge3/2\), \(\Lambda=1\).

On growing sites use the Taylor remainder
\[
|F(Q_i+r_i)-F(Q_i)-V''(Q_i)r_i|
                 \lesssim \Omega_i^{-(2k-1)}|u_i|^{2k-1}.
\tag{12}
\]
Only \(k<3/2\) can have growing sites, so \(F'\) is globally Hölder of exponent \(2k-2\) and (12) is valid even at the crossings \(Q_i=0\). On bounded sites keep the exact convex potential difference
\[
W_i(A,\theta,u_i)=V(Q_i+u_i)-V(Q_i)-F(Q_i)u_i\ge0.
\tag{13}
\]
The functions \(W_i,\partial_{u_i}W_i,\partial_{u_i}^2W_i,A\partial_A W_i,A\partial_A\partial_{u_i}W_i\) have uniform polynomial bounds in \(1+|u_i|\) there, because \(Q_i\) and \(A\partial_A Q_i\) are bounded. This includes a site whose orbit displacement approaches a nontrivial phase-dependent function of order one.

On a side let \(\Omega\) be the diagonal matrix of the \(\Omega_i\) and let
\[
J_\Omega=\begin{pmatrix}0&\Omega\\-\Omega&0\end{pmatrix},\qquad
B_{\mathfrak s}(A,\theta)
=\operatorname{diag}\left(
\Omega^{-1}K_{\mathfrak s}\Omega^{-1}
+\operatorname{diag}_{i\ {\rm growing}}\frac{V''(Q_i)}{\Omega_i^2},\ I\right).
\tag{14}
\]
The omitted entries of the second diagonal term are zero. Uniformly as \(A\to\infty\), \(\|B_{\mathfrak s}\|+\|A\partial_A B_{\mathfrak s}\|\lesssim1\), and the phase-average \(\bar B_{\mathfrak s}\ge c_1 I\) for a constant \(c_1>0\). For the hot diagonal this follows from (5)–(6), since \(V''(Q_i)/\Omega_i^2=(2k-1)|Q_i/b_i|^{2k-2}\) and its mean has a uniform positive lower bound; (6) also controls its amplitude derivative, including its exact fixed zeros. On the bounded coordinates use \(\Omega_i=1\) and \(K_{\mathfrak s}\ge c_2I\): the spring form controls \(c_2\sum |u_i|^2/\Omega_i^2\). These two lower bounds together control all coordinates, without discarding cross-springs.

For clarity, write \(Y=(Y_{\mathrm L},Y_{\mathrm R})\), and use \(o_A(1)\mathcal P(Y)\) for a bound \(\eta(A)(1+|Y|)^C\) with \(\eta(A)\to0\) and fixed \(C\), uniform in \(\theta\). In these coordinates (10) becomes
\[
X_H Y_{\mathfrak s}
=J_\Omega B_{\mathfrak s}Y_{\mathfrak s}
 +(0,-(\partial_{u_i}W_i)_{i\ {\rm bounded}})+o_A(1)\mathcal P(Y).
\tag{15}
\]
Here and below the bounded part has zero entries at growing sites. To check every error in (15), the growing Taylor error is (12). The coefficient of \(\mathfrak r\) in the scaled displacement row is \(O(\Omega_i b_i/(A\omega))=O(\epsilon_F\varepsilon^{d_i})\), and in the momentum row is \(O(b_i/A)=O(\varepsilon^{d_i})\), by (6)–(8); \(|\mathfrak r|\lesssim|Y|\). Differentiating the scale \(\Omega_i(A)\) adds \(O(|Y|^2/(A\omega))\). This proves (15) with no loss involving an unshifted, growing inner site. It also gives \(|X_HY|\lesssim\Lambda \mathcal P(Y)\); the amplitude and phase errors from (10) are \(O(|Y|/\omega)\) and \(O(|Y|/(A\omega))\).

### 4. A positive Floquet energy at anisotropic scales

Freeze \(A\) and a side. Let \(\Phi(\theta)\) solve \(Y'=J_\Omega B_{\mathfrak s}Y/\omega\) in angular time with \(\Phi(0)=I\), and \(M=\Phi(2\pi)\). Then \(\Phi-I=O(\epsilon_F)\) uniformly over a period and \(M\) is symplectic for the form with matrix \(J_\Omega^{-1}\). Thus the real principal logarithm, defined by the near-identity series, satisfies \((\log M)^T J_\Omega^{-1}+J_\Omega^{-1}\log M=0\). This follows directly from \(M^{-1}=J_\Omega M^T J_\Omega^{-1}\) and \(\log M^{-1}=-\log M\). The effective Hessian
\[
B_F=\frac{\omega}{2\pi}J_\Omega^{-1}\log M
\tag{16}
\]
is real symmetric. Crucially it satisfies \(B_F=\bar B_{\mathfrak s}+O(\epsilon_F)\), not just a bound involving \(\Lambda^2/\omega\). Indeed
\[
M-I=\frac{J_\Omega}{\omega}\int_0^{2\pi}B_{\mathfrak s}(\theta)\Phi(\theta)\,d\theta,\qquad
\log M=(M-I)\sum_{m\ge0}\frac{(-1)^m(M-I)^m}{m+1}.
\tag{17}
\]
The first equality removes the left \(J_\Omega\) exactly in (16). The integral is \(2\pi\bar B_{\mathfrak s}+O(\epsilon_F)\) and the series factor is \(I+O(\epsilon_F)\). Consequently \(B_F\) is uniformly positive definite. Differentiating the linear integral equation and the convergent series, using the bounds for \(A\partial_A B_{\mathfrak s}\), \(A\partial_A \Omega\) entrywise relative to \(\Omega\), and \(A\omega'/\omega\), gives \(A\partial_A\Phi=O(\epsilon_F)\) and \(A\partial_A B_F=O(1)\). The integral in (17) again cancels \(J_\Omega\) before differentiating. This is why the estimate applies even if some linearized inner frequencies diverge and \(\Lambda^2/\omega\) does not vanish.

Let \(\Pi(\theta)=\Phi(\theta)e^{-\theta\log M/(2\pi)}\). It is \(2\pi\)-periodic and
\[
\|\Pi-I\|+\|\partial_\theta\Pi\|+\|A\partial_A\Pi\|\lesssim\epsilon_F.
\]
Thus
\[
E_{\mathfrak s}^F(A,\theta,Y_{\mathfrak s})
=\tfrac12Y_{\mathfrak s}^{T}\Pi^{-T}B_F\Pi^{-1}Y_{\mathfrak s}
\tag{18}
\]
is positive definite and is invariant under the frozen operator \(\omega\partial_\theta+(J_\Omega B_{\mathfrak s}Y_{\mathfrak s})\cdot\nabla_{Y_{\mathfrak s}}\). In fact \(\Pi^{-1}Y_{\mathfrak s}\) then evolves by the constant Hamiltonian matrix \(J_\Omega B_F\) in physical time. The Hessian of (18) is \(\bar B_{\mathfrak s}+O(\epsilon_F)\), with \(A\partial_A\) uniformly bounded and \(\partial_\theta=O(\epsilon_F)\). In particular \(\partial_sE_{\mathfrak s}^F=s+O(\epsilon_F)|Y_{\mathfrak s}|\), with the corresponding second derivative in the momentum block \(I+O(\epsilon_F)\).

### 5. A transverse energy corrected for all bounded sites

Denote phase averaging by an overbar and let \(\mathcal I\) denote the periodic zero-mean primitive of a \(2\pi\)-periodic zero-mean function. Define
\[
\begin{split}
G_{\mathfrak s}&=\omega^{-1}\sum_{i\in\mathfrak s\ {\rm bounded}}
                 s_i\,\mathcal I\big[\partial_{u_i}W_i-
                                       \partial_{u_i}\bar W_i\big](A,\theta,u_i),\\
E_{\mathfrak s}&=E_{\mathfrak s}^F+
           \sum_{i\in\mathfrak s\ {\rm bounded}}\bar W_i(A,u_i)+G_{\mathfrak s}.
\end{split}
\tag{19}
\]
The primitive has uniform polynomial bounds in \(u_i\), also after \(A\partial_A\) or \(\partial_{u_i}\). The first estimate in the next display is the needed approximate conservation law for the exact \(X_H\), not just for the frozen linearization:
\[
X_HE_{\mathfrak s}=o_A(1)\mathcal P(Y),\qquad
\partial_{p_b}E_{\mathfrak s}=s_b+o_A(1)\mathcal P(Y),\qquad
\partial_{p_b}^2E_{\mathfrak s}=1+O(\epsilon_F)
\quad(b\text{ on }\mathfrak s).
\tag{20}
\]
To verify the first, apply (15) to (18). The frozen terms cancel exactly. The only leading discrepancy is \(-\sum_{\rm bounded}s_iW_{i,u}\), because the momentum gradient in (18) differs from \(s\) by \(O(\epsilon_F)|Y|\). The amplitude and phase errors in (10) multiply \(O(A^{-1})|Y|^2\) and \(O(\epsilon_F)|Y|^2\); the coordinate remainder in (15) also gives \(o_A(1)\mathcal P(Y)\). Applying \(X_H\) to \(\bar W\) contributes \(\sum_{\rm bounded}s_i\bar W_{i,u}\) plus the same type of small remainder. The term \(\omega\partial_\theta G_{\mathfrak s}\) cancels this combined discrepancy. The additional derivatives of \(G_{\mathfrak s}\) carry \(1/\omega\); in particular their \(Y\)-derivatives times \(X_HY=O(\Lambda)\mathcal P(Y)\) are \(O(\epsilon_F)\mathcal P(Y)\). This proves the first estimate even when a bounded site has an order-one phase-dependent displacement. At an end bath the physical momentum derivative is exactly \(\partial_{s_b}\), since the chart depends only on the centre and the other variables are shifted by its data. Thus the other estimates follow from the momentum block of (18) and the linear dependence in \(s\) of \(G_{\mathfrak s}\). All estimates also hold if \(\Gamma=0\); the difference there is the surviving \(P_b\) in \(p_b=s_b+P_b\).

### 6. Both singular sequences

Choose \(A_m=3^m\) for all sufficiently large \(m\). Let \(\chi\in C_c^\infty((1,2))\) be nonzero and nonnegative, and choose a smooth real cutoff \(\rho(Y/\log A_m)\) equal to one when \(|Y|\le\log A_m\) and zero when \(|Y|\ge2\log A_m\). For \(\widetilde L^+\) use the coefficients \(u_b=a\) on both sides; for \(\widetilde L^-\) use \(u_b=a_b^*\). In either case put \(v_b=T_b^{-1}-u_b\). Define the nonzero compactly supported unnormalized functions
\[
\Psi_m^\pm
=\chi(A/A_m)\rho(Y/\log A_m)
       \exp\left(-\sum_{\mathfrak s} u_{b(\mathfrak s)}E_{\mathfrak s}\right).
\tag{21}
\]
Here \(b(\mathfrak s)\) is the bath of that side. Each of the two operators sees its own two coefficients; no relation between the two temperatures is needed. The functions are extended by zero outside the large-amplitude chart and are \(C^1\) with continuous second derivatives in both bath momenta. Appendix A places them in the required generator domains.

On the support of the transverse cutoff, \(G_{\mathfrak s}=o(1)\) uniformly, since it is bounded by a polynomial in \(\log A_m\) divided by \(\omega\). The quadratic part of \(E_{\mathfrak s}\) is uniformly positive and \(\bar W_i\ge0\). On a fixed unit ball in \(Y\), the energies and also the amplitudes in the exponent of (21) are uniformly bounded. The Jacobian of the change of physical variables is the absolute value in (7) times \(\prod_{i\ne c}\Omega_i^{-1}\): the residual translations are triangular, and the diagonal rescaling contributes these reciprocal factors. For \(A\in[A_m,2A_m]\) all these powers are comparable to their values at \(A_m\). It follows that
\[
\|\Psi_m^\pm\|_2^2
\asymp A_m^2\omega(A_m)\prod_{i\ne c}\Omega_i(A_m)^{-1}.
\tag{22}
\]
The upper bound follows by integrating a Gaussian in \(Y\), and the lower by restricting to a subinterval where \(\chi\) is bounded away from zero and to \(|Y|\le1\). The same Gaussian estimate shows that every fixed polynomial in \(|Y|\) has bounded \(L^2\) multiplier norm on these packets, relative to the right side of (22) to the power \(1/2\).

For the Hamiltonian part of (3), (20) makes the derivative of the exponent \(o_A(1)\mathcal P(Y)\), including for each side separately. For the OU at \(b\), its action on the uncut exponential in (21) divides by that exponential to give
\[
u_b^2(E_{\mathfrak s,p_b})^2-u_b E_{\mathfrak s,p_b p_b}
-u_b(u_b-v_b)p_b E_{\mathfrak s,p_b}-u_bv_b p_b^2+u_b .
\tag{23}
\]
This polynomial is exactly zero at \(E_{\mathfrak s,p_b}=p_b,\ E_{\mathfrak s,p_b p_b}=1\), for both coefficient orders. If \(k>k_*(n)\), (9) and (20) give these identities up to \(o_A(1)\mathcal P(Y)\), since \(p_b=s_b+P_b\) and \(P_b=o(1)\). Hence (23) is also \(o_A(1)\mathcal P(Y)\). This is an actual estimate for the operator and its adjoint, not an estimate of mechanical dissipation alone.

The bath derivatives of \(\chi(A/A_m)\) vanish, and its Hamiltonian derivative is \(O(|Y|/(A_m\omega))\) on its support, by (10). The terms obtained by differentiating \(\rho\) are supported at \(|Y|\ge\log A_m\). Their coefficients have only polynomial growth in \(A_m\) and \(Y\): use (15) for the Hamiltonian term and the exact bath-direction derivative for the terms in (3). The Gaussian tail on that region is \(O(\exp(-c(\log A_m)^2))\), which absorbs any such factor. Terms with \(\chi'\) rather than \(\chi\) obey the same integral upper bound used in (22) times the small factor. We have proved
\[
\frac{\|\widetilde L^+\Psi_m^+\|_2}{\|\Psi_m^+\|_2}\longrightarrow0,\qquad
\frac{\|\widetilde L^-\Psi_m^-\|_2}{\|\Psi_m^-\|_2}\longrightarrow0 .
\tag{24}
\]
This also accounts for both temperature-dependent zeroth-order terms in (3).

For either family, the normalized functions have disjoint \(A\)-supports and thus are orthonormal, in particular weakly null. For a closed operator that is upper semi-Fredholm, the closed-range estimate bounds the norm on the complement of the finite-dimensional kernel by a constant times the norm of its image. A weakly null unit approximate kernel violates that estimate. The first sequence in (24) rules out upper semi-Fredholmness of \(\widetilde L^+\); the second rules out upper semi-Fredholmness of its adjoint, hence lower semi-Fredholmness of \(\widetilde L^+\). This proves Theorem 1 in the exact essential-spectrum sense of [HM] (and proves it after the unitary conjugation back). In the equal-temperature Gibbs space one may subtract the projection of the normalized right sequence on constants, which goes to zero by weak convergence. A uniform exponential bound on the mean-zero semigroup would give a bounded generator inverse there by the semigroup integral, contradicting (24).

At \(k=k_*(n)\), (9) gives only bounded \(P_b\). The same estimates with \(O(1)\mathcal P(Y)\) in (23) already give a bounded normalized graph sequence with no strongly convergent subsequence. Since the generator has a nonempty resolvent set, this implies noncompact resolvent for every such chain length. The sharper inclusion of a specific nonzero critical essential-spectrum locus is proved in Part IV.

### Appendix A. Weighted semigroup and admissible domain

All bath temperatures and weights are fixed while forming a sequence. The multiplication \(f\mapsto e^{-\beta H/2}f\) is unitary from \(\mathcal H_\beta\) to flat \(L^2\), and direct differentiation gives (3) on compact smooth functions. Here are semigroup details that also justify using the actual adjoint for noninteger \(k\). The differential part of \(\widetilde L^+\) without its zeroth-order term has additive bath noise and drift equal to \(X_H\) plus constant coefficients times \(p_b\partial_{p_b}\). Its divergence is constant. Its zeroth-order potential, the sum of \(\gamma_bT_b(a-aa_b^*p_b^2)\), is bounded above. The formal adjoint reverses the drift and subtracts its divergence from this potential, giving (3).

For either sign of the drift the additive-noise flow exists globally, both forward and as a pathwise inverse on any finite interval. One verification is to subtract the bounded noise path from momentum. For the resulting time-dependent ordinary differential equation use the kinetic energy in the subtracted momentum plus the potential part \(U(q)\) of \(H\). Its absolute derivative is bounded on each such interval by a path-dependent constant times \(1+\tfrac12|p_{\rm subtracted}|^2+U(q)\), since \(|\nabla U(q)|\lesssim1+U(q)\). Gronwall applies in both time directions. The drift is \(C^1\), and its flow Jacobian is \(\exp(t\,\mathrm{div}\,b)\), where \(b\) is this drift and the divergence is constant. Jensen's inequality, this Jacobian, and the upper bound on the zeroth-order potential therefore give a flat \(L^2\) bound of the form \(e^{Ct}\) for the Feynman–Kac operators. They are strongly continuous: use pointwise short-time convergence on compact smooth input, weak convergence against compact tests by domination, the bound on the norm as \(t\downarrow0\), and density. By change of variables in the pathwise flow and reversal of its additive Brownian increments, their \(L^2\) adjoints are the Feynman–Kac operators for the reversed drift and potential minus the divergence. For either operator, Itô's formula for compact smooth functions identifies the generator with (3) there.

For the plus sign these operators equal the conjugates of the original Markov operators: with \(g=e^{\beta H/2}\) this is the usual \(g^{-1}L(g\cdot)\) transform. To justify the identity globally, first stop on exiting a finite ball. The change of drift on the stopped process follows by the exponential martingale for \(g\), which has bounded stochastic logarithmic derivative on the ball; the residual multiplier is the displayed Feynman–Kac potential. For nonnegative test data let the balls increase to the whole space, using nonexplosion on both sides and monotone convergence of the indicators of not exiting. Density and the just-proved \(L^2\) bound then give the identity in \(\mathcal H_\beta\). Thus the generators used in (24) are the closed generator and its adjoint, rather than an arbitrary extension. Finally every compactly supported \(C^1\) function having continuous second derivatives in \(p_0,p_N\) is in both domains with the indicated action: ordinary mollification approximates the functions and precisely the needed derivatives on a common compact set. Closedness gives the assertion. This covers (21) for all real \(k>1\) in the theorem.

### Notes on attribution and nearest results

[HM, (2.5)–(2.9)] already derive the formal tail exponent by repeated integration along an isolated hot oscillator, interpret its energy-decay scale, and state the negative spectral prediction. [HM, §§3.2–3.3] already use two Weyl sequences and bath-dependent Gaussian exponents. Their estimate (3.7) relies on a twice-integrated coordinate shift that stays bounded for \(k\ge3/2\); below it, even the nearest-neighbour displacement tends to infinity. Our additional ingredients are the exact periodic-orbit chart, the anisotropically normalized *positive* transverse Floquet energy, and the bounded-site periodic correction, which together justify both operator limits at the original predicted exponent. Neither the Weyl criterion nor anti-continuum continuation or general Floquet theory is claimed new.

[PS, Theorems 1–2] already continue Hamiltonian Klein–Gordon breathers and prove criteria for their deterministic Floquet stability in a weak-coupling setting with nondegenerate onsite minima. That does not construct the generator/adjoint packets here, where the uncoupled cold-site frequency vanishes and some physical displacements grow. [CEHR, conditions C1–C5 and main theorem] treat exponential relaxation when springs grow at least as fast as pinning; C5 fails here. [M, §1.1.1 and assumptions H1–H2] cites the negative spectral question, but treats bounded-Hessian perturbations of harmonic systems; its pinning-power notation is not substituted for the \(2k\) in [HM]. [DLS, §§4–5] analyze deterministic degenerate damping and discuss stochastic mixing; the rotor/energy-rate claims there are not this Gibbs-weighted spectral result. [GLM, §12.1] still cites [HM] as the strong-pinning example; it does not extend their threshold. [GKLO, §§2–3] study external periodic forcing and bounded-Hessian anharmonic perturbations, not the autonomous strongly pinned generator. [H] has an undamped noisy endpoint at infinite temperature and two oscillators; its critical rate statements concern a different process. None of these scope comparisons is a claim of exhaustive priority.


- [HM] M. Hairer and J. C. Mattingly, *Slow energy dissipation in anharmonic oscillator chains*, Comm. Pure Appl. Math. **62** (2009), 999–1032, https://doi.org/10.1002/cpa.20280 and https://www.hairer.org/papers/Anharmonic.pdf .
- [PS] D. Pelinovsky and A. Sakovich, *Multi-site breathers in Klein–Gordon lattices: stability, resonances and bifurcations*, Nonlinearity **25** (2012), 3423–3451, https://pelinovsky.math.mcmaster.ca/PaperBank/KGlattice.pdf .
- [CEHR] N. Cuneo, J.-P. Eckmann, M. Hairer and L. Rey-Bellet, *Non-Equilibrium Steady States for Networks of Oscillators*, https://arxiv.org/abs/1712.09413 .
- [M] A. Menegaki, *Quantitative Rates of Convergence to Non-equilibrium Steady State for a Weakly Anharmonic Chain of Oscillators*, J. Stat. Phys. **181** (2020), 53–94, https://doi.org/10.1007/s10955-020-02565-5 .
- [DLS] A. Dymov, L. Lokutsievskiy and A. Sarychev, *Strict Lyapunov functions and energy decay in Hamiltonian chains with degenerate damping*, https://arxiv.org/abs/2406.19499 .
- [GLM] P. Germain, J. La and A. Menegaki, *A review on the kinetic theory of oscillator chains*, https://arxiv.org/pdf/2606.01358 .
- [GKLO] P. L. Garrido, T. Komorowski, J. L. Lebowitz and S. Olla, *Convergent Power Series for Anharmonic Chain with Periodic Forcing*, https://doi.org/10.1007/s10955-026-03577-3 .
- [H] M. Hairer, *How hot can a heat bath get?*, Comm. Math. Phys. **292** (2009), 131–177, https://arxiv.org/abs/0810.5431 .


## Part IV: A critical essential-spectrum curve for the Hairer–Mattingly heat chain

### Statement

Use precisely the finite Hamiltonian chain, Langevin parameters, exponential reference weight \(\mathcal H_\beta\), and essential-spectrum convention of Part III, Section 1. Thus \(N+1\ge3\), \(n=\lfloor N/2\rfloor\), \(c=\lfloor N/2\rfloor\), \(d_b=|b-c|\) at a bath, and \(0<\beta<2\min_b T_b^{-1}\). Here fix
\(k=k_*(n)=2n/(2n-1)\), so \(\Gamma=0\). In the notation Part III, (4)–(5), let
\[
p_{\infty,b}(\theta)=
\begin{cases}
\nu_*w_n'(\theta), &d_b=n,\\
0,&d_b>n,
\end{cases}
\qquad
\mathfrak c_b=\frac1{2\pi}\int_0^{2\pi}p_{\infty,b}(\theta)^2\,d\theta .
\tag{S1}
\]
The profile \(v_*=w_0\) is the unit-amplitude free orbit at angular period \(2\pi\), \(\nu_*^2v_*''+V'(v_*)=0\). The functions \(w_j\) solve \(\nu_*^2 w_j''=w_{j-1}\) in the even half-antisymmetric class. In particular \(p_{\infty,b}\) is the limit of the exact bath momentum on the Hamiltonian breather, has zero phase mean, and \(\mathfrak c_b>0\) for every nearer bath \(d_b=n\).

**Theorem S.** Write \(a=\beta/2,\ a_b^*=T_b^{-1}-\beta/2\). For every \(\xi\in\mathbb R\),
\[
\lambda_\beta(\xi)
=-\sum_{b=0,N}\gamma_bT_b\mathfrak c_b
           (a+i\xi)(a_b^*-i\xi)
\quad\text{belongs to }\sigma_{\rm e}(L:\mathcal H_\beta\to\mathcal H_\beta).
\tag{S2}
\]
Consequently at equal temperatures \(T_0=T_N=T\) and \(\beta=1/T\), the essential spectrum in the actual Gibbs space contains the real half-line
\[
\left(-\infty,-\frac{\sum_b\gamma_b\mathfrak c_b}{4T}\right].
\tag{S3}
\]
For arbitrary bath temperatures and weights (S2) can be a parabola rather than a real half-line; its real part is strictly negative and is maximal at \(\xi=0\). In the even-site case only the nearer bath contributes for the chosen centre. Selecting the other of the two central sites also proves (S2) for the reflected choice of \(c\), with the nearer bath interchanged and its own \(\gamma_b,T_b\). This is an inclusion, not an equality or a proof of a gap at \(\Gamma=0\). At unequal temperatures it remains a statement in the specified exponential reference space, not \(L^2\) of an unidentified invariant law.

The limiting profile in (S1) follows from \(P_b=\omega A\varepsilon^{d_b}\partial_\theta(\varepsilon^{-d_b}v_b)\), \(A^{k}\varepsilon^{d_b}=A^{2d_b-(2d_b-1)k}\), and (5) of Part III. No independent energy decay theorem is needed. The variance for identical nearer endpoints is the same oscillator-primitive constant used in the heuristic [HM, (2.9)] at the critical exponent (unit-amplitude versus unit-energy normalization cancels here because \(2n-(2n-1)k=0\)); the spectral curve is a different claim.

### Proof

Use [Part III, §§2–5] with \(\Gamma=0\), retaining its exact physical Hamiltonian \(H\), the centre chart \((A,\theta)\), the residual momenta \(s_b=p_b-P_b(A,\theta)\), and the energies \(E_{\mathfrak s}\) with (20). In particular \(X_H E_{\mathfrak s}=o_A(1)\mathcal P(Y)\) and the derivative in a bath direction is \(s_b+o_A(1)\mathcal P(Y)\), with second derivative \(1+o_A(1)\). The norm notation \(o_A(1)\mathcal P(Y)\) is as in [Part III, §3]; it controls any fixed polynomial times a coefficient going to zero uniformly in the phase. Here \(P_b\) is bounded, not small, and also has bounded \(A\partial_A P_b\) by [Part III, (6)].

Let \(\sigma=\pm1\) distinguish the flat generator and its adjoint, with expression \(\sigma X_H+\sum_b\gamma_bT_b D_b(u_b,v_b)\) from [Part III, (3)]. For \(\sigma=+1\), \((u_b,v_b)=(a,a_b^*)\); for \(\sigma=-1\) the two are interchanged. Multiplication by \(e^{i\xi H}\) commutes with \(X_H\) and, for the bath operator, gives the exact algebraic identity
\[
e^{-i\xi H}D_b(u_b,v_b)e^{i\xi H}=D_b(z_b,w_b),
\qquad z_b=u_b+i\xi,\quad w_b=v_b-i\xi.
\tag{S4}
\]
In fact \(\partial_{p_b}\) is replaced by \(\partial_{p_b}+i\xi p_b\), which shifts the first-order and zeroth-order terms as in (S4). Here \(w_b\) as a scalar in (S4) is distinct from the orbit profile \(w_j(\theta)\) in (S1). Throughout the proof \(\xi\) is fixed; no large-\(\xi\) uniformity is needed.

Consider initially just the uncut exponential \(\exp(-\sum_{\mathfrak s}z_{b(\mathfrak s)} E_{\mathfrak s})\) for the conjugated operator in (S4). The Hamiltonian derivative is \(o_A(1)\mathcal P(Y)\) times this exponential. For the bath at \(b\), insert \(E_{\mathfrak s,p_b}=s_b+o_A(1)\mathcal P(Y)\), \(E_{\mathfrak s,p_bp_b}=1+o_A(1)\), and \(p_b=s_b+P_b(A,\theta)\) into the polynomial (23) of Part III with \(u_b,v_b\) replaced by \(z_b,w_b\). After division by the exponential the surviving term, including its prefactor \(\gamma_bT_b\), is
\[
D^{\rm osc}_b(A,\theta,Y)
= -\gamma_bT_b\left(z_b(z_b+w_b)s_bP_b
                       +z_bw_b\,P_b^2\right).
\tag{S5}
\]
In particular no \(s_b^2\) term remains. All omissions are \(o_A(1)\mathcal P(Y)\) because \(P_b\) is bounded.

Let \(D^{\rm osc}=\sum_b D^{\rm osc}_b\) and put an overbar over its phase average at fixed \(A,Y\). The identity \(\int_0^{2\pi}P_b(A,\theta)\,d\theta=0\) holds exactly since \(P_b=\omega\partial_\theta Q_b\); therefore
\[
\overline{D^{\rm osc}}(A)
=-\sum_b\gamma_bT_b z_bw_b\,\overline{P_b^2}(A)
\ \longrightarrow\ -\sum_b\gamma_bT_b z_bw_b\,\mathfrak c_b .
\tag{S6}
\]
Remove the fluctuating remainder by multiplying the exponential by \(e^{C_\sigma}\), with
\[
C_\sigma(A,\theta,Y)
=\frac{\sigma}{\omega(A)}
     \mathcal I\big[\overline{D^{\rm osc}}-D^{\rm osc}\big](A,\theta,Y),
\tag{S7}
\]
where \(\mathcal I\) is the periodic zero-mean primitive of [Part III, §5]. This is \(O(\omega^{-1})(1+|Y|)\), as are its \(A\partial_A\) and \(Y\) derivatives at the relevant order, by the amplitude and phase bounds for \(P_b\). Its first bath derivatives are \(O(\omega^{-1})\) and its pure second bath derivatives vanish. Equations [Part III, (10)–(11), (15)] therefore give
\[
\sigma X_H C_\sigma=\overline{D^{\rm osc}}-D^{\rm osc}+o_A(1)\mathcal P(Y).
\tag{S8}
\]
The error involving \(X_HY\) is bounded by \((\Lambda/\omega)\mathcal P(Y)\); the slower \(A\) derivative and the correction to \(\dot\theta=\omega\) are smaller, by (8) and (10) of Part III. The product corrections in \(D_b(z_b,w_b)\) are \(o_A(1)\mathcal P(Y)\) as well, by the bath derivative bounds on \(C_\sigma\) and the polynomial bound of the previous bath logarithmic derivative. Thus the generator applied to the new uncut amplitude has leading multiplier (S6).

To finish, use the same compactly supported factor \(\chi(A/A_m)\rho(Y/\log A_m)\) from [Part III, §6] and restore \(e^{i\xi H}\). The norm comparison (22) holds for this packet: the Fourier factor is unimodular, \(\operatorname{Re} z_b=u_b>0\), and \(C_\sigma=o(1)\) on the support of the transverse cutoff. The Hamiltonian commutator with that cutoff still has polynomial coefficients and support in the Gaussian tail. In the \(e^{i\xi H}\)-conjugated representation the bath commutators with both cutoffs differ from those of [Part III, §6] only by fixed complex polynomial coefficients; \(\partial_{p_b}A=0\) remains exact. All these contributions are negligible after normalization as before. The packets are in the closed generator domains by [Part III, Appendix A], since the additional factors preserve \(C^1\) and the required continuous bath-momentum second derivatives on compact supports.

For \(\sigma=+1\), the limit (S6) is \(\lambda_\beta(\xi)\). For \(\sigma=-1\) the product \(z_bw_b\) is the conjugate of the product for \(\sigma=+1\), so the limit is \(\overline{\lambda_\beta(\xi)}\), the value required for the adjoint. Each normalized sequence is weakly null by disjoint \(A\)-supports. The two-sided semi-Fredholm criterion used in [Part III, §6] proves (S2).

In equilibrium \((a+i\xi)(a-i\xi)=1/(4T^2)+\xi^2\); varying \(\xi\) gives (S3). Generally the real part is \(-\sum_b\gamma_bT_b\mathfrak c_b(aa_b^*+\xi^2)\). The sign is the sign of the Markov generator \(L\); the opposite-sign model Schrödinger operator used for orientation in [HM, §2.2] would give a positive ray instead.

### Normalization check in the quartic case

For \(n=1,\ k=2\), in unit-amplitude physical time the free periodic displacement is \(\operatorname{cn}(t\,|\,1/2)\), with period \(4K(1/2)\). Its zero-mean primitive is \(\sqrt2\arcsin(\operatorname{sn}(t\,|\,1/2)/\sqrt2)\). This follows by differentiation and half-period antisymmetry. Its mean squared value, independently integrated over the period, is \(0.635469911918\), agreeing with [HM, (2.11)]. That quadrature is only a normalization check. The spectral proof uses the exact limit (S1), not the numerical approximation.

### Prior art and limit

[HM, Theorem 3.11 and Remark 3.12] already prove critical noncompactness at \(k=2\) for three and four oscillators. [HM, Theorem 3.13] already proves noncompactness at \(k=3/2\) for \(N+1\ge5\). Their §2.2 discussion of a limiting one-dimensional gradient diffusion predicts a critical essential band and a spectral gap, but does not locate the band for the actual chain. This note proves an explicit curve of inclusion for that chain without comparing spectra of two different generators. It does not exclude other essential or discrete spectrum above this curve. The nearby oscillator and Floquet results and the originality search are recorded in Part III; a separate search for the critical essential spectral location found no same-model prior in material checked. [H, Theorem 1.1] proves critical rate/tail results for two oscillators with an infinite-temperature undamped bath, not the essential spectrum in this finite-temperature chain.

- [HM] M. Hairer and J. C. Mattingly, *Slow energy dissipation in anharmonic oscillator chains*, Comm. Pure Appl. Math. **62** (2009), 999–1032. https://doi.org/10.1002/cpa.20280 and https://www.hairer.org/papers/Anharmonic.pdf .
- [H] M. Hairer, *How hot can a heat bath get?*, Comm. Math. Phys. **292** (2009), 131–177. https://arxiv.org/abs/0810.5431 .

