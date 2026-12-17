# Mori–Zwanzig reduction beyond an orthogonal generator

**Felix Dongting Fei**  
December 17, 2026

**Abstract.** For conditional observations of a Hamiltonian flow, a closed orthogonal evolution, an ordinary Dyson formula, and an exact equation for the observed history are different assertions. A compact smooth submersion has a canonical orthogonal unitary group and an ordinary Dyson identity for Sobolev data. A smooth variable-rank observation of a compact Gibbs flow can have neither natural orthogonal generator. A different Gibbs example has a unitary orthogonal group and a graph-smooth resolved output, yet a nonzero interface flux is absent from the ordinary Dyson equation. We prove a causal observed-history equation that does not require orthogonal generation or closability of the microscopic output, and a single-datum test for when the ordinary Dyson formula is valid. In finite dimension, resolved correlations can decay exponentially while inverse-response memory retains persistent modes: deleting the whole kernel after any long window then causes a nonvanishing all-time rollout error. For genuine stationary finite cells we construct positive Markov models with explicit uniform errors on the entire half-line. They approximate the observed law and a filtered causal history without reproducing an exact imaginary-axis pole. An explicit reversal-symmetric Hamiltonian readout separates hidden time reversal from ordinary detailed balance.

## 1. Setting and guiding distinctions

Use a complex Hilbert space with inner product linear in the second variable. Let \(L\) generate a strongly continuous semigroup \(U(t)\) on \(H\), with \(\|U(t)\|\le e^{\omega t}\). Let \(P\) be any orthogonal projection and \(Q=I-P\); put \(E=PH,\ K=QH\). For a stationary smooth Hamiltonian flow we use its Koopman group, with the invariant probability measure, and the **actual** conditional expectation onto the observation. Neither finite rank nor a bound on \(PL\) is presumed. Write \(Jf(t)=\int_0^t f(s)\,ds\) and \(U*f(t)=\int_0^t U(t-s)f(s)\,ds\). All time intervals below have arbitrary finite length \(T>0\).

It matters which problem one solves:

* The raw mild equation [WS, §II.3, (8) and the following display] asks for \(w\in C([0,T];H)\) with
  \[
     Jw(t)\in D(L),\qquad w(t)-x=QLJw(t)\quad(0\le t\le T).                 \tag{1}
  \]
* In the Bochner Dyson equation [WS, (10); W, §IV] assume \(PL:D(L)\to E\) closable and use exactly its graph closure:
  \[
    w=U(\cdot)x-U*h,\qquad h(t)=\overline{PL}\,w(t)\ {\rm a.e.},
    \qquad h\in L^1(0,T;E),\quad w\in C([0,T];H).                         \tag{2}
  \]
  This is not an assertion for a formal product on an unspecified domain. A true residual has \(x=g=QLa\), \(a\in E\cap D(L)\).
* The two closed orthogonal graphs on \(K\), when densely defined as below, are
  \[
    A_{\min}=\overline{A_0},\quad A_0=QL|_{D_0},\quad D_0=K\cap D(L),
    \qquad A_{\max}=\overline{QL}|_K .                                  \tag{3}
  \]
  Here the last domain is \(K\cap D(\overline{QL})\). On \(H\) these are the restrictions to \(K\) of \(\overline{QLQ}\) and \((\overline{QL})Q\), respectively, with zero summand on \(E\). In (3) suppose \(D_0\) dense in \(K\) and \(QL\) closable. No such conditions are required for our replacement evolution.

When \(A\) is a closed densely defined operator on \(K\), we use the full adjoint-test weak equation, with forcing \(f\in L^2(0,T;K)\) and initial \(g\in K\):
\[
 \int_0^T\langle -v'-A^*v,w\rangle\,dt
     =\langle v(0),g\rangle+\int_0^T\langle v,f\rangle\,dt,
 \qquad
 v\in H^1(0,T;K)\cap L^2(0,T;D(A^*)),\quad v(T)=0 .
 \tag{4}
\]
The domain of \(A^*\) has its graph norm. The two graph choices in (3) can give different tests. No weak solution for one graph is thereby asserted to solve the other graph or the original integrated equation.

### Results and route

Sections 2–3 identify the criterion for all-data solvability of the original domain equation and the setting where a smooth genuine conditional projection has unique canonical orthogonal dynamics. Section 4 gives the well-posed feedback evolution, the exact causal equation on observed histories, and necessary and sufficient conditions for the unmodified Dyson identity at a specified residual. Section 5 computes the graphs and fluxes on two compact Gibbs examples. They distinguish failure of generation from failure of a formula even for a unique, graph-smooth orbit.

Section 6 takes the history equation to finite-dimensional resolved response, separates persistent and decaying memory, and gives a sharp criterion for convergence of a cutoff in all-time operator norm. Section 7 treats genuine finite labels and a different question: positive modeling of the stationary conditional two-time response. Approximation is then possible even when exact pole preservation or ordinary detailed balance is impossible. Appendix A gives a smooth scalar **Mori** readout with an arbitrary prescribed finite symmetric set of persistent frequencies; this is not the same construction as the discontinuous **conditional** cells in §7.5. Appendix B gives exact finite checks for the sheet and positive-model data and specifies why the functional-analytic conclusions do not follow from simulation.

## 2. When every datum works with the original domain

**Theorem 1 (raw domains and admissibility).** For all \(x\in K\), (1) is solvable on any fixed \([0,T]\), \(T>0\), if and only if
\[
           (\lambda-A_0)D_0=K\quad\text{for some real }\lambda>\omega.    \tag{R.1}
\]
In this case \(A_0\) itself is a closed generator on \(K\), with semigroup \(S(t)\) of bound \(e^{\omega t}\). For all \(x\in H\) the criterion is (R.1) and \(P D(L)=E\). Whenever (1) has a solution it is unique.

Suppose \(PL\) closable. For (2) on all \(K\), or on all \(H\), respectively, take the corresponding criterion just given and add
\[
           \int_0^T\|PL S(t)y\|\,dt\le C_T\|y\|\quad(y\in D_0).          \tag{R.2}
\]
This is finite-time \(L^1\)-admissibility [Weiss]. For single data (2) implies (1) and is unique when it exists.

**Proof.** For two solutions to (1) the primitive of their difference is \(K\)-valued, in \(D_0\), and solves \(Z'=A_0Z\) with zero initial data. The bound \(\Re\langle y,A_0 y\rangle\le\omega\|y\|^2\) gives uniqueness. For \(x\in K\), write \(W=Jw\). The function \(t\mapsto W(t+h)-W(t)\) solves the same homogeneous equation with initial value \(W(h)\). Dividing the energy estimate by \(h\) in norm and taking \(h\downarrow0\) gives \(\|w(t)\|\le e^{\omega t}\|x\|\), by continuity also at \(T\). For all-data existence on \(K\), the maps \(S(t)x=w(t)\) therefore form a strongly continuous local semigroup: subtract (1) at two times to verify the restart property.

It is important not to assume closedness of \(A_0\). Put \(B(t)=LJS(t):K\to H\). Each is bounded by the closed graph theorem, since \(JS(t)\) is bounded into \(H\) and has range in \(D(L)\). The sets \(\{t:\|B(t)\|\le n\}\) are closed: for each fixed input, bounded images admit weakly convergent subsequences and the graph of \(L\) is weakly closed. By Baire some such set contains \([a,b]\), \(a<b\). Now \(B(h)=B(a+h)-B(a)S(h)\) gives a uniform bound for \(0\le h\le b-a\). Fix \(0<d\le b-a\). Then
\[
 Yx=\int_0^d e^{-\lambda t}S(t)x\,dt
    =e^{-\lambda d}JS(d)x+\lambda\int_0^d e^{-\lambda t}JS(t)x\,dt
\]
lies in \(D_0\). Indeed, Riemann sums for the last integral have bounded \(L\)-images and weak graph closedness applies again. Their \(QL\)-images converge by (1). Consequently \((\lambda-A_0)Y=I-e^{-\lambda d}S(d)\), an identity with invertible right-hand side for \(\lambda>\omega\). This proves (R.1). Conversely (R.1) and dissipativity after shifting give a closed densely defined generator by Lumer–Phillips. Explicitly, the inverse has bound \(1/(\lambda-\omega)\), hence the graph is closed; a vector in \(D_0^\perp\) written as \((\lambda-A_0)y\) forces \(y=0\), proving density. The semigroup primitive gives (1).

For \(x\in H\), (1) forces \(PJw(t)=tPx\), whence the additional necessary range condition. When it holds choose a bounded lift \(D:E\to D(L)\) in the graph norm with \(PD=I_E\) (restrict to the orthogonal complement of the kernel in that graph space). Put \(b=DPx\). Then
\[
           w(t)=b+S(t)(x-b)+JS(t)QLb                                  \tag{R.3}
\]
solves (1), by direct integration, using \(JS(t)y\in D_0\) and \(A_0JS(t)y=S(t)y-y\).

For (2), the standard integrated semigroup identity gives \(Jw\in D(L)\) and \(LJw=w-x+Jh\). This follows also by integrating the semigroup primitive for each forcing vector and applying Fubini in the graph norm. Since the pair \((w,h)\) is integrable in the closed graph of \(\overline{PL}\), \(PLJw=Jh\). Thus (1) holds and \(Pw=Px\), even if the latter was not imposed. With all \(K\) data, the linear map \(x\mapsto h\) into \(L^1\) is closed: \(w=S(\cdot)x\) depends continuously on \(x\), and convergent outputs have an a.e. convergent subsequence. This proves (R.2). Conversely \(D_0\) with its \(A_0\)-graph norm embeds continuously in \(D(L)\) by closedness of \(L\). Hence for \(y\in D_0\), \(S(t)y\) is continuously \(D(L)\)-valued, and ordinary variation of constants gives (2). Estimate (R.2), density, and graph closedness using a.e. subsequences extend (2) to \(K\). The additional terms \(b+JS(t)QLb\) in (R.3) are continuously \(D(L)\)-valued and solve the original classical orthogonal equation with initial value \(b\), so the same argument gives the all-\(H\) assertion. \(\square\)

Criterion (R.1) refers to the **raw** range, not its closure. Even (R.1) need not imply (R.2). For example take \(L=\operatorname{diag}(1,2)\partial_x\) on the circle with two equally weighted sheets and \(P\) their average. The raw \(K\)-generator is \((3/2)\partial_x\) on periodic \(H^1\), whereas the resolved output on the difference mode has magnitude one half the derivative in the same normalization. Unit Fourier modes of increasing frequency violate (R.2).

## 3. Well-posed orthogonal dynamics for compact submersions

**Theorem 2.** Let \(M,B\) be compact smooth manifolds without boundary, let \(\pi:M\to B\) be a smooth surjective submersion, and let a smooth positive probability density \(\mu\) on \(M\) be invariant under a smooth vector field \(X\). Take \(L\) to be the generator of the Koopman group \(U(t)f=f\circ\Phi_t\) on \(L^2(M,\mu)\) and \(P=\mathbb E_\mu[\cdot\mid\pi]\). No product structure, connectedness of fibres, or symmetry of their conditional measures is assumed.

On the full Hilbert space the closures are \(A=\overline{QLQ}=(\overline{QL})Q\), with \(A\) skew-adjoint and zero on \(PH\); \(QL\) and \(PL\) are closable. Its restriction \(A_Q\) to \(QH\) has smooth core \(C^\infty(M)\cap QH\). The group \(S(t)=e^{tA_Q}\) is the unique weak evolution in (4) for arbitrary initial data and the stated \(L^2\) forcing. The same uniqueness holds for smooth \(QH\)-valued tests only. On each integer Sobolev space \(H^r\cap QH\), \(r\ge0\), the group is strongly continuous and bounded on compact time intervals. For \(g\in H^1\cap QH\), \(S(\cdot)g\) solves (2) with the actual \(PL\) output on \(D(L)\). For \(a\in H^2\cap PH\) this yields
\[
  \frac{d}{dt}U(t)a=U(t)PLa+S(t)QLa+
                   \int_0^t U(t-s)PLS(s)QLa\,ds .
 \tag{S.1}
\]
No all-\(L^2\) assertion about that Bochner integral is made.

### 3.1. Conditional expectation and adapted horizontal derivatives

Use any smooth reference metric to define the integer Sobolev spaces \(H^r\) on M; its volume and \(\mu\) are equivalent with all coefficients smooth and positive. Set \(\nu=\pi_{\#}\mu\). On a sufficiently small coordinate ball in the base the submersion is a smooth product with the fiber over its center: choose a smooth horizontal complement to \(\ker d\pi\), and lift the straight radial path from the center to each point of the ball. Compactness gives the lifts throughout these paths, reversing the paths gives the smooth inverse, and smooth dependence follows from the lift ordinary differential equation. In these coordinates there is a smooth positive density \(\rho(b,z)\) with \(\mu=\rho(b,z)\,db\,dz\). This notation means a density in local charts of the compact fiber, or one fixed positive reference density on the fiber and a smooth multiplier. A finite partition in the fiber suffices; no global choice of a fiber or its orientation is used. The base density is the integral of \(\rho\), smooth and strictly positive; in the chart
\[
(Pf)(b,z)=\frac{\int f(b,\zeta)\rho(b,\zeta)\,d\zeta}
                 {\int \rho(b,\zeta)\,d\zeta}.
\]
For each integer \(r\ge0\), differentiation only in b under the integral, the product rule and Cauchy–Schwarz on the compact fibers give the local \(H^r\) bound for P, with a uniform constant on the smaller base chart. Derivatives in the fiber of the resulting lifted function vanish in this chart; a finite localization gives \(\|Pf\|_{H^r}\le C_r\|f\|_{H^r}\) on M. Thus P and Q map smooth functions to smooth functions. Their boundedness on negative integer orders follows by H-duality relative to \(\mu\).

If Y is any smooth projectable vector field with base field bar Y, define
\[
c_Y=\operatorname{div}_{\mu}Y-(\operatorname{div}_{\nu}\bar Y)\circ\pi.
\]
On smooth functions,
\[
[Y,P]f=P(c_Y f).                                                                            \tag{S.2}
\]
Indeed, pair \(Y(Pf)-P(Yf)\) with a base test function lifted by \(\pi\). Integrate the first term by parts in \(\nu\) and the second in \(\mu\); the terms in \(\bar Y\) applied to the test cancel and the difference of divergences gives (S.2). Both terms of the difference are resolved, so these tests identify it. Formula (S.2) is order zero in every integer Sobolev space. Neither a product \(\mu\) nor a conditional density independent of b was used.

Choose finitely many smooth projectable fields \(Y_j\) whose base fields jointly span \(TB\) at each point, formed by a finite chart partition and horizontal lifts in any fixed smooth connection. Choose finitely many smooth vertical fields \(V_k\) spanning \(\ker d\pi\), by local frames and cutoffs. The combined fields span \(TM\) everywhere. On smooth functions put
\[
D_j=P Y_j P+QY_j Q=Y_j-(Q-P)[Y_j,P].
\]
Hence \(C_j=D_j-Y_j\) and its H-adjoint on smooth functions are order zero on all integer Sobolev levels; for the adjoint this follows by duality on the negative levels (or by the explicit formula). \(D_j\) and \(D_j^*\) commute with P. Also \(V_kP=0\), so \(V_k^*V_k P=0=P V_k^*V_k\) on smooth functions, the latter by taking adjoints.

### 3.2. A positive self-adjoint reference operator commuting exactly with P

Define on \(C^\infty(M)\)
\[
N_0=1+\sum_jY_j^*Y_j+\sum_kV_k^*V_k,\qquad
N=1+\sum_jD_j^*D_j+\sum_kV_k^*V_k.
\]
The principal symbol of \(N_0\) is strictly positive in every nonzero cotangent direction, uniformly by compactness. The standard elliptic realization of \(N_0\) is self-adjoint with domain \(H^2(M)\) and smooth core. The difference \(B_N=N-N_0\) is symmetric there and, by expanding the \(D_j\) terms, bounded \(H^{s+1}\to H^s\) at every integer s. In particular \(\|B_Nu\|_2\le C\|u\|_{H^1}\le\varepsilon\|N_0u\|_2+C_\varepsilon\|u\|_2\), by elliptic interpolation. Kato–Rellich gives N self-adjoint on \(H^2\) with smooth core. Its defining sum of squares shows \(N\ge1\). The form identity and comparison of \(D_j\) with \(Y_j\) give
\[
\|N^{1/2}u\|_2^2
=\|u\|_2^2+\sum_j\|D_ju\|_2^2+\sum_k\|V_ku\|_2^2
\asymp\|u\|_{H^1}^2                                                                         \tag{S.3}
\]
on smooth functions, and with form domain \(H^1\) by completion. For the lower comparison use \(Y_j=D_j-C_j\) and the boundedness of \(C_j\) on H; the upper comparison is immediate.

P maps \(H^2\) to itself. The smooth commutation established in §3.1 thus extends in the \(H^2\) graph to \(PN=NP\). It implies commutation with the resolvent and spectral projections of N. Thus N restricts to a self-adjoint \(N_Q\ge1\) on \(QH\), with domain \(H^2\cap QH\) and core \(\mathscr D=C^\infty(M)\cap QH=QC^\infty(M)\) by projecting smooth \(H^2\) approximants.

We will use two additional elementary elliptic facts. For all integers \(s\ge0\), the elliptic estimate for \(N_0\) and interpolation of the order-one term give
\[
\|u\|_{H^{s+2}}\le C_s(\|Nu\|_{H^s}+\|u\|_2).
\]
If \(u\in H^2\) and \(Nu\in H^s\), the same regularity follows from \(N_0u=Nu-B_Nu\): start at \(H^2\) and gain one derivative at a time up to \(H^{s+2}\). In particular \(N^{-1}:H^s\to H^{s+2}\) is bounded, \(D(N^k)=H^{2k}\) with equivalent \(\|N^ku\|_2\) norm for each positive integer k, and the inverse is compact on H. Each eigenspace of N consists of smooth functions, by this bootstrap on the eigenvalue equation.

### 3.3. Nelson estimate and equality of the two graph closures

The smooth \(\mu\)-preserving flow is complete. Its pullback \(U(t)\) is unitary and strongly continuous, as first seen on smooth functions by compactness and then by density. L is its skew-adjoint generator; \(H^1\subset D(L)\) and \(L=X\cdot\nabla\) there, by approximation by smooth functions and closedness. The adjoint identities
\[
(QL)^*=-LQ,\qquad (PL)^*=-LP
\]
follow by testing the definition of an adjoint with D(L), because P,Q are bounded and self-adjoint. The right hand domains contain smooth functions by §3.1. Consequently QL and PL are closable, and QLQ is densely defined and closable as a restriction of the closed (\(\overline{QL}\))Q.

On \(\mathscr D\subset QH\) let \(A_{\infty}u=QLu\). It is skew symmetric and maps \(\mathscr D\) into itself. Because \(N_Q\ge1\) and by (S.3), \(\|iA_{\infty}u\|_2\le C\|N_Qu\|_2\). Further, \(Nu\in QH\), so the form commutator of \(iA_{\infty}\) with \(N_Q\) in absolute value is
\[
2|\Re(Nu,A_{\infty}u)|=2|\Re(Nu,Lu)|
\le |\langle u,[N_0,L]u\rangle|+2|(B_Nu,Lu)|
\le C\|u\|_{H^1}^2.
\]
Here the inner product is linear in its second entry; \([N_0,L]\) has differential order at most two since the scalar principal symbols commute, so the first term uses the \(H^1,H^{-1}\) duality. The second uses \(B_N,L:H^1\to L^2\). These are precisely the hypotheses of Nelson's operator commutator theorem [RS, Theorem X.37] on the \(N_Q\)-core \(\mathscr D\). Therefore \(A_Q=\overline{A_{\infty}}\) in \(QH\) is skew-adjoint.

For completeness the two closures in Theorem 2 need not coincide by definition. On the full space \((\overline{QL})Q\) is closed, since \(Q\) is bounded on the right. In the notation (3) this gives \(A_Q\subset A_{\min}\subset A_{\max}\) on \(K=QH\). For \(u\in D(A_{\max})\), test \(\overline{QL}u\) against \(\phi\in\mathscr D\) and use \((QL)^*\phi=-L\phi\). As \(u\in QH\), its pairing with \(L\phi\) equals that with \(A_{\infty}\phi\). This gives
\[
A_{\max}\subset -A_{\infty}^*=A_Q.
\]
The full-space operators have domains split under \(P,Q\) and act as zero on all of \(PH\). They therefore equal \(0_{PH}\oplus A_Q\), proving the assertion about skew adjointness and cores. The group on \(QH\) in the theorem is \(S(t)=e^{tA_Q}\).

### 3.4. Sobolev propagation and the weak formulation

Fix a positive integer k, and let \(F_n\) be the spectral projection of \(N_Q\) onto its eigenvalues at most n. For \(g\in H^{2k}\cap QH\), solve
\[
w_n'=F_n A_{\infty} w_n,\qquad w_n(0)=F_ng,\qquad w_n(t)\in\operatorname{ran}F_n.
\]
The ordinary finite-dimensional equation is global and preserves the \(L^2\) norm, because its compression is skew symmetric. Its solutions are spatially smooth. For integer \(m\ge1\), the telescoping expansion of \(N^m-N_0^m\) shows it is bounded \(H^s\to H^{s-(2m-1)}\) at all integer s; every term contains one factor \(B_N\) and otherwise ordinary order-two factors. Since \([N_0^{m},L]\) is differential of order at most 2m, for smooth u
\[
|2\Re(N^m u,Lu)|\le C_m\|u\|_{H^m}^2.
\]
The difference term pairs \(H^{1-m}\) with \(H^{m-1}\); the differential commutator pairs \(H^{-m}\) with \(H^m\). Taking \(m=2k\) and commuting \(F_n,Q\) through the reference powers when differentiating, we obtain
\[
\left|\frac{d}{dt}\|N^k w_n(t)\|_2^2\right|
=|2\Re(N^{2k}w_n(t),Lw_n(t))|
\le C_k'\|N^kw_n(t)\|_2^2.                                                                 \tag{S.4}
\]
This gives a uniform bound in \(L^\infty([-T,T];H^{2k})\) for every T.

Here is the convergence argument, including identification with the graph-closed generator. The time derivatives are uniformly bounded in \(L^2\) since \(\|F_n A_{\infty}w_n\|_2\le C\|w_n\|_{H^1}\). Rellich and the equicontinuity give a subsequence converging in \(C([-T,T];H)\). Its limit w has the \(H^{2k}\) bound by weak lower semicontinuity at each time. The distribution time derivative is in \(L^\infty([-T,T];H)\), by the same uniform derivative bound. For a test \(\phi\in\mathscr D\), finite-dimensional skew symmetry writes the equation paired against \(\phi\) as pairing \(w_n\) against \(-A_{\infty} F_n\phi\); \(F_n\phi\to\phi\) in \(H^2\), so it passes to the limit. Since \(w(t)\in H^{2k}\cap QH\subset D(A_Q)\), the resulting distribution equation is \(w'=A_Qw\). The operator applied to w is strongly measurable, for example because interpolation of the uniform \(H^2\) bound with \(L^2\) continuity makes w continuous in \(H^1\). The strong equation has the unique solution \(w=S(t)g\), as follows from the group variation-of-constants formula or skew energy on the difference. The bounds from (S.4) thus hold for \(S(t)\) on \(H^{2k}\cap QH\).

For odd orders, interpolate the full operators \(S(t)Q\) between neighboring even-order Sobolev spaces; Q is bounded on all these spaces. This gives local-in-time operator bounds on each \(H^r\cap QH\). For smooth g, interpolation of \(L^2\) strong continuity with arbitrarily high bounds yields time continuity in every \(H^r\). Then density of \(\mathscr D\) in \(H^r\cap QH\) and the local bounds give strong continuity there for every g. For a smooth initial function, the orbit is smooth in both variables: the equation and the boundedness \(A_{\infty}:H^{r+1}\to H^r\) imply the time derivatives inductively at every Sobolev order.

With \(f\in L^2(0,T;QH),\ g\in QH\) the group solution is \(w(t)=S(t)g+\int_0^t S(t-s)f(s)\,ds\). It obeys the adjoint-domain weak formulation (4) [W, (7)]: spectral truncation by \(1_{[-n,n]}(iA_Q)\) first gives the identity for bounded-generator solutions, and convergence in \(C([0,T];H)\), followed by integration against the square-integrable adjoint-domain tests, gives it for w. If two solutions differ by h with zero data, for \(\psi\) a finite sum of smooth time functions times vectors in \(D(A_Q^*)\), put
\[
v(t)=\int_t^T S(s-t)^*\psi(s)\,ds.
\]
Then \(v(T)=0\), \(v\) is an admissible adjoint-domain test, and \(-v'-A_Q^*v=\psi\). The equality \((h,\psi)_{L^2_tH}=0\) and density force h=0. Choosing only spatially smooth vectors for \(\psi\) still gives dense tests, and the preceding Sobolev propagation then makes v smooth spatially and temporally. This also gives uniqueness under the smooth test convention, not just under the full adjoint domain.

### 3.5. Exact Dyson–Duhamel identity

Take \(g\in H^1\cap QH\). Its orbit \(S(s)g\) stays in \(H^1\) continuously, and \(A_Q S(s)g=QLS(s)g\) there. In particular \(S(s)g\) is in the domain of L and of the closed true PL, whose values on it are continuous in H. For a fixed t, differentiation in H yields
\[
\frac{d}{ds}\big[U(t-s)S(s)g\big]
=U(t-s)(A_Q-L)S(s)g=-U(t-s)PLS(s)g .
\]
The product derivative follows by splitting the difference quotient; the moving vector is differentiable in H since \(g\in D(A_Q)\), and the fixed vector in the U term belongs to \(D(L)\). Both terms on the right are continuous by \(H^1\) propagation. Integration proves (2) for these residuals. For resolved \(a\in H^2\cap PH\), \(QLa\in H^1\cap QH\) and \(\frac d{dt}U(t)a=U(t)PLa+U(t)QLa\). Substituting that Dyson identity proves (S.1). In particular the unknown unresolved trajectory in this exact identity was constructed and was not assumed.

## 4. The exact causal history and the Dyson criterion

For this section normalize to \(\omega=0\). In general apply the construction to \(L-\omega I\) and multiply the recovered trajectory by \(e^{\omega t}\). For (2) on \(K\), \(Pw=0\) was proved above; multiplying \(w,h\) by \(e^{-\omega t}\) gives precisely (2) for the shifted system, since \(\overline{P(L-\omega I)}=\overline{PL}-\omega P\). Also \(Q(L-\omega I)a=QLa\) for \(a\in E\). This normalization is not used to infer a raw domain assertion in (1).

Fix any \(\rho>0\). For \(g\in K,\ F\in L^2(0,T;E)\) seek \(q\in C([0,T];K)\), \(r\in L^2(0,T;E)\), with
\[
  X=J(q+r)\in C([0,T];D(L)),\qquad q-g+\rho Jr=L X+JF.                 \tag{H.1}
\]
The domain carries its graph norm. In classical notation \(q'=QL(q+r)\), \(\rho r=PL(q+r)+F\); **only the sum** is subjected to the original domain. This is the dissipative feedback construction of [KZ, Theorems 1.1–1.2] with the \(K,E\) splitting and scalar feedback \(1/\rho\), written in unnormalized input/output coordinates. We include the domain and time-integral argument.

### 4.1. A well-posed auxiliary evolution

**Lemma 4.1.** Equation (H.1) has a unique causal solution for every such input, and
\[
 \|q(t)\|^2+2\rho\int_0^t\|r\|^2
       \le\|g\|^2+2\Re\int_0^t\langle r,F\rangle .                     \tag{H.2}
\]
Write \(q=S_\rho(\cdot)g+C_\rho F,\ r=r_{\rho,g}+R_\rho F\), splitting zero input and zero initial data. Then \(S_\rho\) is a contraction semigroup on \(K\),
\[
 \|R_\rho\|\le 1/\rho,\quad
 \|C_\rho F\|_{C_t K}\le \|F\|_{L^2}/\sqrt{2\rho},\quad
 \|r_{\rho,g}\|_{L^2}\le \|g\|/\sqrt{2\rho}.                           \tag{H.3}
\]
These are auxiliary quantities, not the original orthogonal orbit or its \(PL\) image.

**Proof.** Define a graph \(G_\rho\) on \(K\) by
\[
   G_\rho Qv=QLv,\qquad
   v\in D(L),\quad PLv=\rho Pv.
\]
If \(Qv=0\) then \(0\ge\Re\langle v,Lv\rangle=\rho\|Pv\|^2\), proving uniqueness of the lift \(v\). For \(y=Qv\), write \(O_\rho y=Pv\); then
\(\Re\langle y,G_\rho y\rangle\le-\rho\|O_\rho y\|^2\).
The equation \((\rho-G_\rho)y=k\), \(k\in K\), is solved by \(v=(\rho-L)^{-1}k,\ y=Qv\). Thus \(G_\rho\) is a contraction generator by the same range argument as before. Its lift \(y\mapsto v\) is bounded from \(D(G_\rho)\) to \(D(L)\) in graph norms, by the last energy bound and \(Lv=G_\rho y+\rho O_\rho y\).

For \(g\in D(G_\rho)\) and \(F\in C_c^\infty(0,T;E)\), take \(d=(\rho-L)^{-1}F\) pointwise and solve
\[
 y'=G_\rho y+QLd-Qd',\qquad y(0)=g.
\]
The forcing is continuously differentiable, so this is a classical semigroup solution continuous in the graph norm. Let \(v=y+O_\rho y+d,\ q=Qv,\ r=Pv\). Now \(\rho r-PLv=F\) and \(q'=QLv\), giving (H.1). The energy inequality follows by pairing with \(q\) and using dissipativity on \(v\). Inequality (H.3) follows by Cauchy–Schwarz and completing the square. Approximate general data in \(K\times L^2\); (H.2) on differences gives convergence in \(C_t K\times L^2_t E\), and (H.1) gives convergence of \(X\) in the graph norm. For a difference with zero data, pair \(Jq\) with its derivative \(q=QLX\); since \(PLX=\rho Jr\),
\[
           \tfrac12(\|Jq\|^2)'\le-\rho\|Jr\|^2.
\]
This proves uniqueness, and also causality by restriction. \(\square\)

### 4.2. The closed observed equation

**Theorem 3 (exact observed evolution).** For every \(a\in H\), the following is a closed equation on \(E\)-valued histories, with no orthogonal generation assumption:
\[
 u=Jr_{\rho,Qa}+R_\rho(Pa+\rho u-u'),\qquad
 u\in H^1(0,T;E),\quad u(0)=0 .                                        \tag{H.4}
\]
Here \(Pa\) denotes a constant input. There is exactly one solution. It equals \(J(PU(\cdot)a)\), so in fact it is \(C^1\) and its derivative recovers the observed trajectory everywhere. For \(a\in E\) the source \(Jr_{\rho,Qa}\) vanishes. The same causal \(R_\rho\) works for every initial value. It can be formed from (H.1) independently of the unknown observed trajectory, without \(PU(t)P\) as input.

**Proof.** For \(F=Pa+\rho u-u'\), put \(q=J(S_\rho(\cdot)Qa)+C_\rho F\). Integrate the zero-input instance of (H.1) once and add the zero-initial one. If (H.4) holds, the result is
\[
     q-tQa+\rho Ju=LJ(q+u)+JF,\quad\text{hence}\quad
     q+u=LJ(q+u)+t a .
\]
The last integrated equation has unique solution \(q+u=JU(\cdot)a\): its primitive solves an ordinary classical Cauchy equation with forcing \(ta\). Conversely set \(q=JQU(\cdot)a,\ u=JPU(\cdot)a\). They satisfy the first equation in this proof. Subtract the integrated zero-input pair for \(Qa\); uniqueness for (H.1) identifies the remainder with \((C_\rho F,R_\rho F)\). This proves existence and (H.4). \(\square\)

There is also an exact **full** integrated identity. For \(a\in E\cap D(L)\), let \(g=QLa,\ q=S_\rho(\cdot)g,\ r=r_{\rho,g}\). Then
\[
 U(t)a=a+JU(t)PLa+J(q+r)(t)+\big[U*(\rho Jr-r)\big](t).              \tag{H.5}
\]
In \(JU(t)b\) we mean \(\int_0^t U(s)b\,ds\). Indeed \(X=J(q+r)\) has \(X'=LX+g-\rho Jr+r\) a.e. by (H.1), so variation of constants gives \(JU(t)g=X(t)+[U*(\rho Jr-r)](t)\). This application on an absolutely continuous \(H\)-path continuous into \(D(L)\) follows, for example, by applying the bounded smoothing \(n(n-L)^{-1}\), integrating the product with \(U(t-s)\), and passing to the limit. All terms in (H.5) are ordinary \(H\)-valued terms. Unlike (H.4), (H.5) reconstructs a full observable, not just its conditional expectation; it is not a claim of computational savings.

### 4.3. Resolvents and the exact single-datum test

Put \(\mathcal E=L^2(0,T;E)\). The family \(R_\rho\) satisfies
\[
 R_\alpha-R_\rho=(\rho-\alpha)R_\alpha R_\rho,\quad
 r_{\alpha,g}-r_{\rho,g}=(\rho-\alpha)R_\alpha r_{\rho,g},\quad
 \rho R_\rho\longrightarrow I\ \text{strongly on }\mathcal E .          \tag{H.6}
\]
Indeed reinterpreting a solution of (H.1) at \(\rho\) as a solution at \(\alpha\) changes \(F\) to \(F+(\alpha-\rho)r\). For the last claim use input \(F=\rho f,\ g=0\). By (H.3), \(\|r\|_{\mathcal E}\le\|f\|_{\mathcal E}\) and \(\|q\|_\infty\le\sqrt{\rho/2}\|f\|_{\mathcal E}\). Thus
\[
 J(r-f)=[LJ(q+r)-q]/\rho
\]
paired against any fixed \(v\in D(L^*)\) tends to zero uniformly in time by moving \(L\) onto \(v\). Step functions and density give weak convergence \(r\rightharpoonup f\); the norm bound gives strong convergence. Also \(R_\rho\) is injective by (H.2) and (H.1), and commutes with \(J\) by integration of (H.1) with zero initial data. The resolvent identity makes all its ranges equal, hence dense by (H.6).

In particular the reduced memory and drift together can be written as the single closed densely defined accretive operator
\[
              \mathcal M=R_\rho^{-1}-\rho I\quad\text{on }\mathcal E .
\]
It is independent of \(\rho\) by (H.6), accretive by (H.2), and maximal by its range property. For \(a\in E\), (H.4) reads \(u'+\mathcal M u=a,\ u(0)=0\). This is an operator on **time histories**, not a claimed instantaneous generator on \(E\). Causality of its graph follows by restriction and injectivity of \(R_\rho\) on each shorter interval.

**Theorem 4.** Assume \(PL\) closable. Fix \(g\in K\). Solve only (H.1) with zero input, and put
\[
                        H_\rho=\rho J r_{\rho,g}.
\]
The following statements are equivalent:

1. Equation (2) holds with \(x=g\).
2. For one \(\alpha>0\), \(Jr_{\alpha,g}=R_\alpha H_0\) for an \(H_0\in W^{1,1}(0,T;E)\) with \(H_0(0)=0\).
3. \(H_\rho\) converges strongly in \(\mathcal E\) as \(\rho\to\infty\) and its limit has an absolutely continuous representative vanishing at zero.

Whenever a sequence \(\rho_n\to\infty\) gives bounded \(H_{\rho_n}\), the strong limit in 3 already exists, though its regularity still has to be checked. In the equivalent cases it is \(H_0=Jh\). For the stronger requirement \(h\in L^2\), the criterion is just boundedness of \(\rho r_{\rho,g}\) in \(\mathcal E\) along some sequence tending to infinity; the full family then converges strongly to \(h\).

**Proof.** If (2) holds, \(w\) takes values in \(K\) by Theorem 1, and \(W=Jw\) satisfies \(LW=w-g+H_0\) with \(H_0=Jh\). Thus
\[
                  W-tg=LJW-JH_0.                                      \tag{H.7}
\]
Conversely, \(Jr_{\alpha,g}=R_\alpha H_0\) means that the sum of the once-integrated zero-input pair for \(g\) and the zero-initial pair with input \(-H_0\) has zero \(E\)-component. Its \(K\)-component \(W=JS_\alpha(\cdot)g-C_\alpha H_0\) solves (H.7). In the forward direction the same integration and subtraction, by uniqueness of (H.1), show that any \(K\)-valued solution of (H.7) has this representation and gives the zero-output relation.

Now suppose 2 holds, \(h=H_0'\). The unique integrated solution of (H.7) in the full space is \(W=Jw\) with \(w=U(\cdot)g-U*h\), by the semigroup primitive identity. Hence \(w\in C_t K\) and \(W\in C_t D(L)\) with \(PLW=H_0\). At almost every \(t\), difference quotients of the graph pair \((W,PLW)\) converge in \(H\times E\) to \((w(t),h(t))\). This proves (2) with the **actual closure**, not a substitute output. This establishes 1 iff 2.

By (H.6), the range equality in 2 at one parameter implies \(Jr_{\rho,g}=R_\rho H_0\) at all parameters: apply \(I+(\alpha-\rho)R_\rho\) to both sides. Thus \(H_\rho\to H_0\) strongly. Conversely, any bounded sequence as stated has a weakly convergent subsequence with limit \(H_0\). Passing weakly in
\[
             Jr_{\alpha,g}=H_\rho/\rho+(1-\alpha/\rho)R_\alpha H_\rho
\]
gives the same range equality. This also proves automatic strong convergence by the preceding argument, which does not use regularity of \(H_0\). With the stated absolute continuity and initial value this gives 2. Repeating the bounded-sequence argument **without** \(J\) gives \(r_{\rho,g}=R_\rho h\) for some \(h\in\mathcal E\), hence 2 by integrating. Conversely for \(H_0=Jh,\ h\in\mathcal E\), commutation with \(J\) and injectivity of \(J\) give \(r_{\rho,g}=R_\rho h\). This proves the last claim. \(\square\)

One also has the primitive recovery estimate
\[
     \|JS_\rho(\cdot)g-Jw\|_{C_t K}\le \|Jh\|_{\mathcal E}/\sqrt{2\rho}
\]
by (H.3) and (H.7). It even implies \(S_\rho(\cdot)g\to w\) uniformly in \(K\) on \([0,T]\): for \(t\le T-\epsilon\), replace the orbit by its forward average of length \(\epsilon\). The error is at most \(\|g-\epsilon^{-1}JS_\rho(\epsilon)g\|\) by contractivity. First let \(\rho\to\infty\), then \(\epsilon\downarrow0\), using continuity of \(w\). On the final strip compare to the value at \(T-\epsilon\) by the semigroup bound and the already established convergence near zero. No universal convergence to an orthogonal orbit is being assumed when the test fails.

### 4.4. The singular force detected by history limits

**Corollary (ordinary or singular force).** Suppose \(A_{\min}\) generates on \(K\), still in the contractive normalization. Write \(S(t)\) for its semigroup and \(w=S(\cdot)g\). With \(H_{-1}=D(L^*)'\) (pivot dual using \(H\)) and \(L_{-1}:H\to H_{-1}\) defined by testing against \(L^*\), one has
\[
  S_\rho(\cdot)g\longrightarrow w\text{ in }C_t K,\qquad
  \rho Jr_{\rho,g}\longrightarrow
     F_g:=L_{-1}Jw-w+g\text{ in }C_t H_{-1}.                            \tag{H.8}
\]
Thus \(\rho r_{\rho,g}\to L_{-1}w-\partial_t w\) in time distributions on the open interval. The raw equation (1) holds precisely when \(F_g(t)\in H\) **at every time**. With \(PL\) closable, (2) holds precisely when \(F_g\in W^{1,1}(0,T;H)\), with equality of the continuous representatives in \(H_{-1}\). The derivative of \(F_g\) is then the ordinary output.

To prove convergence, \(A_{\min}\) generates contractions by dissipativity. Fix \(\lambda>0,\ y\in D_0\), and let \(v\) be the lift in Lemma 4.1 of \((\lambda-G_\rho)^{-1}(\lambda-A_0)y\). Then
\[
   (\lambda Q+\rho P-L)(v-y)=PLy .
\]
Pairing with \(v-y\) gives \(\lambda\|Qv-y\|^2+\rho\|Pv\|^2\le\|Pv\|\|PLy\|\). Since \((\lambda-A_0)D_0\) is dense, the resolvents converge strongly on \(K\); the Trotter–Kato theorem [EN] gives the first limit. The second follows directly from (H.1), (H.3), and boundedness of \(L_{-1}\). Now \(L_{-1}v\in H\) iff \(v\in D(L)\) by double adjointness. Any solution of (1) is the closed semigroup orbit. Conversely if \(F_g(t)\in H\) everywhere, \(Jw(t)\in D_0\) and \(A_0Jw=A_{\min}Jw=w-g\), giving (1) and \(PLJw=F_g\). The additional absolute continuity with \(F_g(0)=0\) gives (2) by the difference quotients of Theorem 4 and the integrated semigroup identity. Necessity follows from \(F_g=Jh\).

The second condition cannot be reduced to continuity in \(H\). In the two-sheet example after Theorem 1, for a difference-mode \(g\in L^2\setminus H^1\), \(F_g\) in average-mode coordinates is a nonzero constant times the translate difference \(w-g\). It is continuous but not absolutely continuous: a norm derivative at even one interior time would give a derivative of the translation orbit at zero, contradicting \(g\notin H^1\). Here \(H_\rho\) does converge in \(\mathcal E\): \(W=Jw\) satisfies (H.7) with \(H_0=F_g\), which suffices for the range identity and strong convergence without differentiating \(H_0\).

### 4.5. The Laplace symbol of the exact history

For the Laplace representation of the zero-initial history, suppose \(E\) is finite dimensional and the input \(F\) is compactly supported on the half-line. Lemma 4.1 gives a bounded \(q\) and square-integrable \(r\) on the half-line by compatibility on finite intervals. Equation (H.1) then bounds \(J(q+r)\) in the graph norm of \(L\) by a polynomial in time. Its Laplace integral belongs to \(D(L)\) by graph closedness. At \(\operatorname{Re}z>0\), set
\[
     G(z)=P(z-L)^{-1}|_E,\qquad
     M(z)=G(z)^{-1}-zI_E,\qquad
     \mathcal R_\rho(z)=(\rho I_E+M(z))^{-1}.
 \tag{H.9}
\]
The transformed equation gives \((zQ+\rho P-L)\widehat v=\widehat F\) with \(\widehat v\) the transform of \(q+r\), so \(\widehat r=G(z)(\widehat F+(z-\rho)\widehat r)=\mathcal R_\rho(z)\widehat F\). To check invertibility, for \(v=(z-L)^{-1}a\), \(a\in E\), dissipativity gives
\[
     \operatorname{Re}\langle a,G(z)a\rangle\ge
     (\operatorname{Re}z)\|v\|^2
      \ge(\operatorname{Re}z)\|G(z)a\|^2 .
 \tag{H.10}
\]
The first lower bound is strictly positive for \(a\ne0\). Finite dimension and substitution of \(G(z)^{-1}a\) show that \(G(z)\) is invertible and \(M(z)\) is accretive, hence \(\|\mathcal R_\rho(z)\|\le 1/\rho\). This representation is of the exact history, not an identification of \(PL\) on any enlarged domain.

## 5. Two genuine Hamiltonian failures, distinguished by their graphs

The following examples use the original skew-adjoint Koopman generator of a smooth compact Hamiltonian system with a strictly positive smooth Gibbs law. The conditional projection is derived from the actual observation. In the first example neither of the orthogonal graphs generates. In the second both graphs generate the same unitary group; the ordinary equations fail because the microscopic output misses a flux.

### 5.1. Rank change: no canonical orthogonal generator

For every \(T>0\) the same smooth variable-rank observation below admits a smooth resolved \(z\) with nonzero smooth residual \(g=QLz\) such that \(A_{\max}\) has different equal-norm strong solutions and \(A_{\min}\) has no weak solution in (4). The ordinary Dyson equation (2) has no solution for that datum, even though the true graph-closed output is bounded throughout the particular orthogonal sector. By §2 the raw and Dyson statements are about the specified original domains.

#### Observation and conditional expectation

Use the standard product symplectic torus \(M=\mathbb T^4\), with angular coordinates \((x,p,y,\eta)\) of period \(2\pi\) and symplectic form \(dx\wedge dp+dy\wedge d\eta\). Choose
\[
\mathcal H(p,\eta)=-\cos p-\cos\eta,\qquad
d\mu=\frac{dx\,dy}{(2\pi)^2}\,d\nu(p)d\nu(\eta),\qquad
d\nu(\xi)=Z^{-1} e^{\cos \xi}\,d\xi .
\]
With \(\dot x=\partial_p\mathcal H\), the Hamiltonian flow is
\[
(x,p,y,\eta)\longmapsto (x+t v(p),p,y+t u(\eta),\eta),\quad
v(p)=\sin p,\quad u(\eta)=\sin\eta.
\]
It is smooth, complete and preserves \(\mu\). Its unitary pullback has generator \(L=v(p)\partial_x+u(\eta)\partial_y\) on smooth functions.

Choose a proper open arc \(I=(a,b)\) in the x-circle, of length \(\ell\in(0,2\pi)\); use a fixed lift \((a,b)\) to the line. A smooth nonnegative periodic h may vanish exactly on the closed arc \(\bar I\) and be strictly positive on its complement: on the complementary arc take the standard smooth bump flat at both endpoints. The smooth observation into \(\mathbb T^3\times\mathbb C\) is
\[
\pi(x,p,y,\eta)=(x,p,y,h(x)e^{i\eta}).
\]
Off \(\bar I\) the fourth reading determines the hidden angle. In I it reveals nothing about that angle. The product Gibbs law and this explicit readout identify the actual conditional expectation a.e.:
\[
Pf=\begin{cases} E_0 f,&x\in I,\\ f,&x\notin\bar I,\end{cases}\quad
Qf=\boldsymbol1_I Q_0 f,\qquad E_0 f=\int f\,d\nu(\eta),\quad Q_0=1-E_0.                     \tag{V.1}
\]
Endpoints are null. For example, (V.1) can be checked directly by moving the weighted \(\eta\) average through any bounded measurable test of \(\pi\) on I, and noting \(f\) itself is measurable in the readout off \(\bar I\). The map has rank three in I and rank four off \(\bar I\); it is everywhere smooth. The resolved space includes all \(L^2\) functions of x alone, so is infinite-dimensional.

Smooth functions supported in x a positive distance away from the two endpoints are dense in H. Both their P and Q images are smooth by (V.1). Thus LQ and LP have dense domains, as do QLQ and QL/PL. Since \(L^*=-L\), \((QL)^*=-LQ\) and \((PL)^*=-LP\), these products are closable; QLQ is contained in the closed \((\overline{QL})Q\). The products and the closures used here are with L the closed generator, not merely a formal differential expression.

#### Domains on a reducing sector

Choose a closed interval \(K_p\) of positive length in the p-circle interior to \(\{v(p)>0\}\), and \(c>0\) with \(v(p)\ge c\) on \(K_p\). Let \(\Pi\) be the orthogonal projection to y-Fourier mode \(+1\), with p restricted to \(K_p\). The y and p operations commute with U(t), P and Q. They therefore reduce L, the products, their graph closures and their adjoints (the latter because the projection is orthogonal). In particular a non-resolvent point in this sector for a closed operator is a non-resolvent point of the full operator: any full resolvent would commute with the reducing projection and restrict to a resolvent. The same argument uses \(\Pi\) restricted to QH.

Factor out \(e^{iy}\) in this sector. Define
\[
\mathcal J=L^2(K_p,d\nu_p;L^2(\mathbb T,d\nu_\eta)),\quad
\mathcal K=L^2(K_p,d\nu_p;\ker E_0),\quad
B=iQ_0 M_uQ_0\text{ on }\mathcal K.
\]
Here \(v\) also denotes multiplication by \(v(p)\), and \(M_u\) multiplication by \(u(\eta)\). The operator B is bounded skew-adjoint and commutes with v. The full sector is \(L^2(\mathbb T_x;\mathcal J)\) and its intersection with QH identifies with \(L^2(I;\mathcal K)\) extended by zero off I. On the full sector L has domain \(H^1(\mathbb T_x;\mathcal J)\) with periodic x trace, and acts as \(v\partial_x+iM_u\). To see the domain, Fourier-decompose further in x: its multipliers are \(i(nv+u)\); since \(v\ge c\) and u bounded, their square integral sum is finite precisely when the first x derivative is square integrable.

On \(L^2(I;\mathcal K)\) the two natural graph operators are exactly
\[
\begin{array}{ll}
 A_{\min}=v\partial_x+B, &D(A_{\min})=H^1_0(I;\mathcal K),\\
 A_{\max}=v\partial_x+B, &D(A_{\max})=H^1(I;\mathcal K).
\end{array}                                                                                \tag{V.2}
\]
Here \(H^1_0\) means both endpoint traces zero. Indeed, within \(QH\), the initial domain of QLQ in this sector consists of functions that extend by zero to the x-circle in \(H^1\). This is equivalent to zero traces; on the interval the displayed expression is then the result of QL. The graph is already closed because \(v^{-1}\) is bounded and B is bounded. It is not true that restricting the graph closure of QL to \(QH\) preserves these zero traces: start with any graph-approximating ambient sequence \(f_n\in D(L)\), projected into this sector, for \(w\in QH\). On I,
\[
QL f_n=v\partial_x(Q_0 f_n|_I)+iQ_0 M_u(f_n|_I).
\]
If \(f_n\to w\) in H and \(QL f_n\) converges, the bounded last term can be subtracted. This proves that \(\partial_xw\) lies in \(L^2\) on I, giving one inclusion in the second line of (V.2). Conversely, any \(w\in H^1(I;\mathcal K)\) may be extended across each endpoint by a linear ramp from its trace to zero in an exterior strip of width \(\epsilon\), extended as zero further outside. The extensions are in full periodic \(H^1\) and converge in \(L^2\) to the zero extension of w as \(\epsilon\to0\). QL sees only I, so for every approximant its value is the fixed \(v\partial_xw+Bw\) on I and zero outside. This proves the reverse inclusion. The apparent boundary conditions are thus outputs of the observation and the order of restriction/closure.

For any real \(\lambda>0\) put \(D_\lambda=v^{-1}(\lambda-B)\) on \(\mathcal K\). The equation \((\lambda-A_{\max})w=0\) has the nonzero solution \(w(x)=e^{(x-a)D_\lambda}k\) for any nonzero \(k\in\mathcal K\). For the minimum closed domain the inhomogeneous equation \((\lambda-A_{\min})w=f\) forces
\[
\int_a^b e^{-(x-a)D_\lambda}v^{-1}f(x)\,dx=0,
\]
by differentiating \(e^{-(x-a)D_\lambda}w(x)\) and using the two zero traces. This fails, for instance, for \(f(x)=v e^{(x-a)D_\lambda}k\). The first operator thus has a kernel at every real \(\lambda>0\) and the other does not have full range there. A \(C_0\) semigroup generator has a real right half-line in its resolvent, so neither operator can generate. The same conclusion holds in the full spaces by reduction, not by a choice of an extension.

#### Different weak conclusions for the same residual

Fix \(T>0\). Choose \(t_0\in(0,T)\) so small that \(t_0\sup_{K_p} v<\min(\ell,2\pi-\ell)/2\). Choose nonzero \(\kappa\in C^\infty_c(\operatorname{int}K_p)\) and \(\chi\in C^\infty_c((a+ct_0/4,a+ct_0/2))\). The observable \(z=e^{iy}\kappa(p)\chi(x)\) is resolved because it depends on the first three readings. Since \(\int u(\eta)d\nu(\eta)=0\),
\[
g=QL z=i e^{iy}\kappa(p)\chi(x)u(\eta)                                                       \tag{V.3}
\]
is nonzero, smooth, and supported strictly inside I. The \(v\chi'\) term is resolved and drops out. For a numerical-free choice take \(I=(0,1)\), \(K_p=[\pi/6,\pi/4]\), \(c=1/2\), and \(t_0=1/8\) when \(T>1/8\). Then one may put the support of \(\chi\) anywhere inside \((1/64,1/32)\), with all translations strictly crossing the required endpoint. The complex notation is only a Fourier convenience; the real part of z and conjugate mode give a real observable and real counterexample (its +1 Fourier component is half of (V.3)).

For \(\theta=0,\pi\) let \(D_\theta\) be \(v\partial_x+B\) on
\[
\{w\in H^1(I;\mathcal K):w(b)=e^{i\theta}w(a)\}.
\]
It is a skew-adjoint extension of the minimum and a restriction of the maximum in (V.2). Explicitly \(S_\theta(t)w=e^{tB}\widetilde w(x+t v,p)\), where \(\widetilde w(x+\ell,p)=e^{i\theta}\widetilde w(x,p)\) is the quasiperiodic extension along x. This is a strongly continuous unitary group: the phases have modulus one, translation by \(t v(p)\) preserves the norm in x for each p, the operator B acts fiberwise in p and commutes with that translation, and continuity follows from the dense subspace of smooth interior functions or ordinary periodic translations after the phase gauge. Its generator and domain follow by this same gauge from the periodic Fourier multipliers and the bounded B.

The initial g in (V.3) is in both domains. Their orbits are \(C^1_tL^2\) strong solutions \(w'=A_{\max}w\) in the sector, hence after embedding in QH they satisfy all tests in (4) [W, (7)] for \(A_{\max}\), by graph-domain adjointness and time integration by parts. In particular the adjoint of the maximum in this sector is \(-v\partial_x-B\) on \(H^1_0(I;\mathcal K)\); this follows by integration by parts and testing arbitrary endpoint traces, or by the bounded invertibility of v after identifying the weak derivative. It explains why the adjoint tests do not impose a boundary law on the strong solution. At \(t_0\), for p with \(\kappa(p)\ne0\), the translate by \(t_0v(p)\) of points x near b reaches the nonzero support of (V.3) after one wrap of the interval. On this set of positive x,p measure the two phases are opposite and the initial translated vector is nonzero. Since \(e^{t_0B}\) is unitary fiberwise, the two solutions differ. Both have the same norm and initial data. Smooth QH-valued tests on the full configuration also vanish at the interval endpoints and cannot distinguish the possible boundary laws in the weak definition. These are nonunique solutions for the original graph-closed equation, not claims that both extensions are the original generator.

The adjoint of the minimum in (V.2) is instead \(-v\partial_x-B\) on all \(H^1(I;\mathcal K)\). Suppose there were an \(L^2\)-in-time weak solution for the minimum on \([0,T]\) with the full adjoint tests and initial g. Restrict to the sector using the reducing projection. Take adjoint tests that are restrictions to I of smooth-in-x and smooth-in-time \(\mathcal K\)-valued tests on the full x-circle, with final value zero. The weak identity says that the zero extension of the solution is a weak solution on the full x-circle for \(v\partial_x+B\), with the zero extension of g as initial datum. The latter generator is skew-adjoint by Fourier-in-x transport and the bounded B, with explicit unique weak solution \(e^{tB}g(x+t v,p)\) (the g here is periodically extended by zero, not quasiperiodically extended from I). For instance uniqueness in this test class follows on each x Fourier mode by the Hilbert-space bounded-operator ODE with its time endpoint term, then by Fourier completeness. At \(t_0\), \(g(x+t_0v,p)\) is nonzero for some x strictly to the left of a, off \(\bar I\), because (V.3) was placed a distance less than \(c t_0/2\) from a. This holds on a set of positive spatial measure and on an open time neighborhood, by the strict margins or \(L^2\) continuity. It contradicts the support of a zero extension and proves nonexistence for that separate weak convention.

#### The ambient Dyson trajectory leaves the orthogonal space

On this entire residual sector every \(w\in L^2(I;\mathcal K)\) extended by zero belongs to \(D(\overline{PL})\), and
\[
\overline{PL}\,w= Cw,\qquad C=\boldsymbol1_I\, iE_0 M_u Q_0
        \quad\text{on }L^2(\mathbb T_x;\mathcal J).                                         \tag{V.4}
\]
Approximate by \(\mathcal K\)-valued functions smooth with compact x support in I, which extend to full \(D(L)\) in the sector. There \(E_0(v\partial_x w)=0\), so PL is precisely C on the approximants. C is bounded, and taking the graph closure proves (V.4) on the whole residual sector. This avoids testing the Dyson model with a substitute memory operator.

If (2) held, applying the reducing projection \(\Pi\) would give an orbit in this sector, still in QH, obeying the same identity with \(\overline{PL}\) replaced by the bounded C, by (V.4). The continuous solution of this bounded-perturbation identity in the full sector is unique (subtract two such equations and apply Gronwall), and is the mild solution of
\[
\partial_t F=v\partial_xF+(iM_u-C)F,\qquad F(0)=g.                                          \tag{V.5}
\]
Because \(iM_u-C\) is bounded and acts pointwise in x,p, this last solution is given along characteristics: for final x and p, evolve the \(\eta\)-Hilbert vector \(g(x+tv,p)\) from s=0 to s=t by the bounded ODE with coefficient \((iM_u-C)(x+(t-s)v,p)\). To justify the formula for these piecewise constant-in-x operators, iterate this ODE in time, use the uniform bound on the coefficient and Fubini to obtain its convergent Bochner series, and observe term by term that it is the transport Duhamel series of (V.5). Bounded perturbation uniqueness identifies this with the continuous solution of (2) after projection. Each coefficient evolution is invertible; alternatively in the one-crossing geometry below it is explicitly unitary on each piece traversed by the vector.

At time \(t_0\), and for p with \(\kappa(p)\ne0\), take final x strictly left of a with \(x+t_0v\) in the nonzero support of \(\chi\). These x lie outside \(\bar I\) on the original circle, the backward characteristic initially reads a nonzero g in I, and the forward evolution from that reading crosses the endpoint a once. In I the vector stays in \(\ker E_0\), since there \(iM_u-C\) restricts to \(B\) on this subspace. Once out of I it evolves with \(iM_u\), which is skew-adjoint on the whole \(\eta\)-space. Its norm remains nonzero. These x and p have positive measure, so the unique full-sector solution of (V.5) does not belong to \(QH\) at \(t_0\). This contradicts (2) without requiring any particular boundary condition for orthogonal dynamics. Notice that the obstruction persists despite the domain property (V.4); it is the incompatibility of the full Dyson variation formula with the prescribed orthogonal sector, not a failure to define its integrand there.

### 5.2. A constant-rank observation with an undetected interface flux

For every \(T>0\) the compact Gibbs system below has a smooth resolved \(z\) with smooth nonzero residual \(g=QLz\). Its observation is a constant-rank immersion with overlapping sheets. The two graphs coincide as a skew-adjoint generator \(A\), and \(w(t)=e^{tA}g\) is smooth in both the \(A\)-graph norm and the \(\overline{PL}\)-graph norm. Nevertheless neither (1) nor (2) holds for that residual on \([0,T]\). We compute the missing flux explicitly.

#### Active traces derived from the class averages

For the next example we first compute the graph domains over a finite label space, without prescribing a transmission law. The smooth Gibbs realization will then have exactly these conditional averages. Work first on a circle split into finitely many open arcs \(I_j\), cyclically ordered by increasing \(x\); endpoints are null. The label space is \(\mathbb C^m\) with uniform weights, \(V\) a fixed real invertible diagonal matrix, \(L=V\partial_x\) on periodic \(H^1\), and \(P=P_j\) on \(I_j\), where \(P_j\) averages within a partition of the labels. Put
\[
 K_j=\ker P_j,\quad D_j=(I-P_j)V|_{K_j},\quad
 N_j=\ker D_j,\quad R_j=K_j\ominus N_j,\quad d_j=\dim R_j .
\]
Here \(R_j\) denotes a finite-dimensional subspace, not the history map of §4. The \(D_j\) are self-adjoint matrices, invertible on the propagating spaces \(R_j\); the \(N_j\) are stationary. Let \(\Pi_j\) be the projection onto \(R_j\). At the interface between \(I_j\) and \(I_{j+1}\) define
\[
 T_j=\{(\Pi_j h,\Pi_{j+1}h):h\in K_j\cap K_{j+1}\}
                         \ \subset R_j\oplus R_{j+1}.                    \tag{F.1}
\]

The skew-adjointness test needed below is
\[
                      2\dim T_j=d_j+d_{j+1}
                  \quad \text{at every interface}.                 \tag{F.2}
\]
To justify the adjoint statement when taking the two graph closures, use \((QL)^*=-LQ\) for skew-adjoint \(L\). With \(D_0=K\cap D(L)\) dense in \(K\), the double adjoint tested on \(D(LQ)=E\oplus D_0\) identifies \(A_{\max}=-A_{\min}^*\) on \(K\). The \(E\)-tests contribute zero and the tests in \(D_0\) see \(A_0\). We now compute these domains for the finite class averages.

Interior smooth functions and their projected images give the density and closability conditions, including for \(PL\). In the raw domain the functions are continuous at each interface with a common trace in \(K_j\cap K_{j+1}\). The graph norm controls precisely the piecewise \(H^1\) norm on \(R_j\) and the \(L^2\) norm on \(N_j\). Thus the domain of \(A_{\min}\) has these regularities with the active trace pair in \(T_j\); it acts as \(D_j\partial_x\) on active components and zero on the others. For sufficiency choose a lift \(h\) in (F.1) at each endpoint, approximate stationary components in \(L^2\) by smooth interior functions, and add endpoint ramps of vanishing width with the needed stationary traces. They cost vanishing graph norm.

The boundary form on the active pairs is the sum of the nondegenerate forms
\[
  \langle r_j,D_j s_j\rangle-\langle r_{j+1},D_{j+1}s_{j+1}\rangle .
\]
Each \(T_j\) is totally isotropic: for two lifts in the intersection, both terms reduce to the same pairing with \(V\), since stationary components are killed by compression. By integration by parts \(A_{\max}=-A_{\min}^*\) has the same interior expression and trace space \(T_j^{\perp_{\rm form}}\); interior tests force the active \(H^1\) regularity, and endpoint traces are freely prescribable subject to (F.1). These spaces agree precisely in (F.2). In that case the common operator is skew-adjoint. This is the hyperbolic boundary-form calculation [KMN], with the admissible traces derived from the observation.

#### Realizing label partitions with a connected Gibbs flow

Use \(M=\mathbb T_x\times\mathbb T_p\), both circles of period \(2\pi\), with form \(dx\wedge dp\). The construction works for any finite label speeds \(v_i\ne0\). On an auxiliary circle with coordinate \(s\in[0,2\pi]\), take a nonzero smooth nonnegative bump \(b(s)\) positive on the open interval, flat at both ends, strictly increasing then strictly decreasing apart from its unique interior maximum, with \(b'\ne0\) away from that maximum and the ends. For instance scale \(\exp(-1/[s(2\pi-s)])\) so that \(1-v_i b(s)>0\) for all \(i\). Partition the \(p\)-circle into consecutive branches parameterized by increasing \(p_i(s)\), chosen by
\[
 p_i'(s)=c/(1-v_i b(s)),\qquad
 c=2\pi\Big/\sum_i\int_0^{2\pi}(1-v_i b(s))^{-1}ds .
\]
Start at zero and glue consecutive endpoints. Write \(s(p)\) for the circle-valued readout. Matching jets give a smooth local diffeomorphism at every point, including the cuts. Set
\[
 \mathcal H(p_i(s))=-\log(1-v_i b(s)),\qquad
 \dot x=\partial_p\mathcal H=v_i a(s),\quad a(s)=b'(s)/c,\quad \dot p=0.
\]
The Hamiltonian is smooth across the cuts and the Gibbs density \(Z^{-1}e^{-\mathcal H(p)}dx\,dp\) becomes a common constant times \(dx\,ds\) on every branch.

For each open \(x\)-arc choose \(\phi_j\) positive there, zero elsewhere, flat at its endpoints, and numbers \(m_{ji}\) equal exactly within the chosen partition classes of arc \(j\). Observe
\[
        \pi(x,p_i(s))=(x,s\bmod 2\pi,\ b(s)\textstyle\sum_j\phi_j(x)m_{ji})
                     \ \in\mathbb T^2\times\mathbb R .
\]
The last entry extends smoothly by flatness. The first two entries ensure rank two everywhere. Except on null sets the observation reads \(x,s\) and the class of \(i\), so under the displayed Gibbs law the conditional expectation is precisely the uniform class average on each arc. No singular probability law or imposed boundary condition is used.

Here \(L=a(s)V\partial_x\), \(V=\operatorname{diag}(v_i)\), with the true Fourier-in-\(x\) multiplication domain: the sum of squared multipliers \(n^2a(s)^2 v_i^2\) weighted by squared coefficients must be integrable. In particular almost every fixed-\(s\) section is periodic \(H^1\) in \(x\); there is no \(s\) derivative. Functions smooth in arc interiors away from cuts and endpoints give all density and closability claims. For clarity on using the trace calculation above, the sets \(\{|a(s)|\ge 1/n\}\) reduce the flow and the projections and increase to full measure. On each such set the raw domain is \(L^2_s H^1_x\). The same trace and ramp proof gives the closed domain of the trace calculation above with \(L^2_s\)-valued coefficients; equivalently use finite sums of tensors and the equivalence of graph norms under multiplication by \(a(s)\). When (F.2) holds, the resulting operators are skew-adjoint there, as also follows from the active fiber groups at time \(a(s)t\) and the identity on stationary components. Passing to the full space introduces no extra graph: the union of the truncated graphs is a core by multiplication by these increasing indicators, for either closed graph. Thus equality and skew-adjointness hold in the full example below.

#### The four-sheet swap

Use two arcs, left \((-\pi,0)\) and right \((0,\pi)\). Choose
\[
   V=\operatorname{diag}(3,6,-2,-2),\qquad
   \text{left partition }123|4,\qquad\text{right partition }124|3 .
\]
With subscripts denoting the two sides, write
\[
\begin{array}{ll}
 r_-=(4,-5,1,0), & n_-=(2,1,-3,0),\\
 r_+=(4,-5,0,1), & n_+=(2,1,0,-3).
\end{array}
\]
On each side \(K_\pm\) is their orthogonal span. The compressed eigenvalues on \(r_\pm,n_\pm\) are \(14/3,0\) respectively: \(Vn_\pm\) is six times the indicator of the triple and \(\langle r_\pm,Vr_\pm\rangle/\|r_\pm\|^2=196/42\). The common raw trace line is spanned by \((1,-1,0,0)\); its projections are \((3/14)r_\pm\). Thus (F.1) identifies precisely the two scalar active traces. Condition (F.2) holds at both interfaces. The closed group translates the active scalar with speed \(\lambda a(s)\), \(\lambda=14/3\), on the full \(x\)-circle and leaves the stationary scalar fixed. The equal lengths of the two active vectors ensure unitarity. In particular the full adjoint-test weak solution is unique.

Choose a compact \(s\)-interval within \(a(s)>0\) and a nonzero real smooth cutoff \(\kappa\) in its interior. Let \({\bf1}=(1,1,1,1)\) and choose a real bump \(\chi\in C_c^\infty(0,\pi)\). Then \(z=\kappa(s)\chi(x){\bf1}\) is smooth and resolved. Put
\[
   A_1(x,s)=-\tfrac{10}{21}a(s)\kappa(s)\chi'(x),\qquad
   B_1(x,s)=\tfrac97 a(s)\kappa(s)\chi'(x).
\]
Taking the two orthogonal components of \(V{\bf1}\) on the right gives
\(g=QLz=r_+ A_1+n_+ B_1\) there and zero on the left. It is smooth. The unique closed orbit is
\[
         w(t,x,s)=r_\pm A_1(x+\lambda a(s)t,s)+n_\pm B_1(x,s)
                   \quad\text{on the two arcs}.                         \tag{F.3}
\]
The scalar translates are periodic. Choose \(t_*\in(0,T)\) small enough that \(0<\lambda a(s)t_*<\pi/2\) on the cutoff support. For some \(s_*\) with \(\kappa(s_*)\ne0\) choose \(\chi\) with \(\chi'(\lambda a(s_*)t_*)\ne0\). Then the active scalar at \(x=0\) is nonzero on an open set of \((s,t)\). In particular the physical label vector jumps there.

For (F.3), the actual closed output \(\overline{PL}w\) is just the piecewise bulk expression \(a P_j V\partial_x w\), ignoring the jumps. To verify this, use \((PL)^*=-LP\). For every adjoint test \(\psi\), \(P\psi\in D(L)\); on the cutoff support its \(x\)-traces are continuous and belong at each interface to the intersection of the two resolved spaces, namely the line of \({\bf1}\). The jumps \([w]\) (right minus left in increasing \(x\)) are multiples of \(\pm(r_+-r_-)\); \(V(r_+-r_-)=(0,0,2,-2)\), orthogonal to that common line. Thus integration by parts on the arcs leaves no interface term against \(P\psi\). The double-adjoint criterion proves the claimed formula. Differentiating (F.3) any number of times in \(t\) gives the same trace property and bulk computation. The piecewise formulas and their \(x\)-derivatives are smooth in \(t\) as \(L^2\)-valued maps. This proves the two graph-norm assertions, **including** the output used in (2).

In contrast, applying the original transport distributionally to (F.3) gives
\[
 L_{\rm dist} w-\partial_t w
   =\overline{PL}w+\sum_{x_*\in\{0,\pi\}}
                         a(s)V[w]_{x_*}\,\delta_{x_*}.                 \tag{F.4}
\]
Here the circle delta is for the coordinate \(dx\); the equation is componentwise in the equal-weight coordinates. The interface term is nonzero by construction. Any solution of (1) would be a mild solution for the closed generator \(A\) and hence would equal (F.3). But \(Jw\) cannot have continuous physical traces for every \(t\): the derivative of its jump is the corresponding nonzero jump of (F.3). Equivalently the integral of the continuous trace jump cannot vanish identically as an \(L^2_s\) function. Thus \(Jw(t)\notin D(L)\) for some \(t\), contradicting (1). This also rules out (2) by §2, even though its integrand on the unique closed orbit is continuous.

Equation (F.4) gives the exact missing term, not just a norm obstruction. Adding its singular sum to the bulk output in the Duhamel convolution recovers \(w=U(\cdot)g-U*(L_{\rm dist}w-\partial_t w)\) as distributions, by differentiating against transported smooth tests (or by Fourier modes in \(x\)). This is a corrected identity, not (2). Alternatively (H.4)–(H.5) use only Hilbert-space quantities, with no trace evaluation at all. In particular Theorem 4 implies \(\|\rho Jr_{\rho,g}\|_{\mathcal E}\to\infty\) in this example: if a bounded subsequence existed, (H.7) would hold for an \(L^2\) history \(H_0\), and \(W=JS_\rho g-C_\rho H_0\) would be \(K\)-valued with \(JW\in D(L)\) and \(W-tg=QLJW\). Uniqueness for the closed integrated equation forces \(W=Jw\) with (F.3); then \(J^2w\) would have continuous physical traces at all times, again impossible by twice differentiating its jump. \(\square\)

## 6. Persistent memory of a rapidly mixing resolved law

### 6.1. Exact memory and positive residues

Assume \(E\) is finite dimensional of dimension \(d\ge1\) and work with a contractive \(U(t)\). Set \(C(t)=PU(t)|_E\), so \(C(0)=I_E\) and \(\|C(t)\|\le1\); \(G\) is its Laplace transform (H.9). Assume that \(C,C',\ldots,C^{(6)}\) are continuous on the half-line (right derivatives at zero) and satisfy \(\|C^{(k)}(t)\|\le M_k e^{-\gamma t}\) for some \(\gamma>0\). Any constant invariant both forward and under the adjoint can first be split off as a separate observed summand; no decay is required of that summand. Matrix convolution uses \((F*H)(t)=\int_0^t F(t-s)H(s)\,ds\) in that order. No membership \(E\subset D(L)\) or closability of \(PL\) is assumed.

**Theorem 5 (memory poles and uniform cutoff).** With \(D=C'(0+)\), the exact resolved law has a continuous kernel with a decaying remainder plus finitely many purely oscillatory modes, one for each point \(i\omega\) on the imaginary axis where the matrix \(G(i\omega)\) is not invertible. Each residue is positive semidefinite with range \(\ker G(i\omega)\). Cutting off the whole kernel after lag \(\tau\) converges uniformly on \(t\ge0\) as \(\tau\to\infty\) exactly when there are no such modes. Keeping the modes and cutting only the decaying part gives exponential accuracy; replacing the decaying part by a finite chain gives \(O(n^{-1})\) accuracy, both in uniform all-time rollout norm. Within finite-dimensional linear time-invariant realization, the exact oscillatory part modulo an integrable kernel requires \(\sum_j\operatorname{rank}R_j\) auxiliary states.

By (H.10) the inverse-response symbol satisfies
\[
 M(z)=G(z)^{-1}-zI_E,\qquad \operatorname{Re}\langle a,M(z)a\rangle\ge0
                  \quad (\operatorname{Re}z>0).                            \tag{M.1}
\]
The exact memory symbol with its instantaneous drift separated is
\[
                       \widehat K(z)=G(z)^{-1}-z I_E+D .                     \tag{M.2}
\]
This is the usual resolved inverse-response relation, with our sign convention for the kernel. The following proof puts its memory in a valid time domain without assuming a bounded \(PL\).

The decay of \(C\) continues \(G\) holomorphically to \(\operatorname{Re}z>-\gamma\). For any fixed \(0<\gamma_0<\gamma\), integration by parts six times gives the uniform large-\(|z|\) expansion in \(\operatorname{Re}z\ge-\gamma_0\)
\[
         G(z)=\frac{I}{z}+\frac{D}{z^2}+
                  \frac{C''(0)}{z^3}+\frac{C^{(3)}(0)}{z^4}
                 +\frac{C^{(4)}(0)}{z^5}+O(|z|^{-6}).                       \tag{M.3}
\]
For the error, the last boundary term and the transform of the sixth derivative divided by \(z^6\) are both \(O(|z|^{-6})\). Hence \(G\) is invertible for large \(|z|\) in that closed half-plane. Its determinant is not identically zero, and, in \(\operatorname{Re}z\ge-\gamma_0\), all its zeros are in a compact subset of the domain of continuation. There are finitely many. Fix \(0<\eta<\gamma_0\) such that the only zeros in \(\operatorname{Re}z\ge-\eta\) are the imaginary-axis points \(i\omega_j\), \(1\le j\le N\), counted without repetitions.

Each such zero is a pole of \(M\); a holomorphic inverse there would imply invertibility by continuation. Every pole is simple with positive semidefinite residue. In fact suppose the leading Laurent coefficient of one pole has order \(m\), and pair it with \(a\) on both sides to get a nonzero scalar coefficient \(b\) (possible by polarization). Evaluate (M.1) at \(z=i\omega+r e^{i\theta}\) as \(r\downarrow0\), for \(-\pi/2<\theta<\pi/2\). Then \(\operatorname{Re}(b e^{-im\theta})\ge0\) for all those \(\theta\). For nonzero \(b\) this forces \(m=1\) and \(b>0\) real. Applying the same argument to every diagonal pairing makes the residue \(R_j\) Hermitian and positive semidefinite. At \(z_0=i\omega_j\), the two inverse identities show \(G(z_0)R_j=R_jG(z_0)=0\). If \(a\in\ker G(z_0)\), the constant term of \(G^{-1}G a=a\) gives \(R_j G'(z_0)a=a\). Thus
\[
                   \operatorname{ran}R_j=\ker G(i\omega_j).                 \tag{M.4}
\]
This local pole and rank argument uses only exponential continuation of \(G\), not (M.3).

Subtract the simple poles from \(\widehat K\), obtaining \(H_{\rm f}(z)\) holomorphic in a neighborhood of \(\{\operatorname{Re}z\ge-\eta\}\). By (M.3), after that subtraction there is an expansion through \(z^{-3}\) with error \(O(|z|^{-4})\); the expansion of \(G^{-1}\) begins \(zI-D+(D^2-C''(0))/z\). Choose \(b>\eta\) and choose matrices \(B_\ell\), \(1\le\ell\le3\), so that
\[
       V(z)=H_{\rm f}(z)-\sum_{\ell=1}^3\frac{B_\ell}{(z+b)^\ell}
\]
is \(O(|z|^{-4})\), uniformly in that half-plane. This is a triangular matching of three coefficients and \(V\) is holomorphic there. Define
\[
\begin{split}
    p_b(t)&=e^{-bt}\sum_{\ell=1}^3 B_\ell\, t^{\ell-1}/(\ell-1)!,\\
    K_{\rm f}(t)&=p_b(t)+\frac{e^{-\eta t}}{2\pi}
                       \int_{\mathbb R}e^{iyt}V(-\eta+iy)\,dy,\\
    K(t)&=\sum_{j=1}^N R_j e^{i\omega_j t}+K_{\rm f}(t),\quad t\ge0.
\end{split}                                                               \tag{M.5}
\]
Bromwich inversion can be checked by first using a line \(\operatorname{Re}z=\delta>0\). The inverse integral of \(V\) vanishes for negative time by moving the line arbitrarily far to the right. For \(\operatorname{Re}z>\delta\), its Laplace transform gives \(V(z)\) by Cauchy’s formula on the right half-plane (absolute convergence follows from the \(O(|z|^{-4})\) bound). Moving to the line \(-\eta\) is allowed because \(V\) has no pole and the horizontal integrals tend to zero. The symbol of (M.5) is thus (M.2). In particular, for \(k=0,1,2\) one can use the explicit constants
\[
        F_k=\sup_{t\ge0} e^{\eta t}\|p_b^{(k)}(t)\|
                 +\frac1{2\pi}\int_{\mathbb R}|-\eta+iy|^k
                                      \|V(-\eta+iy)\|\,dy                   \tag{M.6}
\]
in \(\|K_{\rm f}^{(k)}(t)\|\le F_k e^{-\eta t}\). Differentiation under the integral is justified by its weighted absolute integrability. Four derivatives instead of six in the hypothesis suffice for \(k=0\), by matching one coefficient so that \(V=O(|z|^{-2})\).

The identity \([zI-D+\widehat K(z)]G(z)=I\) now proves
\[
                        C'=D C-K*C,\qquad C(0)=I_E.                         \tag{M.7}
\]
All quantities in (M.7) are continuous. Uniqueness is ordinary local Volterra uniqueness, applied on successive finite intervals. Conversely the kernel in this law with this drift is unique among continuous kernels of exponential order, by (M.2). Thus (M.7) is an exact reduced equation on \(E\), in particular for preparations \(a\in E\). It does not assert that a single projected path of a deterministic trajectory or a stochastic surrogate reproduces all multi-time statistics.

The history operator of Section 4 is precisely \(-D+K*\) on each finite interval. To see this, for compactly time-supported input solve \((\rho I_E-D)r+K*r=F\). Accretivity of \(-D\) follows from contractivity of \(C\) at zero, so \(\rho I_E-D\) is invertible. The convolution has arbitrarily small weighted \(L^1\) norm at a sufficiently large exponential weight, giving a unique solution in the weighted \(L^2\) class by a Neumann series. Its transform is \(\mathcal R_\rho(z)\widehat F(z)\) by (H.9) and (M.2), so it agrees with the exact history resolvent. Causality and restriction give the same resolvent, hence the same operator, on each finite interval.

If \(L\) is skew-adjoint and \(E\subset D(L)\), this is also the ordinary Mori memory. In the decomposition \(E\oplus QH\) let \(B=QL|_E\); the off-diagonal blocks \(B,-B^*\) are bounded and skew-adjoint as a pair. Subtracting them leaves \(D\oplus A\), with \(A\) skew-adjoint on \(Q D(L)\), by bounded skew perturbation and the diagonal domains. Direct elimination then identifies \(K(t)=B^* e^{tA} B\). The residues are \(R_j=B^*\Pi_j B\), with \(\Pi_j\) the eigenprojection of \(A\) at \(i\omega_j\), by the spectral theorem applied to \(x\widehat K(x+i\omega_j)\) as \(x\downarrow0\). Thus a pole is an orthogonal mode **seen by the coupling**. This description is not used in (M.1)–(M.7).

### 6.2. Uniform cutoff and a lower bound on the rollout error

Write \(\|H\|_{p,\alpha}=\|e^{\alpha t}\|H(t)\|\|_{L^p(0,\infty)}\), using the operator norm inside. Let \(\widetilde C\) have the same initial value and drift as (M.7), but kernel \(\widetilde K\), and write \(E_0(t)=K(t)-\widetilde K(t)\) in this section (not the observed subspace). The variation-of-constants identity for (M.7) is
\[
                  \widetilde C=C+C*E_0*\widetilde C .                       \tag{M.8}
\]
It holds on every finite interval. For instance \(C*f\) has zero initial value and derivative \(f+D(C*f)-K*(C*f)\), so it solves the required forced equation, and uniqueness gives (M.8). This fixes the order even for noncommuting matrices. If \(\|C\|_{1,\alpha}\|E_0\|_{1,\alpha}=q_\alpha<1\) and \(\|C\|_{\infty,\alpha}<\infty\), Young’s inequality in (M.8), first on each finite interval and then on the half-line, gives
\[
      \|\widetilde C\|_{\infty,\alpha}
         \le\frac{\|C\|_{\infty,\alpha}}{1-q_\alpha},\qquad
      \|\widetilde C-C\|_{\infty,\alpha}
         \le\frac{q_\alpha}{1-q_\alpha}\|C\|_{\infty,\alpha}.                \tag{M.9}
\]
In particular, keep all the pole terms in (M.5) and discard only \(K_{\rm f}(t)\) for \(t>\tau\). For \(0\le\alpha<\min(\eta,\gamma)\),
\[
      q_\alpha\le \|C\|_{1,\alpha} F_0
                         \frac{e^{-(\eta-\alpha)\tau}}{\eta-\alpha}.        \tag{M.10}
\]
This is a directly testable horizon-independent upper bound. It also covers raw cutoff if \(N=0\).

Now let \(C_\tau\) denote the solution with the **whole** \(K\) cut off after \(\tau\), and \(N>0\). Then \(C_\tau=C\) on \([0,\tau]\). In (M.8) at \(t=\tau+s\), \(0\le s\le S<\tau\), only the first passage through the discarded part can contribute; the two outside legs have ages \(\le s\), where the approximate causal evolution is still exact. More precisely (M.8) gives
\[
 C_\tau(\tau+s)-C(\tau+s)
     =\sum_{j=1}^N e^{i\omega_j\tau} L_j(s)+\mathcal R_\tau(s),\quad
 L_j=C*(R_j e^{i\omega_j\cdot})*C,\quad
 \sup_{s\le S}\|\mathcal R_\tau(s)\|\le \tfrac12 S^2 F_0 e^{-\eta\tau}.       \tag{M.11}
\]
The last bound integrates \(K_{\rm f}(\tau+v)\) on the triangle \(u+v+w=s\) and uses \(\|C\|\le1\) for both outside legs.

For **every** fixed \(S>0\) the functions \(L_j|_{[0,S]}\) are linearly independent. Indeed, if \(C*F*C=0\) there for \(F=\sum c_jR_j e^{i\omega_j t}\), differentiate once on the left to get \(F*C+C'*(F*C)=0\). Uniqueness for this Volterra equation yields \(F*C=0\). Differentiating on the right gives \(F+F*C'=0\), hence \(F=0\). The distinct exponentials are independent on any interval, and each \(R_j\ne0\), so all \(c_j=0\).

Define the Hermitian Gram matrix
\[
             (\Gamma_S)_{jk}=\int_0^S\operatorname{tr}(L_j(s)^*L_k(s))\,ds .
\]
Its least eigenvalue is strictly positive by this independence. Since the sum of squared moduli of the phases in (M.11) is \(N\) and the Hilbert–Schmidt norm is at most \(\sqrt d\) times the operator norm, we obtain the explicit lower bound
\[
 \sup_{0\le s\le S}\|C_\tau(\tau+s)-C(\tau+s)\|
      \ \ge\ \sqrt{\frac{N\,\lambda_{\min}(\Gamma_S)}{d S}}
                  -\tfrac12 S^2 F_0 e^{-\eta\tau},\qquad \tau>S.            \tag{M.12}
\]
Together (M.10) and (M.12) give the claimed if-and-only-if for uniform convergence of sharp cutoff. There is always exact agreement before the cutoff, so (M.12) does not contradict convergence on every fixed time interval. It does not assert that every such truncated model is exponentially unstable, or that other approximations to the same resolved law must have an error of this size.

### 6.3. A finite-dimensional causal model without a delay window

Realize the persistent terms exactly by states \(\xi_j\in\operatorname{ran}R_j\):
\[
          \xi_j'=i\omega_j \xi_j+R_j^{1/2}x,\qquad
          \text{memory output }R_j^{1/2}\xi_j,\quad \xi_j(0)=0.              \tag{M.13}
\]
This achieves \(\sum_j\operatorname{rank}R_j\) scalar states over \(\mathbb C\). A real problem has conjugate pairs and the equivalent real state count. For minimality, suppose any finite-dimensional linear time-invariant auxiliary system represents the same memory modulo an \(L^1\) kernel (and possibly a constant instantaneous drift). Its strictly proper rational transfer has the form \(B_1(zI-A_1)^{-1}B_2\). At \(i\omega_j\) its residue has rank at most the dimension of the generalized eigenspace of \(A_1\) there. It must equal \(R_j\): the difference has bounded transform for \(\operatorname{Re}z\ge0\), so all differences of principal parts vanish, by approaching the pole from the right. These eigenspaces are disjoint, proving the lower bound. This argument is a simple finite-dimensional residue count, not a claim of a new realization theorem.

For the remainder choose \(0<3\beta<\eta\), and set
\[
        T(y)=y^{-1}K_{\rm f}(-\beta^{-1}\log y)\quad(0<y\le1),\qquad T(0)=0 .
\]
It extends \(C^2\) to \([0,1]\) with
\[
           \|T''\|_\infty\le H_\beta:=2F_0+3F_1/\beta+F_2/\beta^2,          \tag{M.14}
\]
since \(T''(y)=y^{-3}(2K_{\rm f}+3K_{\rm f}'/\beta+K_{\rm f}''/\beta^2)\) and those terms decay faster than \(y^3\). The same calculation gives the continuous lower derivatives at zero. The degree-\(n\) Bernstein polynomial \(T_n\) built from the samples \(T(j/n)\), \(0\le j\le n\), satisfies the pointwise matrix bound
\[
              \|T_n(y)-T(y)\|\le \frac{H_\beta}{2n}\,y(1-y).                \tag{M.15}
\]
Indeed \(T_n(y)\) is the expectation of \(T(J/n)\) for a binomial random variable \(J\) with parameters \(n,y\). Taylor’s integral remainder, its mean, and its variance give (M.15) in operator norm without componentwise constants. Approximate \(K_{\rm f}(t)\) by \(e^{-\beta t}T_n(e^{-\beta t})\). By (M.15), for \(0\le\alpha<\min(\beta,\gamma)\) one can use
\[
          q_\alpha\le \|C\|_{1,\alpha}\frac{H_\beta}{2n}
                   \left(\frac{1}{2\beta-\alpha}
                                  -\frac{1}{3\beta-\alpha}\right)          \tag{M.16}
\]
in (M.9). All constants use only the exact resolved transfer and the spectral margin in §6.1. This certificate does not assert that the poles, margin, or constants are recoverable from arbitrary noisy finite data.

For clarity a state-space implementation avoids expanding a polynomial with large alternating coefficients. In addition to (M.13) use \(n+1\) states \(z_j\in E\) with zero initial values:
\[
 z_j'=\beta(j+1)z_{j+1}-\beta(j+1)z_j+\mathbf 1_{\{j=n\}} x,\quad
 0\le j\le n,\quad z_{n+1}=0,\qquad
       \text{remainder output }\ \sum_{j=0}^n T(j/n) z_j.                  \tag{M.17}
\]
The impulse response in coordinate \(j\) is \(e^{-\beta t}\binom nj(e^{-\beta t})^j(1-e^{-\beta t})^{n-j}\). This follows either by differentiation or from the binomial survivor distribution of \(n\) independent exponential lifetimes, with a common factor \(e^{-\beta t}\). The unforced chain is positive on its scalar coefficients and its column sums equal \(e^{-\beta t}\); the full coupled resolved error is controlled by (M.9), not by passivity of the coefficient approximation. Evolve \(x\) by its drift \(D x\) minus the outputs of (M.13) and (M.17). There is no microscopic state evolution and no delay history in this approximation. The total state dimension is at most \(d+\sum r_j+(n+1)d\), where \(r_j=\operatorname{rank}R_j\); (M.16) gives an explicit \(O(1/n)\) uniform-in-time rollout estimate (or an exponentially weighted one, for the stated \(\alpha>0\)), once \(q_\alpha<1\).

## 7. Positive finite-state reduction of the unchanged conditional labels

The positive model in this section concerns two-time conditional laws and a filtered causal history, not an orthogonal semigroup or a realization of the full projected path law. It needs only an exponential and a Lipschitz estimate, not the derivative assumptions of Theorem 5.

Let \(X_t\in\{1,\ldots,d\}\), \(d\ge2\), be a stationary process with \(\pi_a=\mathbb P(X_t=a)>0\). For instance \(X_t=\chi(\Phi_t x)\) for a deterministic probability-preserving flow and its finite-valued observation \(\chi\). Let
\[
    \mathscr C(t)f(a)=\mathbb E[f(X_t)\mid X_0=a],\quad
    E=\{f:\textstyle\sum_a\pi_a f(a)=0\}\subset\ell^2(\pi),\quad
    C(t)=\mathscr C(t)|_E .
\]
The constant summand is separate and is retained exactly. Stationarity and conditional Jensen give \(\|C(t)\|\le1\); all operator norms on \(E\) are in \(\ell^2(\pi)\). We use the following two bounds for the quantitative theorems:
\[
   \|C(t)\|\le M e^{-\gamma t},\qquad
   \|C(t)-C(s)\|\le \Lambda |t-s| \quad (s,t\ge0),                    \tag{P.1}
\]
where \(\gamma>0\). These require only two-time observations and no derivatives of \(C\). Section 7.5 verifies them from geometry and exponential mixing for the stated Hamiltonian class, even when \(PL\) is not closable.

### 7.1. Positive completion from finite lag data

**Theorem 6 (positive completion and approximation).** Fix \(h>0\), an integer \(N\ge2\) and the block duration \(T=Nh\) (independent of the earlier finite time horizon). Denote by \(U_k=C(kh)\) the available lag matrices, \(0\le k<N\), with \(U_0=I\). There is a finite irreducible continuous-time Markov chain with a deterministic cell readout \(\widetilde X_t\), stationary marginals \(\pi\), and centered conditional propagator
\[
 \widetilde C_{h,N}(t)=
        \mathbb E\big[(1-K/N)_+ C(Kh)\big],\qquad
              K\text{ is Poisson with mean }t/h .                    \tag{P.2}
\]
Only the terms \(K<N\) are used. It has at most
\[
                  N\,[1+N(d-1)+(N-1)(d-1)^2]                       \tag{P.3}
\]
hidden states. The count is polynomial; it is not asserted to be minimal. Exact formula (P.2), including the positivity of the full conditional transitions, does not require (P.1).

**Construction.** Fix a real orthonormal basis \(\varphi_1,\ldots,\varphi_{d-1}\) of \(E\), and let \(\varphi(a)\) be the vector of basis values for a label \(a\). Use words \(w=(w_0,\ldots,w_{N-1})\) of \(N\) cells. Each word defines the features
\[
  \Big(\varphi(w_i)\Big)_{0\le i<N},
       \qquad
  \left(\frac1{N-k}\sum_{i=0}^{N-k-1}
           \varphi(w_i)\varphi(w_{i+k})^{\mathsf T}\right)_{1\le k<N}.    \tag{P.4}
\]
Under the law of the actual \(N\)-sampled word \((X_{ih})_{0\le i<N}\), the first features have mean zero by stationarity, and the second have means exactly the matrices \(U_k\) in this basis. Thus the desired feature vector belongs to the convex hull of the feature vectors of the finite word alphabet. For the finite-dimensional Carathéodory bound, whenever more than one plus the feature dimension of the words have positive weights, choose a nonzero affine dependence \(\sum \alpha_w v_w=0,\ \sum\alpha_w=0\) among them. Subtract \(\min_{\alpha_w>0}p_w/\alpha_w\) times this dependence from the weights. This stays nonnegative, preserves the features and eliminates at least one word. Repetition gives a convex representation by \(m\le 1+N(d-1)+(N-1)(d-1)^2\) words with positive weights \(p_w\). Each position has marginal \(\pi\), because the centered basis together with the constant spans all label functions. One can also find feasible weights by a finite linear feasibility problem. The state bound (P.3) is not a claim of polynomial-time exact enumeration; Section 7.2 gives a construction from sampled words only.

Use states \((w,i)\), \(0\le i<N\), with readout \(w_i\). At a discrete tick advance the phase by one if \(i<N-1\); from the last phase choose a fresh word independently with weights \(p_w\) and restart at phase zero. Then use a Poisson clock of rate \(1/h\) for the ticks. The finite continuous-time generator is \((\mathcal S-I)/h\), with \(\mathcal S\) the tick transition matrix acting on functions, by the Poisson exponential series. It has nonnegative off-diagonal entries and its chain is irreducible on the positive weight states. Its stationary probability of \((w,i)\) is \(p_w/N\), giving the exact cell marginal. For a lag of \(k<N\) ticks, only positions \(0\le i<N-k\) remain in one word. There the centered correlation averaged over those positions is prescribed by (P.4). All phase positions crossing a word boundary give zero centered correlation by independent words and zero centered means in every phase. For \(k\ge N\) the centered correlation is zero. Averaging \((1-k/N)_+ U_k\) over the Poisson number of ticks proves (P.2). In particular the full cell transition operator is obtained by conditioning the chain’s own stationary law on its label, not by fitting signed transition weights.

There is a time reversal option. If \(C(kh)=C(kh)^*\) for the sampled lags, symmetrize the chosen word weights under reversing the word, at most doubling the bound (P.3). The symmetrization preserves all constraints because it transposes the lag feature matrices and reverses the order of the zero mean constraints. In the enlarged chain \(J(w,i)=(w^{\rm rev},N-1-i)\) preserves the stationary measure and the label. It conjugates the tick operator to its stationary adjoint: an ordinary advance becomes a backward step, and the random selection at the last phase becomes the backward selection at phase zero, with the same weights. Thus
\[
                       J\mathcal S J=\mathcal S^*,\qquad
                 J[(\mathcal S-I)/h]J=[(\mathcal S-I)/h]^* .           \tag{P.5}
\]
This is reversal with a hidden involution, not ordinary detailed balance. A real symmetric observed correlation is consistent with it even if the hidden chain has a directed phase progression.

**All-time error.** Put \(\gamma_h=(1-e^{-\gamma h})/h\). For any \(t_0>0\), (P.1) implies
\[
 \sup_{t\ge0}\|\widetilde C_{h,N}(t)-C(t)\|
 \le \frac{M}{e\gamma T}
             +\max\{\Lambda\sqrt{h t_0},\ 2M e^{-\gamma_h t_0}\},\qquad
       \|\widetilde C_{h,N}(t)\|\le M e^{-\gamma_h t}.                 \tag{P.6}
\]
To see this, first drop the factor \((1-K/N)_+\) in (P.2). The resulting response has error at time \(t\) bounded both by \(\Lambda\mathbb E|hK-t|\le\Lambda\sqrt{ht}\) and by \(M(e^{-\gamma_h t}+e^{-\gamma t})\), since \(\mathbb E e^{-\gamma hK}=e^{-\gamma_h t}\). The taper changes it by at most \(\mathbb E[\min(hK/T,1)\|C(hK)\|]\le M/(e\gamma T)\). The same exponential bound holds for the tapered expression directly. Choosing \(T=O(\epsilon^{-1})\), \(t_0=O(\log(1/\epsilon))\), \(h\) of order \(\epsilon^2/\log(1/\epsilon)\) with small data-dependent prefactors (so \(\gamma_h\ge\gamma/2\)), and rounding \(N\) up, yields error at most \(\epsilon\) with a state count \(O(d^2\epsilon^{-6}\log^2(1/\epsilon))\) for fixed constants of (P.1). In operator norm (P.6) also bounds all full transition matrices, since they agree on constants. A bound \(\epsilon\) in that operator norm bounds the worst-cell total variation error by \(\epsilon/(2\sqrt{\pi_{\min}})\): test the difference row on functions of supremum norm at most one. It is an all-time error for stationary conditional two-time transition laws, not a statement of equality of path distributions.

### 7.2. A sampled positive model


**Finite samples.** Suppose the exact stationary marginal \(\pi\) is given and \(B\) independent blocks of \(N\) labels are drawn from the stationary sampled process. The labels within a block need not be independent. Let \(\hat\pi_i\) be the empirical distribution in position \(i\), and let \(\hat J_k(a,b)\) be the empirical frequency of the pair \((a,b)\) at lag \(k\) averaged over all \(N-k\) same-word positions. Denote by \(J_k\) the true stationary joint matrix of \((X_0,X_{kh})\). With probability at least \(1-\delta\), Hoeffding’s bound [Hf, Theorem 2] and a union bound give
\[
   |\hat\pi_i(a)-\pi_a|\le e_B,\quad
       |\hat J_k(a,b)-J_k(a,b)|\le e_B,\quad
   e_B=\sqrt{\frac{\log(2[Nd+(N-1)d^2]/\delta)}{2B}} .                 \tag{P.7}
\]
Each indicator or within-block average is one bounded observation, so only independence across the \(B\) blocks is used. This is not a bound for one arbitrarily dependent trajectory treated as independent blocks.

For each position choose a stochastic map taking \(\hat\pi_i\) to \(\pi\) with mismatch probability \(\|\hat\pi_i-\pi\|_{\rm TV}\) (place the smaller of the two weights for each label on the diagonal, then independently couple the residual source and target weights after normalization; their supports are disjoint). Independently correct each position conditional on the empirical word, thereby making every phase marginal exactly \(\pi\). The correction changes any within-word pair event by at most the sum of the two mismatch probabilities, at most \(d e_B\) on (P.7). Thus the corrected pair matrices differ from \(J_k\) entrywise by at most \((d+1)e_B\).

This procedure need not enumerate the support of randomly corrected words. In (P.4) replace each word’s features by their conditional expectation under its independent phase corrections: for a pair of distinct positions use the outer product of their conditional centered basis means. The feature barycenter of the sampled words, with their empirical weights, is the corrected target. Compress the **sampled list only** by Carathéodory; elimination of affine dependencies gives the same support bound \(m\) by finite linear algebra. In the chain use states \((w,i,a)\) where \(a\) is the corrected phase label. Sample it on entering its phase using that phase’s stochastic map and keep it until the next tick. At the boundary draw a fresh word. This time-homogeneous finite chain has at most \(dmN\) states; drop zero weight states. Its deterministic readout is the stored label. The stationary law is the word weight times \(1/N\) times the correction probability of the stored label at that phase. The tick-pair argument still applies, including \(k=0\), which retains the label exactly. Formula (P.2) now has the corrected lag matrices in place of the true ones (and still identity at lag zero).

Write \(\pi_{\min}=\min_a\pi_a\). The operator norm in \(\ell^2(\pi)\) of the change in the conditional transition at any of the sampled lags is at most \(d(d+1)e_B/\pi_{\min}\): a joint-matrix difference \(J\) gives the ordinary Euclidean operator \(D_\pi^{-1/2}JD_\pi^{-1/2}\), where \(D_\pi=\operatorname{diag}\pi\), and an entrywise bound bounds its norm by \(d\) times the maximal entry. Therefore this same extra error, with no factor depending on rollout time, is added to (P.6) with confidence \(1-\delta\), by averaging in (P.2). No spectral-pole inference in noisy data follows merely from (P.7). Conversely the attainable all-time transition accuracy has a finite sample and state certificate without estimating an unbounded generator or any continuous memory derivative.

### 7.3. Exact causal history and the topology of approximation
 Let \(G(z)=\int_0^\infty e^{-zt}C(t)\,dt\). For a stationary measurable flow its Koopman generator is skew-adjoint whenever the group is strongly continuous; for a stationary Markov chain the Koopman transition semigroup is contractive in the weighted \(L^2\) space by conditional Jensen. More generally the following comparison applies whenever the original and approximate \(C\) are compressions to \(E\) of strongly continuous contraction semigroups on (possibly different) Hilbert spaces. Use the untilded and tilded symbols in (H.9); by §4.5 both are the actual causal history resolvents, with norms \(\le 1/\rho\) by (H.10). This assertion does not treat \(M\) as an ordinary integrable kernel.

If a positive surrogate from §§7.1–7.2 has \(\sup_t\|\widetilde C(t)-C(t)\|\le\epsilon\), then \(\|\widetilde G-G\|\le\epsilon/a\) on \(\operatorname{Re}z=a>0\). The exact identity
\[
    \widetilde{\mathcal R}_\rho-\mathcal R_\rho
     =[I-(\rho-z)\widetilde{\mathcal R}_\rho]\,
          (\widetilde G-G)\,[I-(\rho-z)\mathcal R_\rho]                 \tag{P.10}
\]
follows by writing \(\mathcal R_\rho=G[I+(\rho-z)G]^{-1}\) and using the resolvent difference identity, in the order displayed. In particular with \(L_{a,\rho}=2(1+|\rho-a|/\rho+1/\rho)^2\),
\[
 \|\widetilde{\mathcal R}_\rho(a+iy)-\mathcal R_\rho(a+iy)\|
          \le \min\{2/\rho,\ L_{a,\rho}(\epsilon/a)(1+y^2)\}.           \tag{P.11}
\]
Let \(F\) be a causal input on the half-line and suppose its extension \(e^{-at}F(t)\mathbf1_{\{t\ge0\}}\) belongs to \(H^s(\mathbb R;E)\) for \(0<s\le2\). The time-domain zero-initial history responses \(r,\widetilde r\) obey
\[
 \|e^{-at}(\widetilde r-r)\|_{L^2(0,\infty;E)}
 \le (2/\rho)^{1-s/2}\,[L_{a,\rho}(\epsilon/a)]^{s/2}\,
           \| e^{-at}F(t)\mathbf1_{\{t\ge0\}}\|_{H^s(\mathbb R;E)} .   \tag{P.12}
\]
This is Plancherel on the line and \(\min(A,Bu)\le A^{1-s/2}(Bu)^{s/2}\). The transform identity first applies to compactly supported inputs by §4.5. Truncating a causal weighted \(L^2\) input at a finite upper time gives convergence in that weighted space. The multiplier bound \(1/\rho\) and Plancherel give convergence of the responses there, and on each fixed finite interval these responses agree for all truncations beyond it by causality. This identifies the limit with the exact history response, and the multiplier estimate applies directly to the given input. For causal inputs in the weighted \(L^2\) space, (P.11) and dominated convergence still give strong convergence as \(\epsilon\downarrow0\), not an operator-norm claim on the whole space. Thus the model approximates both the original stationary cell-conditioned two-time **preparation and readout** and the exact causal feedback history when used on the stated inputs. It does not approximate an arbitrary unresolved microscopic initial state.

### 7.4. An exact obstruction and a local pole bias

For an irreducible continuous-time finite-state Markov chain with stationary law \(\nu\), its generator \(L_{\rm ctmc}\) on functions satisfies
\[
  -\operatorname{Re}\langle v,L_{\rm ctmc}v\rangle_\nu
          =\tfrac12\sum_{i,j}\nu_i q_{ij}|v(i)-v(j)|^2 .
\]
The right side is strictly positive on every nonzero mean-zero vector by irreducibility. In finite dimension it dominates \(c\|v\|^2\) there for some \(c>0\). Thus \((i\omega-L_{\rm ctmc})^{-1}\) exists on the mean-zero space for every real \(\omega\). Pairing with \(v=(i\omega-L_{\rm ctmc})^{-1}a\) shows that the observed \(G_{\rm ctmc}(i\omega)\) has strictly positive real part on any nontrivial resolved subspace of that space. It cannot have a zero eigenvalue at any imaginary-axis frequency. The associated history symbol (H.9) has no such pole. This applies irrespective of detailed balance and to any deterministic lumping of the chain at stationarity. It also extends to a chain with several recurrent classes if one restricts to observed functions whose class means vanish; states of zero stationary weight play no role. This is an exact obstruction, distinct from two-time approximation.

Here is the controlled limiting behavior of the positive model in (P.2) when the original response does have a pole. Use exact lag data and the block duration \(T=Nh\) from §7.1. From (P.2) its resolvent is the rational matrix
\[
 \widetilde G_{h,N}(z)
      =\frac{h}{1+hz}\sum_{k=0}^{N-1}
                    (1-k/N) C(kh)(1+hz)^{-k} .                        \tag{P.13}
\]
If (P.1) holds, then for each compact subset of \(\{\operatorname{Re}z>-\gamma/4\}\),
\[
            \widetilde G_{h,N}(z)=G(z+1/T)+O(T^{-2}+\sqrt h),           \tag{P.14}
\]
uniformly for \(T\ge1\) and all sufficiently small \(h\), with \(N=T/h\) integral. The proof needs no derivative of \(C\). Put \(\zeta_h(z)=h^{-1}\log(1+hz)\) on the branch near \(1\), and \(w_T(t)=(1-t/T)_+\). On the compact set, \(|\zeta_h|\) is bounded, \(\zeta_h=z+O(h)\), and \(\operatorname{Re}\zeta_h\ge-\gamma/2\) for small \(h\). Up to the factor \((1+hz)^{-1}\), (P.13) is the left Riemann sum for \(e^{-\zeta_h t}w_T(t)C(t)\). The contribution to its error from changing \(e^{-\zeta_h t} w_T(t)\) within each interval is \(O(h)\) in integral norm, since its derivative away from the corner is bounded by a constant times \(e^{\gamma t/2}\) and \(C\) decays. This estimate also holds across the corner by the Lipschitz bound of the taper. The remaining contribution is bounded by a constant times
\[
            \int_0^\infty e^{\gamma t/2}
                         \min(\Lambda h,\ M(1+e^\gamma)e^{-\gamma t})\,dt
                     = O(\sqrt h);
\]
split at \(t=\gamma^{-1}\log(1/h)\), for \(0<h<1\). Replacing \(\zeta_h\) by \(z\) and the prefactor by one costs \(O(h)\), by integrability of \(e^{\gamma t/2}(1+t)\|C(t)\|\). Finally \(0\le e^{-t/T}-w_T(t)\le (t/T)^2/2\) for \(t\ge0\). Integrating this bound against \(e^{-\operatorname{Re}z t}\|C(t)\|\) yields (P.14).

Assume the original \(C\) is a compression of a contraction semigroup as in (H.10). Let \(z_0=i\omega\) be any zero of \(\det G\) in the continued domain (P.1) provides. The inverse is meromorphic there. The Laurent argument proving (M.4) used only (H.10) and continuation near the given zero; it does not use derivatives of \(C\) or a global strip free of other zeros. Thus the pole of the inverse at \(z_0\) is simple, with positive semidefinite residue \(R\) and \(\operatorname{ran}R=\ker G(z_0)\). Its determinant zero has order \(r=\operatorname{rank}R\): in the orthogonal splitting \(\operatorname{ran}R\oplus(\operatorname{ran}R)^\perp\), \(G(z_0)R=R G(z_0)=0\), so all but the lower diagonal block vanish at \(z_0\), and that lower block is invertible by the kernel identity. The upper Schur complement therefore equals \((z-z_0)R^{-1}+O((z-z_0)^2)\) on \(\operatorname{ran}R\), using \(R G'(z_0)u=u\) there. The block determinant proves the claimed order.

In a sufficiently small punctured disk about \(z_0\), \(\|G(z)^{-1}\|\le c/|z-z_0|\). By (P.14) the approximate inverse has poles associated to a cluster of exactly \(r\) determinant zeros counting multiplicity, at
\[
                            i\omega-\frac1T+O(T^{-2}+\sqrt h).        \tag{P.15}
\]
In detail, take the circle centered at \(z_0-1/T\) with radius \(2c\) times the error bound of (P.14), making it sufficiently small. On it the straight-line homotopy from \(G(z+1/T)\) to \(\widetilde G_{h,N}(z)\) is nonsingular by a Neumann bound. The argument principle gives the same determinant zero count inside. On a fixed small circle about \(z_0\) the same homotopy gives the same count, so there are no other local poles. The contour integral of the approximate inverse on that fixed circle converges to the contour integral of \(G^{-1}\). Thus the sum of the matrix residues in the cluster tends to \(R\) (we do not assert simple or individually positive approximate poles off the axis). On any other fixed compact set where the exact \(G\) is invertible, uniform convergence rules out spurious zeros eventually. Statements (P.14)–(P.15) are local in the continued frequency plane and do not assert that the exact symbol has finitely many poles on the whole axis under only (P.1). If \(h=O(T^{-4})\), the bias has leading order \(-1/T\) with \(O(T^{-2})\) remainder. This is a spectral consequence of the positive block refresh mechanism; it is not a property of every positive approximation method.

### 7.5. Genuine time-reversal-invariant hard cells of a Hamiltonian flow

Take a closed oriented surface of constant negative curvature, and its geodesic Hamiltonian \(\mathcal H=|\zeta|^2/2\) on \(T^*\Sigma\). Work on the compact unit cotangent energy surface with normalized Liouville measure. The flow is smooth and preserves this measure. The involution \(R(q,\zeta)=(q,-\zeta)\) preserves it and satisfies \(R\Phi_t=\Phi_{-t}R\). This is a microcanonical example; no mixing across energies is claimed.

First any finite partition of this energy surface into cells of positive measure with boundaries in finitely many compact smooth faces satisfies (P.1). For the Lipschitz estimate a changed cell over a time of length \(|s|\) requires the phase point to be within \(V|s|\) of the faces, with \(V\) a uniform bound for the speed. The measure of that tube is \(O(|s|)\). For \(f,g\) of unit norm in \(\ell^2(\pi)\), their supremum norms are at most \(\pi_{\min}^{-1/2}\); use stationarity in
\(\mathbb E[\overline{g(X_0)}(f(X_{t+s})-f(X_t))]\) to get the operator bound \(\Lambda |s|\) locally and extend it to all \(s\). For the exponential estimate use [Liv, Theorem 2.4], exponential decay of centered correlations at rate \(\sigma>0\) for \(C^1\) functions. Mollifying bounded piecewise Lipschitz functions across those faces at scale \(\alpha\) gives \(L^2\) error \(O(\sqrt\alpha)\) and \(C^1\) norms \(O(\alpha^{-1})\). Indeed the \(\alpha\)-tubes have volume \(O(\alpha)\) and the smoothed functions are uniformly bounded; on their complement use the piecewise Lipschitz error. Subtracting the mean preserves these bounds. Applying the mixing estimate to the smooth functions and using unitarity for the \(L^2\) errors gives \(O(\sqrt\alpha+e^{-\sigma t}\alpha^{-2})\); take \(\alpha=e^{-2\sigma t/5}\) for large \(t\). This proves (P.1) with constants controlled by the mixing and face geometry. The same reasoning applies to correlations between a cell function and any bounded piecewise Lipschitz function with such faces.

To produce the obstruction choose a small relatively compact flow box disjoint from its reflected box. This is possible because \(R\) has no fixed unit covector. It has coordinates \((s,y)\) with \(L=\partial_s\) and invariant volume \(ds\,d\nu(y)\), by invariance along the flow. Let \(Y\) be an interior transverse open set of positive mass with smooth boundary and let \(u(s)\) be the continuous tent of slopes \(1,-1\) on \((0,\ell),(\ell,2\ell)\), zero outside \([0,2\ell]\), placed strictly inside the flow box. Put
\[
          b_0(s,y)=u(s)\mathbf1_Y(y),\qquad
          b=b_0-b_0\circ R,\qquad a=Lb=Lb_0+(Lb_0)\circ R ,
                                                                         \tag{P.16}
\]
extending by zero. The functions \(b_0,b\) belong to \(D(L)\): ordinary one-dimensional integration along flow lines gives the \(L^2\) derivative of the continuous tent, with no contribution at the transverse sides. Equivalently integration in time of the \(L^2\) derivative gives the Koopman orbit difference, so strong continuity gives the generator limit. The formula for \(Lb\) uses \(LR=-RL\) on functions. The readout \(a\) has exactly three values \(-1,0,1\) on cells of positive measure and is even under \(R\), whereas \(b\) is odd. Its true conditional projection \(P=\mathbb E[\cdot\mid a]\) thus has \(Pb=0\). The means of \(a\) and \(b\) vanish. A short flow time crosses one of the jump slices of \(a\) on a set of volume at least a constant times time, using an interior transverse subset. Therefore \(\|U(t)a-a\|_2^2\ge c t\) for small positive \(t\), and \(a\notin D(L)\). Since \((PL)^*=L^*P\) has domain \(QH\oplus(PH\cap D(L))\), \(PL\) is not closable: finite-dimensional \(PH\cap D(L)\) is a proper subspace of \(PH\).

On the centered resolved space let \(G\) be as above. The correlations \(P(z-L)^{-1}b\) continue holomorphically to a strip about zero by the piecewise Lipschitz mixing estimate. The resolvent identity gives
\[
               G(z)a=P(z-L)^{-1}Lb=z\,P(z-L)^{-1}b
\]
in the open right half-plane. It follows that \(G(0)a=0\). Hence the exact inverse-response memory in (H.9) has a nonzero zero-frequency pole with residue whose range contains \(a\). In particular its exact symbol is not an instantaneous matrix plus an integrable memory kernel, and no finite irreducible continuous-time chain represents the exact observed response. The approximation nevertheless applies to this very observation, with the local stable pole cluster described by (P.15).

There is a stronger obstruction to the commonly used **reversible** continuous-time hidden model. In (P.16), \(c_a(t)=\langle a,C(t)a\rangle\) is real, continuous, initially strictly positive, and has integral \(\langle a,G(0)a\rangle=0\). Thus \(c_a(t_*)<0\) for some finite \(t_*\). In an ordinarily reversible hidden continuous-time Markov chain, its generator is self-adjoint on its stationary \(L^2\) space, so the autocorrelation of any real label function \(v\) is \(\|e^{tL_{\rm ctmc}/2}v\|^2\ge0\). This holds for any number of hidden states and any finite stationary partition. Consequently no such reversible surrogate with the same stationary cell weights can approach the exact conditional propagator with error below \(-c_a(t_*)/\|a\|^2>0\) in all-time operator norm. On the other hand, reversal of the Hamiltonian flow with this even label gives \(C(t)=C(t)^*\). The positive model of §7.1 can therefore use (P.5), whose stationary label path law is itself time-reversal invariant by the label-fixing involution, without asserting ordinary hidden detailed balance or equality of the two path laws. Its all-time resolved error can be made as small as prescribed.

## 8. Scope and relation to prior work

The main distinction is between three objects: a microscopic orthogonal generator, an ordinary identity using the original closed microscopic output, and an exact causal equation on the observed histories. Generation alone does not give the identity, and the history equation does not assert that either natural graph generates. Theorem 2 does not classify smooth critical readouts, stratified or noncompact observations, or even all constant-rank immersions with self-overlap. We give no generic Morse or fold classification and no classification of the lifetime before a graph-domain failure. The admissibility condition of Theorem 1 is an abstract criterion for all initial data; the constructive Sobolev result is not an all-\(L^2\) output bound. Theorem 4 tests an individual residual for the original Bochner formula, not membership in \(D(\overline{PL})\) alone. It requires closability, whereas Theorem 3 does not. Its feedback construction still uses the original generator, rather than recovering it from measurements.

**Orthogonal evolution and domain.** Givon, Hald and Kupferman [GHK] already give an abstract compression obstruction, a finite-rank theorem and weak existence for more general projections. Widder [W] gives weak existence for the maximum graph under domain density hypotheses and a regularity-restricted uniqueness statement; [WG, Theorem V.4] gives a distinct strong result in Gaussian product coordinates. Widder and Schilling [WS, §II.3 and §IV.1] state the raw-domain and Dyson formulations and give an unbounded perturbation example, not a counterexample with both natural graphs and an actual residual. The full-line derivative with a Heaviside projection in [WZS, Example 3.11] already separates the two graphs. In §5.1 the interval ends of the orthogonal sector arise from an actual conditional projection on a smooth compact Gibbs flow; neither graph generates. Section 5.2 is a different obstruction with **equal** graphs and graph-smooth output. The sufficient route using Ball's variation of constants in [WZS, §6, (6.2); Ball] presumes a solution of the forced equation in the ambient space in Ball's sense. In §5.2 this fails with the bulk output by (F.4); there is no contradiction with that route. The boundary-form method [KMN] and dissipative feedback [KZ] are classical. The manuscript derives the admissible active traces from the observation and gives the original-domain and single-datum tests, rather than imposing boundary conditions or claiming to invent passive feedback.

**Memory and rollout.** Correlation-based inversion, Volterra equations and auxiliary states are established [Zw; Mori; WS, §III.2; LBL]. Separating characteristic-root modes from an integrable remainder has a classical antecedent [JW]; the simple-pole positive-residue argument is standard positive-real theory [GLO, Theorem 3.7(c)] and is included here. Section 6 identifies the effect of imaginary-axis zeros of the exact resolved response on the solution of the memory-cutoff model. Zhu, Dominy and Venturi [ZDV, §3.3] give estimates for truncating the memory integral, including convergence with the retained lag approaching a fixed horizon. Ishizaka [Is, Theorem 4.6] gives finite-horizon solution stability for perturbed kernels. The bound (M.12) is instead a fixed positive lower bound in moving windows after arbitrarily long cutoff, while (M.9) controls uniform rollout when all persistent modes are retained. Appendix A's poles are inverse projected-response poles, not Ruelle resonances of the geodesic flow [DFG]. It concerns smooth scalar Mori readouts. The three-cell example treats genuine conditional expectation under Lipschitz and exponential bounds only. It does not assert the six-derivative hypothesis, an ordinary microscopic output, or any global pole count or cutoff dichotomy at that lower regularity. The geodesic results are on a fixed energy shell, not mixing over energies.

**Positive completion and its convergence.** Independent refresh of finite words and the triangular same-word window are familiar from block resampling [Ku; PW]; Poisson uniformization and the elementary bounds used in §7 are not new. Aristoff, Johnson and Perez [AJP, Appendix D] give exact renewal equations for a decorrelation-defined jump process rather than a uniform positive two-time approximation for the original labels. Reversible hidden-state modeling [NWPP] and exact completion with a separate minimum positive dimension question [Ch] are also established. Section 7 gives a particular positive causal model with certified all-time error for the unchanged labels, and a local one-sided matrix pole displacement for that model. This is not a new scalar bootstrap bias formula, a minimal positive dimension result, or a claim about all positive models. The word certificate requires the exact stationary marginal and independently drawn blocks in its sampled form. It certifies two-time accuracy, not poles from noisy finite data or samples of one arbitrarily dependent trajectory. The exact-lag pole statement is local and fixes multiplicity and total residue, not the individual simplicity, sign or number of poles off its small disk. The filtered-history convergence is strong in weighted \(L^2\), with the explicit estimate on the displayed Sobolev inputs, not full operator-norm convergence of unfiltered memory. No identity of multi-time path laws, uniform approximation of arbitrary unresolved initial states, infinite-dimensional finite-state approximation, or empirical modeling accuracy is asserted.

There is no claim of exhaustive priority. The results are separate statements with the explicit hypotheses above.

## References

- **[Zw]** R. Zwanzig, [Memory Effects in Irreversible Thermodynamics](https://journals.aps.org/pr/abstract/10.1103/PhysRev.124.983), *Phys. Rev.* 124 (1961), 983–992.
- **[Mori]** H. Mori, [Transport, Collective Motion, and Brownian Motion](https://doi.org/10.1143/PTP.33.423), *Prog. Theor. Phys.* 33 (1965), 423–455.
- **[GHK]** D. Givon, O. H. Hald and R. Kupferman, [Existence proof for orthogonal dynamics and the Mori–Zwanzig formalism](https://doi.org/10.1007/BF02786691), *Israel J. Math.* 145 (2005), 221–241. [Author text, §§3–5](https://www.ma.huji.ac.il/~razk/iWeb/My_Site/Publications_files/GHK03.pdf#page=8).
- **[WS]** C. Widder and T. Schilling, [Generalised Langevin Dynamics: Significance and Limitations of the Projection Operator Formalism](https://arxiv.org/html/2604.20453v4), arXiv:2604.20453v4, §§II.3, III.2, IV.1.
- **[W]** C. Widder, [Mori–Zwanzig formalism: An existence proof for weak solutions of the orthogonal dynamics equation](https://arxiv.org/html/2607.25855v3), arXiv:2607.25855v3, (7), Theorem II.5, Lemmas III.1–III.2, §IV.
- **[WG]** C. Widder, [Existence and Uniqueness Proof for the Transport Equation and the Orthogonal Dynamics Equation for Zwanzig's Projection on Gaussian Spaces: A Vanishing Viscosity Method](https://arxiv.org/html/2610.18647v3), arXiv:2610.18647v3, Theorem V.4.
- **[WZS]** C. Widder, J. Zimmer and T. Schilling, [On the generalized Langevin equation and the Mori projection operator technique](https://arxiv.org/html/2503.20457v6), arXiv:2503.20457v6, Example 3.11, §6 and Appendix A.
- **[Ball]** J. M. Ball, [Strongly continuous semigroups, weak solutions, and the variation of constants formula](https://doi.org/10.1090/S0002-9939-1977-0442748-6), *Proc. Amer. Math. Soc.* 63 (1977), 370–373.
- **[RS]** M. Reed and B. Simon, [Methods of Modern Mathematical Physics II: Fourier Analysis, Self-Adjointness](https://shop.elsevier.com/books/ii-fourier-analysis-self-adjointness/reed/978-0-08-092537-0), Academic Press, 1975, Theorem X.37.
- **[EN]** K.-J. Engel and R. Nagel, [One-Parameter Semigroups for Linear Evolution Equations](https://doi.org/10.1007/b97696), Springer, 2000, in particular Theorem III.4.8.
- **[Weiss]** G. Weiss, [Admissible observation operators for linear semigroups](https://doi.org/10.1007/BF02788172), *Israel J. Math.* 65 (1989), 17–43.
- **[KZ]** M. Kurula and H. Zwart, [Feedback theory extended for proving generation of contraction semigroups](https://ris.utwente.nl/ws/files/22414682/Kurula_Zwart_feedback.pdf), *J. Evol. Equ.* 16 (2016), 617–647, Theorems 1.1–1.2.
- **[KMN]** M. Kramar Fijavž, D. Mugnolo and S. Nicaise, [Linear Hyperbolic Systems on Networks: Well-posedness and qualitative properties](https://arxiv.org/html/2003.08281v2), *ESAIM Control Optim. Calc. Var.* 27 (2021), 7, §3 and Appendix C.
- **[LBL]** H. Lei, N. A. Baker and X. Li, [Data-driven parameterization of the generalized Langevin equation](https://pmc.ncbi.nlm.nih.gov/articles/PMC5167214/), *PNAS* 113 (2016), 14183–14188, (3)–(7) and (11).
- **[JW]** G. S. Jordan and R. L. Wheeler, [Weighted \(L^1\)-remainder theorems for resolvents of Volterra equations](https://doi.org/10.1137/0511079), *SIAM J. Math. Anal.* 11 (1980), 885–900.
- **[GLO]** C. Guiver, H. Logemann and M. R. Opmeer, [Transfer functions of infinite-dimensional systems: positive realness and stabilization](https://link.springer.com/article/10.1007/s00498-017-0203-z), *Math. Control Signals Syst.* 29 (2017), 20.
- **[ZDV]** Y. Zhu, J. M. Dominy and D. Venturi, [On the estimation of the Mori–Zwanzig memory integral](https://arxiv.org/pdf/1708.02235v3), §3.3 and Theorem 3.3.
- **[Is]** H. Ishizaka, [Stable Reduction of Unresolved Dynamics: An Operator-Theoretic Framework](https://arxiv.org/html/2608.15262v1), arXiv:2608.15262v1, Theorem 4.6.
- **[Liv]** C. Liverani, [On contact Anosov flows](https://annals.math.princeton.edu/wp-content/uploads/annals-v159-n3-p06.pdf), *Ann. of Math.* 159 (2004), 1275–1312, Theorem 2.4.
- **[DFG]** S. Dyatlov, F. Faure and C. Guillarmou, [Power spectrum of the geodesic flow on hyperbolic manifolds](https://arxiv.org/abs/1403.0256), *Anal. PDE* 8 (2015), 923–1000.
- **[II]** A. Ichino and T. Ikeda, [On the periods of automorphic forms on special orthogonal groups and the Gross–Prasad conjecture](https://www.math.kyoto-u.ac.jp/~ikeda/gp.pdf#page=49), author version, §11, p. 49.
- **[Ku]** H. R. Künsch, [The Jackknife and the Bootstrap for General Stationary Observations](https://doi.org/10.1214/aos/1176347265), *Ann. Statist.* 17 (1989), 1217–1241.
- **[PW]** D. N. Politis and H. White, [Automatic Block-Length Selection for the Dependent Bootstrap](https://public.econ.duke.edu/~ap172/Politis_White_2004.pdf), *Econometric Rev.* 23 (2004), 53–70, §3 and Theorem 3.1.
- **[Hf]** W. Hoeffding, [Probability inequalities for sums of bounded random variables](https://doi.org/10.1080/01621459.1963.10500830), *J. Amer. Statist. Assoc.* 58 (1963), 13–30.
- **[AJP]** D. Aristoff, M. Johnson and D. Perez, [Arbitrarily accurate, nonparametric coarse graining with Markov renewal processes and the Mori–Zwanzig formulation](https://www.math.colostate.edu/~aristoff/MRP_MZ.pdf), *AIP Adv.* 13 (2023), 095131, Appendix D.
- **[NWPP]** F. Noé, H. Wu, J.-H. Prinz and N. Plattner, [Projected and hidden Markov models for calculating kinetics and metastable states of complex molecules](https://arxiv.org/abs/1309.3220), *J. Chem. Phys.* 139 (2013), 184114, Appendix A.
- **[Ch]** M. V. Churilov, [Predictive Holonomy and Minimal Completion of Coarse Dynamics](https://arxiv.org/html/2610.13951v1), arXiv:2610.13951v1, §§V, VIII.1, IX.

## Appendix A. One smooth scalar Mori readout with a prescribed persistent spectrum

Fix one closed oriented surface \(\Sigma\) of constant curvature \(-1\), and its geodesic flow on \(S^*\Sigma\), the level \(\mathcal H=|\zeta|^2/2=1/2\) in the canonical symplectic cotangent bundle. Identify it with \(T^1\Sigma\) using the metric. The normalized Liouville law is base area times uniform angular measure at each point. The Koopman group is unitary, with generator \(L\); write \(A=-iL\) for the self-adjoint frequency operator.

We first build a smooth real mean-zero seed with strictly positive spectral density everywhere. Let \(m\ge1\) be an integer and take a nonzero holomorphic \(m\)-differential on \(\Sigma\), for example the \(m\)-th power of a nonzero holomorphic one-form. Evaluate it on \(m\) copies of the unit tangent to get a complex function \(b_{\rm hol}\). Its average over each angular circle is zero. To compute its normalized correlation, lift the base point and choose a disk isometry taking it to zero. Write the differential as \(F(w)(dw)^m\), \(F\) holomorphic in the disk. If the initial direction is \(\theta\), the geodesic is \(w=r e^{i\theta}\), \(r=\tanh(t/2)\), with complex velocity \((1-r^2)e^{i\theta}/2\). Averaging
\(\overline{b_{\rm hol}(0,\theta)}\,b_{\rm hol}(\Phi_t(0,\theta))\)
over \(\theta\) uses \(\frac1{2\pi}\int F(re^{i\theta})d\theta=F(0)\). It gives the initial squared angular norm times \((1-r^2)^m\). The same computation without the conjugation is zero, because \(e^{2im\theta}F(re^{i\theta})\) has no constant coefficient. Thus the normalized real part \(b_0\) (norm one) has correlation
\[
    \langle b_0,U(t)b_0\rangle=\operatorname{sech}^{2m}(t/2),\qquad
    \rho_m(\lambda)=\frac{2^{2m}|\Gamma(m+i\lambda)|^2}{2\pi\,\Gamma(2m)}>0  \tag{A.1}
\]
as its spectral density for \(A\). The transform is the beta integral with \(u=e^t\); the density integrates to one. Every time derivative of the correlation is bounded by a constant times \(e^{-m|t|}\). The coefficient itself is classical: Ichino and Ikeda [II], §11, author-version p. 49 immediately before the proof of Proposition 7.1, use \(\cosh(u)^{-\kappa}\) for the normalized lowest-weight coefficient at \(\operatorname{diag}(e^u,e^{-u})\). This matrix sends \(i\) to \(e^{2u}i\) in the curvature \(-1\) upper half-plane, so unit-speed time \(t\) corresponds to \(u=t/2\); an \(m\)-differential has weight \(\kappa=2m\) in this convention. Thus their coefficient has exactly the normalization in (A.1). The angular computation above is a direct derivation, not a new matrix-coefficient formula.

Let \(\omega_1<\cdots<\omega_N\) be the prescribed distinct real frequencies and \(p(\lambda)=\prod_{j=1}^N(\lambda-\omega_j)\). An empty list is allowed: take \(a=b_0\), and its strictly positive density excludes all zeros. For a nonempty list choose interlacing centers
\[
         b_0^{\rm c}<\omega_1<b_1^{\rm c}<\cdots<
                                \omega_N<b_N^{\rm c}.
\]
Use symmetric centers when the target list is symmetric; no equal spacing is required. For \(\delta>0\), let \(f_{j,\delta}\) be the positive Gaussian \(\exp[-(\lambda-b_j^{\rm c})^2/(2\delta^2)]\) normalized in \(L^2(\rho_m\,d\lambda)\). We claim there are positive weights \(w_j\), \(\sum w_j=1\), for sufficiently small \(\delta\), so that
\[
 \begin{split}
       F_\delta(\lambda)&=\sum_{j=0}^N \sqrt{w_j}\,f_{j,\delta}(\lambda),\\
       \int_{\mathbb R} p(\lambda)\lambda^k F_\delta(\lambda)^2
                   \rho_m(\lambda)\,d\lambda&=0,\qquad 0\le k<N. 
 \end{split}                                                              \tag{A.2}
\]
The weights can be proved to exist without exact delta packets. At \(\delta\downarrow0\) the diagonal packet integrals converge to \(p(b_j^{\rm c})(b_j^{\rm c})^k\), by rescaling each Gaussian about its center and using the positive continuous density. The cross terms tend to zero: completing the square gives an exponentially small factor in \(1/\delta^2\) for distinct centers, whereas each normalization is of order \(\sqrt\delta\). This works with every fixed polynomial in (A.2). Consequently the moment map and its \(w\)-derivatives converge uniformly near a strictly positive weight vector to
\(\sum_j w_j p(b_j^{\rm c})(b_j^{\rm c})^k\). Its \(N\) rows have rank \(N\) by the Vandermonde matrix. A positive null vector is
\[
           w_j^0 \ \propto\
           \frac{1}{p(b_j^{\rm c})\,\prod_{\ell\ne j}(b_j^{\rm c}-b_\ell^{\rm c})}.
\]
The two factors have the same sign by interlacing, and the null identities follow by taking the highest coefficient in Lagrange interpolation of the monomials of degrees \(k<N\) on those \(N+1\) centers. Normalize to \(\sum_j w_j^0=1\). Adding the sum equation makes the limiting linear Jacobian invertible. More explicitly, subtract the perturbed moment and sum residual multiplied by the inverse of this fixed Jacobian, obtaining a contraction on a sufficiently small ball about \(w^0\) for every sufficiently small \(\delta\); the residual tends to zero at the center and the derivative of that fixed-point map tends to zero throughout the ball. Its unique fixed point gives (A.2) and the weights remain positive. If the target set and centers are symmetric, reflecting the weights preserves all the equations (each moment gains the sign \((-1)^{N+k}\)), so that local uniqueness gives symmetric weights.

Set, up to normalization,
\[
                            a=p(A) F_\delta(A)b_0.                        \tag{A.3}
\]
This is a genuine smooth readout on the same fixed Hamiltonian manifold for every target list. Each Gaussian spectral multiplier is convolution of the Koopman orbit with a complex-modulated Gaussian in time. On a compact smooth flow, the growth of each fixed \(C^k\) norm of composition is at most exponential in \(|t|\) (differentiate the flow ordinary differential equation and use induction), so that this superexponentially weighted integral is smooth in all spatial orders. The polynomial is a finite differential operator. The mean is zero since the starting vector is mean-zero. For a symmetric frequency set and centers, \(F_\delta\) is even, and complex conjugation intertwines \(A\) with \(-A\). The readout in (A.3) is real if \(N\) is even and becomes real after multiplying by \(i\) if \(N\) is odd. Neither multiplying by this phase nor normalizing changes its probability spectral measure.

The scalar spectral density is, for a positive normalizer \(Z\),
\[
            \rho_a(\lambda)=Z^{-1}p(\lambda)^2 F_\delta(\lambda)^2
                                  \rho_m(\lambda).                         \tag{A.4}
\]
It is positive except at the prescribed points, where it has quadratic zeros. Its correlation and all time derivatives decay at rate \(m\): a product \(f_{j,\delta} f_{\ell,\delta}\) is a shifted Gaussian times a constant, so this part is convolution in time of (A.1) with a modulated Gaussian. The factors \(p^2\) and differentiation in time only insert finitely many time derivatives of (A.1). Each such derivative decays at rate \(m\), and the Gaussian convolution preserves the rate. By choosing \(m\) large one obtains any prescribed rate, with no bound asserted on the constants of the derivatives as the target set or \(m\) varies.

Let \(P\) now be the rank-one Mori projection onto \(a\). For \(G(z)=\int (z-i\lambda)^{-1}\rho_a(\lambda)d\lambda\), the real part on the imaginary axis is \(\pi\rho_a(\omega)\) at \(i\omega\), by the Poisson approximate identity. Thus there is no zero off the target list. At \(\omega=\omega_j\) the integrand has an ordinary limit in the integral (quadratic density zero), and
\[
 G(i\omega_j)=0,\qquad
 G'(i\omega_j)=\int_{\mathbb R}
                      \frac{\rho_a(\lambda)}{(\lambda-\omega_j)^2}\,d\lambda>0.  \tag{A.5}
\]
For the first equation, the limiting integral is a constant imaginary multiple of \(\int p[p/(\lambda-\omega_j)]F_\delta^2\rho_m\), zero by (A.2) since the quotient has degree \(N-1\). The derivative follows by domination by \(\rho_a/(\lambda-\omega_j)^2\). The residues are the positive reciprocals in (A.5). In particular a single smooth scalar readout can force arbitrarily many exact persistent real-frequency modes. The underlying flow, dimension of the readout, and any desired exponential rate for the scalar correlation do not bound their number.

For a direct check in the one-mode case \(\omega=0\), one can simply take the normalized \(a=Lb_0/\|Lb_0\|\). Its correlation is \(-C_{b_0}''/\|Lb_0\|^2\) and its zero-frequency memory residue is \(\|Lb_0\|^2=m/2\). The orthogonal mode is \(b_0\) because \(PLb_0=Lb_0\). This simple derivative example is not the arbitrary-spectrum construction: a zero of the spectral density at a nonzero frequency alone does not imply a pole; the additional Cauchy-transform condition is essential.

## Appendix B. Reproducible finite checks

Neither program is needed as an unproved step. The arguments for graph domains, nonzero distributional flux and approximation asymptotics are analytic. These are two dependency-free checks of the finite identities on which concrete instances of the arguments are based. Save each code block as a plain UTF-8 JavaScript file and run with Node.js. All comparisons are exact integer equalities or inequalities, with denominators cleared.

### B.1. Sheet identities and crossing margins

Run `node verify-mz-sheets-v1.js`. The routine checks the two equal-weight label projections, the compressed active speeds and stationary directions, the common active trace coefficient, the original residual split, and the nonzero flux vector orthogonal to the common resolved line. Each residual space has dimension two since there is one sum constraint over its triple and the singleton vanishes. Their intersection has dimension one because \(x_3=x_4=0,\ x_1+x_2=0\); the common resolved line follows from equality of the three coordinates on each triple. Thus the tested basis and trace coefficients exhaust the finite data in (F.1)–(F.4). In §5.1 the lower and upper displacement bounds for the displayed example follow from \(1/2\le\sin p\le1\) on the stated \(p\)-band; the last check compares the rational distances only, not a numerical trajectory.

```javascript
"use strict";
const eq = (a,b,msg) => {
  if (Array.isArray(a)) {
    if (!Array.isArray(b) || a.length !== b.length) throw Error(msg);
    a.forEach((v,i) => eq(v,b[i],msg));
  } else if (a !== b) throw Error(msg + ": " + a + " !== " + b);
};
const b = (...v) => v.map(BigInt);
const dot = (u,v) => u.reduce((s,z,i) => s+z*v[i],0n);
const mul = (k,v) => v.map(x => k*x);
const minus = (u,v) => u.map((z,i) => z-v[i]);
const plus = (u,v) => u.map((z,i) => z+v[i]);
const zero=b(0,0,0,0), one=b(1,1,1,1);
const V=b(3,6,-2,-2), Vr = x => x.map((z,i) => V[i]*z);
const r=[b(4,-5,1,0),b(4,-5,0,1)];
const n=[b(2,1,-3,0),b(2,1,0,-3)];
const triples=[[0,1,2],[0,1,3]], common=b(1,-1,0,0);
// Q3(x) is 3Qx, on unweighted coordinates (uniform weights cancel).
const Q3 = (j,x) => {
  const t=triples[j], s=t.reduce((a,i) => a+x[i],0n);
  return x.map((z,i) => t.includes(i) ? 3n*z-s : 0n);
};
for (let j=0;j<2;j++){
  const s="side " + j;
  for(let i=0;i<4;i++){
    const e=zero.map((_,k) => k===i ? 1n : 0n);
    eq(Q3(j,Q3(j,e)),mul(3n,Q3(j,e)),s+" idempotent Q");
  }
  eq(Q3(j,r[j]),mul(3n,r[j]),s+" r in K");
  eq(Q3(j,n[j]),mul(3n,n[j]),s+" n in K");
  eq(dot(r[j],r[j]),42n,s+" r norm squared");
  eq(dot(n[j],n[j]),14n,s+" n norm squared");
  eq(dot(r[j],n[j]),0n,s+" r,n orthogonal");
  eq(Q3(j,Vr(r[j])),mul(14n,r[j]),s+" active speed 14/3");
  eq(Q3(j,Vr(n[j])),zero,s+" stationary kernel");
  eq(Q3(j,common),mul(3n,common),s+" common trace");
  eq(14n*dot(common,r[j]),3n*dot(r[j],r[j]),s+" trace coefficient 3/14");
  // 21 Q V 1 = 7 Q3 V 1 = -10 r + 27 n.
  eq(mul(7n,Q3(j,Vr(one))),plus(mul(-10n,r[j]),mul(27n,n[j])),s+" residual split");
  eq(Q3(j,one),zero,s+" common resolved constant");
}
const flux=Vr(minus(r[1],r[0]));
eq(flux,b(0,0,2,-2),"nonzero flux");
eq(dot(flux,one),0n,"flux invisible to common resolved line");
// §5.1 stated data: x in (1/64,2/64), min shift 4/64,
// max shift <= 8/64, on an interval of length 64/64.
if (!(0n<1n && 1n<2n && 2n<4n && 4n<=8n && 8n<32n))
  throw Error("one-crossing margins");
console.log("PASS sheet data, interface flux, rank-change crossing margins");
```

### B.2. Positive words, stationarity and the reversible option

Run `node verify-mz-block-v1.js`. For an exact replay of (P.2)–(P.5), use two labels of weights \(1/2,1/2\) and three phases, \(h=1\). The parent at integer ticks has a stationary marginal \(1/2,1/2\), stay probability \(3/4\), and centered correlation \(2^{-k}\). It is also the integer sample of the symmetric two-state continuous-time chain with flip rate \((\log 2)/2\), since the nonconstant eigenvalue of that generator is \(-\log 2\). The six-word compression matches the feature means exactly; reversing and averaging recovers the symmetric word weights. The test works with integer tick matrices before the Poisson clock. It checks stationarity, centered marginals in every phase, the same-word taper and the label-fixing hidden involution. For \(k\ge3\) any phase has refreshed at least once, giving zero correlation by independence and the centered phase marginals, so no infinite tick table is needed. The three nonzero coefficients thereby give the continuous-time conditional response \(e^{-t}(1+t/3+t^2/24)\). This simple example validates the algebra and is not the hard-cell geodesic example or a numerical proof of its pole. The proofs for arbitrary feature spaces, the local pole displacement and the Hamiltonian detailed-balance obstruction are in §§7.1, 7.4 and 7.5.

```javascript
"use strict";
const eq = (a,b,msg) => { if(a!==b) throw Error(msg+": "+a+" !== "+b); };
const D=32n, N=3;
const label=(w,i) => (w & (1<<(N-1-i))) ? 1n : -1n;
const rev = w => ((w&1)<<2)|(w&2)|((w&4)>>2);
const parent = Array.from({length:8},(_,w) => {
  let p=1n;
  for(let i=0;i<N-1;i++) p*=label(w,i)===label(w,i+1) ? 3n : 1n;
  return p; // stationary word probability p/32 under flip probability 1/4
});
const sparse=[9n,6n,1n,0n,0n,1n,6n,9n];
const symmetric=sparse.map((p,w) => (p+sparse[rev(w)])/2n);
parent.forEach((p,w) => eq(p,symmetric[w],"exact symmetrization"));
const verify = (weights,reversal) => {
  eq(weights.reduce((s,z) => s+z,0n),D,"word mass");
  for(let i=0;i<N;i++)
    eq(weights.reduce((s,z,w) => s+z*label(w,i),0n),0n,"every phase centered");
  for(let k=1;k<N;k++) {
    let s=0n;
    for(let w=0;w<8;w++) for(let i=0;i<N-k;i++)
      s+=weights[w]*label(w,i)*label(w,i+k);
    eq(s*(2n**BigInt(k)),D*BigInt(N-k),"lag feature k="+k);
  }
  const st=[];
  weights.forEach((p,w) => { if(p>0n) for(let i=0;i<N;i++) st.push({p,w,i}); });
  const M=st.map(a => st.map(c => a.i<N-1 ?
      ((c.w===a.w && c.i===a.i+1) ? D : 0n) :
      ((c.i===0) ? c.p : 0n))); // tick matrix S=M/D
  M.forEach(row => eq(row.reduce((s,z)=>s+z,0n),D,"row sum"));
  st.forEach((c,j) => eq(st.reduce((s,a,i)=>s+a.p*M[i][j],0n),D*c.p,"stationary"));
  if (reversal) {
    const J=st.map(a => st.findIndex(c => c.w===rev(a.w) && c.i===N-1-a.i));
    st.forEach((a,i) => {
      eq(J[J[i]],i,"involution");
      const b=st[J[i]];
      eq(a.p,b.p,"reversal stationary weights");
      eq(label(a.w,a.i),label(b.w,b.i),"reversal fixes readout");
      st.forEach((c,j) => eq(a.p*M[i][j],c.p*M[J[j]][J[i]],"reversed stationary flux"));
    });
  }
  const f=st.map(a=>label(a.w,a.i));
  let v=f.slice();
  for(let k=0;k<=2*N;k++){
    const numer=v.reduce((s,z,i)=>s+st[i].p*f[i]*z,0n);
    const denom=BigInt(N)*D**BigInt(k+1);
    eq(numer*BigInt(N)*2n**BigInt(k),denom*BigInt(Math.max(N-k,0)),"taper lag "+k);
    v=M.map(row=>row.reduce((s,m,j)=>s+m*v[j],0n));
  }
  return st.length;
};
eq(verify(sparse,false),18,"six-word sparse state count");
eq(verify(symmetric,true),24,"symmetric word state count");
console.log("PASS stationarity, finite tick taper, and label-fixing hidden reversal");
```
