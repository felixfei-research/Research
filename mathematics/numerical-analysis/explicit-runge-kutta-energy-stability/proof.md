See the [revised paper](proof.pdf) for the current proof.

# Energy stability and the order of explicit Runge–Kutta methods

**Felix Dongting Fei**  
December 17, 2026; revised December 24, 2026

**Abstract.** For an autonomous, locally Lipschitz semibounded field and a fixed initial state, ordinary explicit Runge--Kutta methods can have arbitrarily high order and still dissipate energy for all sufficiently small steps. If the step restriction must be uniform under a bound on the state Lipschitz constant, the maximum order is four. Four is also the maximum for pointwise nonautonomous semibounded problems: every tableau of higher order fails along a sequence of steps for one fixed jointly \(C^1\) field and initial state. A ten-stage fourth-order tableau attains the uniform bound without temporal regularity. The companion Python script checks its finite rational calculations.

Part I proves unbounded pointwise autonomous order and the uniform-autonomous comparison. Part II proves the uniform Gram criterion and the fixed-field nonautonomous obstruction. Part III supplies the fourth-order tableau. Equation numbers are local to each part.

## Part I: The order of energy-stable explicit Runge–Kutta for autonomous problems depends on the step-size quantifier


### 1. Statements and exact scope

On a real Hilbert space H, an autonomous field f is semibounded when \(\langle x,f(x)\rangle \le 0\) for all x. Energy is the ordinary squared norm. We use ordinary real fixed-coefficient explicit Runge–Kutta methods with the usual row-sum abscissas, no relaxation, modified update, step rejection or implicit solve.

**Theorem A (the Ranocha–Ketcheson pointwise question).** For every integer \(k\ge 1\) there is such an explicit method of classical order exactly \(2k+1\). For every locally Lipschitz semibounded autonomous f and every fixed initial state u, there is an \(h_{0}(f,u)>0\) such that every step from that same u of length \(0<h\le h_{0}\) has nonincreasing energy. The inequality is strict for all sufficiently small h if \(f(u)\ne 0\); if \(f(u)=0\) the method fixes u exactly. The tableau and number of stages depend on k alone. Thus the classical order in this pointwise formulation is unbounded, even asking that the one formula work in all real Hilbert spaces.

**Theorem B (uniform CFL and a middle quantifier).** If the threshold must hold uniformly over autonomous Lipschitz semibounded fields and initial states under \(h\,\operatorname{Lip}(f)\le\rho\) for some fixed \(\rho >0\), the maximal classical order is four. In fact, for a standard real explicit tableau of order at least two and any given \(h,L>0\), stability on every autonomous f with \(Lip(f)\le L\) in every real Hilbert space is equivalent to stability on all time-dependent semibounded equations with each state slice Lipschitz with constant at most L (no time regularity requirement in the latter positive result). Every violation of the tableau criterion in Part II at hL is detected by a compactly supported smooth autonomous field in finite dimension. Moreover, for every such tableau of order at least five, there is one compactly supported globally \(C^{1}\) autonomous semibounded field, as small in \(C^{1}\) norm as prescribed, and \(h_n\downarrow 0\), such that energy grows from initial states \(u_n\) on a common sphere converging to \(u_\infty \). It is essential that \(u_n\) may vary: this does not conflict with Theorem A.

[Ranocha–Ketcheson, SIAM J. Numer. Anal. 58 (2020), 3382–3405, §2.1 Definition 2.3 and §6](https://arxiv.org/html/1909.13215#S2.SS1) explicitly allow the step restriction to depend on f, \(u_{0}\) and the method, and ask about fourth or higher order, at least in the autonomous setting. They do not impose a uniform Lipschitz-only threshold in that definition. Their §4 already works with a Lipschitz class in Theorem 4.1 and uses analyticity in some higher-order examples. Theorem A includes both regularity classes. Its classical order has the conventional smooth-problem meaning; the stability proof requires no derivatives of f. These are one-step results, not a claim that one threshold can be used along an arbitrary numerical trajectory or that the many-stage construction is efficient.

### 2. A polynomial-damping implicit comparison method

Let \(s=2k\). Let \(c_i\in (0,1)\) and \(b_i>0\) be the s-point Gauss–Legendre nodes and weights on [0,1], \(B=\operatorname{diag}(b)\), \(\ell_i\) the cardinal polynomials of these nodes, and
$$
(A_G)_{ij}=\int_0^{c_i}\ell_j(t)\,dt,\qquad
V=\operatorname{span}\{1,c,\ldots,c^{k-1}\}\subset\mathbb R^s,\qquad
P=\operatorname{proj}_{V^\perp}.
$$
Here \(c^j\) denotes componentwise powers, \(1=c^0\), and the projection is Euclidean, not B-orthogonal. Set
$$
A=A_G+\tfrac12 B^{-1}P,\qquad M=BA+A^\top B-bb^\top.
\tag{1}
$$
The two properties needed simultaneously are
$$
A c^j=c^{j+1}/(j+1)\quad(0\le j<k),\qquad M=P.
\tag{2}
$$
For the first, the Gauss collocation integral is exact on each such polynomial, and the correction vanishes on V. In particular \(A1=c\). For the second write \(F_j(t)=\int_0^t\ell_j(x)\,dx\), of degree at most s. The Gauss rule is exact on \((\ell_i F_j+F_i\ell_j)\), of degree at most \(2s-1\). Its integral is \(F_i(1)F_j(1)=b_ib_j\). This proves \(BA_G+A_G^\top B=bb^\top\), and the correction contributes P because \(P=P^\top\). In particular, the implicit comparison scheme is algebraically stable and P is positive definite on the entire complement of V.

This implicit method has classical order at least \(2k+1\). Indeed, for \(1\le j\le k\), apply \(BA+A^\top B=bb^\top+P\) to \(c^{j-1}\) and use (2) to get
$$
A^\top Bc^{j-1}=B(1-c^j)/j .
$$
These are the classical \(C(k)\) and \(D(k)\) assumptions, while Gaussian quadrature gives \(B(2s)\). Butcher's simplifying-assumption theorem (the bounds \(p\le 2k+2\) and \(p\le \)\(2k+1\)) yields the claimed order. The order is exactly \(2k+1\): start y,z at zero and use the smooth test system
$$ y'=t^k,\qquad z'=t^k\big(y-t^{k+1}/(k+1)\big). $$
Then exact z is zero. The numerical internal y-values are \(h^{k+1}Ac^k\). Gauss collocation integrates \(t^k\) exactly on \([0,c_i]\), since \(k\le s-1\). Consequently the numerical z update is exactly
$$ \tfrac12 h^{2k+2}(c^k)^\top P c^k>0. \tag{3} $$
The positivity follows because on \(s=2k\) distinct nodes a degree-k monomial cannot coincide with a polynomial of degree at most \(k-1\). By the usual autonomous extension \(t'=1\), this test also identifies the exact classical order on smooth autonomous problems; that extension concerns order, not semiboundedness.

### 3. Strict, quantitative dissipation from a fixed initial state

Fix H,f,u as in Theorem A, put \(v=f(u)\), and temporarily suppose \(v\ne 0\). At sufficiently small h the comparison stages
$$ Y_i=u+h\sum_j a_{ij}K_j,\qquad K_j=f(Y_j) $$
exist uniquely near u by contraction on a closed product of balls around u. A local Lipschitz bound and the local bound on f give \(Y_i\to u\) and \(K_i\to v\) as \(h\to 0\). Put \(U=u+h\sum_i b_iK_i\), and \(D_h=\Vert u\Vert ^{2}-\Vert U\Vert ^{2}\). The standard Runge–Kutta energy identity, (1), and semiboundedness give the exact decomposition
$$
D_h=2h\sum_i b_i d_i+h^2\|(P\otimes I_H)K\|_{H^s}^2,\qquad
d_i=-\langle Y_i,K_i\rangle\ge0.
\tag{4}
$$
We prove that, for some positive constants depending on f,u and the tableau,
$$ D_h\ge a h^{4k}\quad(0<h<h_1). \tag{5} $$

Write \(K_i=p_h(c_i)+r_i\), where \((r_i)=(P\otimes I_H)K\) and \(p_h\) is an H-valued polynomial of degree at most \(k-1\). This is well defined by the finite Vandermonde interpolation on the orthogonal complement of P's range. Let
$$ q_h(t)=u+h\int_0^t p_h(x)\,dx . $$
Exactly (not just asymptotically), (2) implies \(Y_i-q_h(c_i)=h(Ar)_i\) and \(q_h'(c_i)-hK_i=-hr_i\). Thus
$$
|\langle q_h(c_i),q_h'(c_i)\rangle|
\le h d_i+C h\|r\|_{H^s}
\le C'\sqrt{D_h}
\tag{6}
$$
for small h. The first inequality follows by subtracting \(h\langle Y_i,K_i\rangle \) and using bounded stages and slopes; the second uses (4), \(b_i>0\), and \(D_h\to 0\). Independently of dim H, \(t\mapsto\langle q_h(t),q_h'(t)\rangle\) is a real polynomial of degree at most \(2k-1\). Its \(s=2k\) distinct values in (6) bound every coefficient by \(C\sqrt{D}_h\). Integrate this derivative and use the extra exact datum \(q_h(0)=u\). The constant coefficient of \(\Vert q_h(t)\Vert ^{2}-\Vert u\Vert ^{2}\) is zero, and all remaining coefficients, up to degree 2k, are bounded by \(C\sqrt{D}_h\).

For completeness there is a direct dimension-independent way to finish, without extracting a compact subsequence of H-valued polynomials. Put \(Q_h(t)=q_h(t/h)\). For every fixed \(R\ge 1\) and \(h\le 1\),
$$
\max_{|t|\le R}\big|\|Q_h(t)\|^2-\|u\|^2\big|\le C_R h^{-2k}\sqrt{D_h}.
\tag{7}
$$
For any H-valued polynomial Q of degree at most k, interpolation at k+1 prescribed scaled points of \([-R,R]\) gives
$$
\|Q'(0)\|\le \frac{C_k}{R}\max_{|t|\le R}\|Q(t)\| .
\tag{8}
$$
This follows by differentiating the cardinal interpolation formula at zero, using the triangle inequality; \(C_k\) has no dependence on H or R. Choose R so large that \(C_k(\|u\|^2+1)^{1/2}/R<\|v\|/2\). If \(D_h\le ah^{4k}\) for a small fixed \(a>0\), (7) and (8) would imply \(\|Q_h'(0)\|<\|v\|/2\). But \(Q_h'(0)=p_h(0)\to v\), since \(K_i\to v\) and the finite interpolation/projection reproduces constants. This is a contradiction for all small h, proving (5). Only true radial losses, the projection remainder, and the fixed degree were used; no regularity beyond the local Lipschitz bound was required.

### 4. Fixed explicit iteration, and handling zero initial slope

Use a stage at u and an Euler predictor \(Y_i^{(0)}=u+hc_if(u)\). For \(m=4k\), use exactly m simultaneous Picard corrections, and then the single usual output
$$
Y_i^{(j+1)}=u+h\sum_{\ell}a_{i\ell}f(Y_\ell^{(j)})\quad(0\le j<m),
\qquad
U_{\rm ex}=u+h\sum_i b_i f(Y_i^{(m)}).
\tag{9}
$$
This is one ordinary explicit tableau: order the standalone first stage, then the predictor block, then the successive blocks; each block depends only on earlier ones. There are at most 1+s(m+1) evaluations, and weights not belonging to the final block are zero. In the nonautonomous accuracy interpretation, the first evaluation is at the starting time, and every predictor/correction block has exactly the nodes \(t+c_i\) h since its row sums are \(c_i\). No numerical convergence stopping test is used.

The correction map has Lipschitz bound \(O(h)\) on the local product ball. The predictor differs from the implicit stages by at most \(O(h)\) (in fact \(O(h^{2})\)). Hence after m corrections the stage difference is \(O(h^{m+1})\), and the output difference is \(O(h^{m+2})\). The squared norm difference between the two updates is also \(O(h^{m+2})\), because both outputs stay bounded near u. This is \(o(h^{4k})\). It cannot consume (5), which gives the strict sign for \(v\ne 0\). If \(v=0\), every explicit stage in (9) is u and the output is exactly u. This separate case is where autonomy matters: a time-dependent field with \(f(t_{0},u)=0\) need not fix u at later sample times.

For sufficiently smooth systems the same comparison estimate applies on the moving-time slices and preserves both order \(2k+1\) and the nonzero local defect (3), since \(m+2>2k+2\). Neither the accuracy argument nor the cancellation of the nonzero defect requires f in the stability statement to be smooth. This proves Theorem A.

### 5. The fixed-h autonomous comparison and the sharp uniform bound

The criterion in Part II, Theorem 2 and Sections 2–4 provides the following exact finite-data criterion at \(\rho =hL\). Merge stages with exactly the same evaluation using chronological coefficient aggregation and keep genuine zero-weight stages. Write \(M_{\mathrm{thr}}=BA+A^\top B-bb^\top\) for the reduced test tableau, not the comparison method in (1). Let \(e=\{i,j\}\) range over distinct stages at the same c, and let
$$
Q_e=\rho^2 (A_i-A_j)^\top(A_i-A_j)-(e_i-e_j)(e_i-e_j)^\top.
$$
All nonautonomous fields with \(Lip_x\le L\) are stable at this h if and only if \(b\ge 0\) and \(M_{\mathrm{thr}}-\sum_e\gamma_eQ_e\succeq0\) for some \(\gamma _e\ge 0\). The sufficiency is the energy identity and the true same-time Lipschitz Gram constraints. The necessity includes the following useful stronger form, from Part II, (3.3)–(3.4): whenever a condition fails, there is a strict Gram witness. For any sufficiently small amplitude \(\delta >0\) it gives finitely many smooth compactly supported semibounded state slices \(F_{c,\delta }\), one for each distinct c, with supports in a fixed ball around a unit initial state u and
$$
\operatorname{Lip}_x F_{c,\delta}\le \lambda<L,\qquad
\sup_x\|F_{c,\delta}(x)\|\le C\delta .
$$
The true step with those sampled slices has energy increment at least \(d_h\delta^2\) with \(d_h>0\) independent of \(\delta \). The constants may depend on h,L and the tableau. The strict \(<L\) follows directly from the strictly feasible same-time inequalities in that construction, preserving a positive interpolation margin. The construction uses dimension at most the original number of stages plus one. If the criterion holds, restricting to autonomous fields proves that direction of the claimed equivalence.

For the reverse, add \(\xi\in\mathbb R^2\), let \(\xi _{0}=(1,0)\), and reserve a smooth cutoff equal to one on a fixed product neighborhood of \((\xi _{0},u)\). In this neighborhood prescribe the \(\xi \) component to be \(\omega J\xi \), where J is the quarter-turn and \(\omega >0\) is small. It is tangent to \(\xi \) circles, even after multiplication by the global cutoff. The stage \(\xi _i\) of the standard explicit tableau for the exact test \(\xi'=\omega J\xi\) satisfies
$$
\xi_i=\xi_0+\omega h c_i J\xi_0+O((\omega h)^2)
$$
for fixed h as \(\omega \to 0\). If there are two or more distinct nodes, let \(d>0\) be their minimum spacing. Around each \(\xi_0+\omega h cJ\xi_0\) put a smooth nonnegative cutoff of \(\xi \), equal to one in a disk of radius \((d/8)\omega h\) and supported in the concentric disk of radius \((d/4)\omega h\). The supports are disjoint for different c, and for small enough \(\omega \) all \(\xi _i\) with the same c are in its plateau. If there is just one node use any fixed positive d in this construction. Take the x part of the autonomous field to be the sum of \(F_{c,\delta }(x)\) multiplied by their respective \(\xi \) cutoffs. At any state it is semibounded because coefficients are nonnegative. Its x derivative is bounded by \(\lambda \) and its \(\xi \) derivative by \(C\delta /(\omega h)\). The smooth cutoff in the \(\xi \) part can also be compactly supported in x; that part has total derivative bounded by \(C\omega \) and remains tangent. All cutoffs can be arranged inside a fixed bounded neighborhood.

Take \(\delta =\omega ^{3/2}\) and let \(\omega \to 0\) at the fixed h. The full autonomous derivative bound is at most \(\lambda+C\delta/(\omega h)+C\omega<L\) for sufficiently small \(\omega \). At the true stages the \(\xi \) cutoff in the first component is exactly one, and the x multiplier for the correct c is exactly one, with all others zero. This follows inductively from the explicit equations, the ideal \(\xi \) stage expansion, and the fact that the x stages of the sliced test stay near u. Thus the formulated autonomous field reproduces exactly the x step with positive increment \(\ge \)\(d_h\delta^2\). Its own \(\xi \) output equals \(R_{\mathrm{test}}(\omega hJ)\xi_0\), where \(R_{test}\) is the real stability polynomial of the given tableau. Classical order at least two gives \(R_{\mathrm{test}}(z)=1+z+z^2/2+O(z^3)\), so \(\|R_{\mathrm{test}}(\omega hJ)\xi_0\|^2-1=O((\omega h)^4)\): the degree-two term cancels and the squared modulus on the imaginary axis is even. Since \(\omega ^{4}=o(\delta ^{2})\), the total autonomous energy strictly increases. This gives the fixed-h equivalence, with a smooth bounded autonomous field and no external time argument. The construction also makes its sup norm as small as prescribed when \(\omega \) is chosen small.

For classical order at least five, Part II, §4 rules out the criterion for every \(\rho >0\), including genuine confluent stages and zero weights, using the fifth-order stage-residual square and the positive-edge graph. A standard autonomous tableau's classical order is also the order in the smooth nonautonomous formulation by appending \(t'=1\), independently of stability. The fixed-h equivalence therefore proves the uniform autonomous upper ceiling. Independent fourth-order attainment is the Part III tableau, stable already on the larger time-dependent class under h \(Lip_x\le 1/2048\); no new fourth-order construction is claimed here.

Finally, a single autonomous field can fail to have any threshold uniform in u even with its initial states confined to one sphere. For \(h_n=2^{-n}\) choose the above \(C^\infty\) fields \(G_n\) in the same finite dimension (padding by inactive coordinates if necessary), with the same initial point \((\xi _{0},u)\). Part II permits this common unit radial direction for every amplitude/step. Choose pairwise disjoint disks about tags \(a_n\) on the unit circle in a new passive \(\mathbb R^2\) coordinate, with \(a_n\to a_\infty \), and choose nonnegative smooth bumps \(\eta _n\) supported in those disks and equal to one at \(a_n\). Their derivative norms are finite and known before choosing \(G_n\). Choose the Lipschitz bound in the nth test, and then its clock frequency, so small that
$$ \|\,\eta_n G_n\,\|_{C^1(\mathbb R^{\dim G_n+2})}\le 2^{-n}\varepsilon. $$
The derivative for the tag direction only multiplies \(\Vert G_n\Vert _\infty\), independently tunable by frequency. Put \(\dot a=0\) and set the other components to \(\sum_n\eta_n(a)G_n\). The sum converges uniformly together with the first derivatives, is compactly supported in a common bounded set, and is semibounded, with \(C^{1}\) norm \(\le \varepsilon \). At \(a=a_n\) the tag is unchanged at every stage, so the step is exactly the nth test and energy increases from \((a_n,\xi _{0},u)\), all of common norm \(\sqrt{3}\). This is the one-field/varying-initial-state assertion, not a same-field/same-u failure. This proves Theorem B.

### 6. Attribution and the boundary of the claims

* [J. C. Butcher, *Implicit Runge–Kutta processes*, Math. Comp. 18 (1964), 50–64, Theorem 7](https://doi.org/10.1090/S0025-5718-1964-0159424-9) gives the simplifying assumptions used above. Gauss collocation, the algebraic-stability identity, and fixed Picard unrolling are classical. In particular [van der Houwen–Sommeijer, J. Comput. Appl. Math. 29 (1990), 111–127](https://ir.cwi.nl/pub/1663/1663D.pdf#page=3), §2 Eq. (2.5)/Theorem 1, already give the high-order explicit PIRK tableau and order inheritance by finite iteration; §4 concerns linear scalar stability. Their introduction expressly notes that one cannot infer the implicit corrector's stability merely by doing the iteration. Here the novel logical ingredient is the nonvanishing polynomial energy margin (5) for every Lipschitz semibounded field at a nonstationary fixed state. The dissipative correction in (1) is used specifically to prove this margin; no priority claim is made for algebraic stabilization of an implicit method by itself.
* [Ranocha, IMA J. Numer. Anal. 41 (2021), 654–682](https://arxiv.org/html/1811.11601), §2 and §§6–8, distinguishes strong stability relative to the initial norm from SSP, and treats counterexamples to particular higher-order schemes and two stable first-order SSP methods. [Sun–Shu, SIAM J. Numer. Anal. 57 (2019)](https://arxiv.org/abs/1811.10680) and [Achleitner–Arnold–Jüngel, arXiv:2308.05689](https://arxiv.org/abs/2308.05689) concern linear autonomous stability, not all nonlinear semibounded fields. The two-solution circle-contractivity ceiling and SSP barriers are different quantifiers; their precise older positive-weight fourth-order attribution and nonconfluent necessity are recorded in Part II, §6.
* [Barrios de León–Ketcheson–Ranocha, M2AN (2025), arXiv:2407.15365v2](https://arxiv.org/html/2407.15365v2), §§1–3, study finite pseudo-energy-preserving order for Hamiltonian problems; high-order relaxation changes the final update (see [Ketcheson, arXiv:1905.09847](https://arxiv.org/abs/1905.09847)). Neither statement is the genuine nonincrease in (9) for all sufficiently small steps at each fixed nonstationary state.
* Part III supplies the fourth-order tableau. Part II supplies the nonautonomous criterion and obstruction used in the uniform autonomous comparison.


## Part II: Fourth order is sharp for energy-stable explicit Runge–Kutta on nonautonomous semibounded equations


### 1. Statements and scope

Consider a real, finite, ordinary explicit Runge–Kutta tableau A,b,c (in particular, normally \(c=A1\)). “Order” means classical order for smooth nonautonomous initial-value problems. A field is semibounded if \(\langle x,f(t,x)\rangle \le 0\) everywhere. Norm stability is relative to the origin, not contractivity between two numerical solutions.

**Theorem 1 (single equation, single initial state).** For every real finite explicit tableau of classical order at least five, with s stages, there exist one jointly \(C^{1}\), compactly supported, globally Lipschitz, nonautonomous semibounded field on \(\mathbb R\times\mathbb R^{s+1}\), one unit initial state u at time zero, and a sequence \(h_n\downarrow 0\), such that every step \(h_n\) from this same (0,u) strictly increases the squared norm. One can make the joint Lipschitz norm of the field as small as prescribed. In contrast, the tableau in Part III has classical order four, and is stable for every such semibounded equation, even with no time regularity, under \(h\,\operatorname{Lip}_x(f)\le1/2048\). Thus four is the exact maximum both with a uniform space-Lipschitz step restriction and with the quantifiers “for each f and each u, all sufficiently small steps” in the full nonautonomous Hilbert class.

**Theorem 2 (exact criterion for a given uniform bound).** Collapse exactly identical evaluations as described in §2, keeping all other stages, including zero-weight stages. For any \(\rho >0\), the following are equivalent: (i) this reduced tableau is energy stable on all semibounded Hilbert-space equations under \(h\,\operatorname{Lip}_x(f)\le\rho\); (ii) \(b\ge 0\) and (3.4) below has a positive-semidefinite solution. Necessity only uses smooth, bounded, finite-dimensional fields, with dimension at most s+1; the criterion is for one prescribed \(\rho \), not just for a limiting sequence. Sufficiency does not assume any time regularity.

Ranocha–Ketcheson, SIAM J. Numer. Anal. 58 (2020), 3382–3405, [DOI](https://doi.org/10.1137/19M1290346), [author version](https://arxiv.org/html/1909.13215), §2.1 Definition 2.3, permit a separate threshold for each f and u. Their §6 raises existence in the nonautonomous setting and separately asks about fourth or higher order, including interest in the autonomous setting. Theorems 1–2 and Part III settle the maximum for the entire nonautonomous semibounded, space-Lipschitz class. The negative result uses nonlinear time-dependent fields: it says nothing about the maximum over only autonomous equations, only time-dependent linear operators, or an everywhere \(C^\infty\) fixed-field subclass. It does not concern relaxation methods, multistep formulas, or modified final updates.

### 2. Exact stage reduction, also with zero initial sample

Stages have states \(Y_i=u+h\sum_j a_{ij}K_j\) and slopes \(K_i=f(t+c_ih,Y_i)\). Process indices in their explicit order. The key of a stage is its time \(c_i\) together with its coefficient sums into already formed classes of slope evaluations (pad older rows with zero in later columns). If a previous representative has the same key, reuse its slope; otherwise create a class. Sum the weights \(b_i\) within each class, and take the row from the earliest representative. This leaves a strictly lower triangular reduced A. An induction in the original indices gives exactly the same evaluations and output, for every admissible field. No merely small, dependent or zero-weight slope is implicitly deleted.

We will also use the corresponding reduction under the restriction \(f(0,u)=0\) at one fixed initial state and one fixed initial time. Insert the formal first evaluation \(\ast\) with \(c_*=0\), row identically zero, and slope \(K_*=0\). Ignore its column when forming keys, and send every original key (0,zero row) to \(\ast\). After cancellation of duplicate evaluations this gives a real explicit tableau with a prescribed node vector c, not necessarily equal to the new row sums. The sentinel is not an active variable, contributes no coefficients, and has no output weight. The step is exactly the original step on this restricted class, by the same chronological induction. A stage assigned to \(\ast\) has \(c_i=0\) and \((A_{\mathrm{original}}c_{\mathrm{original}})_i=0\): each previous class has common time, the sums to active classes for that row are zero, and the omitted class has time zero. For every active stage, its original Ac is exactly the reduced Ac in its class, by summing the original columns with their common time values. Consequently all identities used below that depend only on the weighted values of c and Ac survive reduction. Equivalently, their test equations below have zero initial sample automatically. In both versions every active row has a distinct key; in the sentinel version there is no active key (0,zero row).

### 3. A cone of attainable stage Grams

Work in either reduction. The index set I is the set of active stages; when present, include * only as a label for comparison pairs. For every unordered pair \(e=\{i,j\}\) of distinct labels at the same time \(c_i=c_j\), let \(d_e=e_i-e_j\) and \(a_e=A_i^{\mathsf T}-A_j^{\mathsf T}\) in \(\mathbb R^I\). In the sentinel case use \(e_*=0\) and \(A_*=0\). Put \(B=\operatorname{diag}(b),\quad M=BA+A^{\mathsf T}B-bb^{\mathsf T}\), and
$$ Q_e=\rho^2 a_e a_e^T-d_e d_e^T,\qquad
{\cal G}_\rho=\{G\succeq0:\langle Q_e,G\rangle\ge0\ \text{for all }e\}. \tag{3.1} $$
As usual brackets on matrices mean the trace pairing. The exact energy increment is
$$ \|u_+\|^2-\|u\|^2=2h\sum_{i\in I}b_i\langle Y_i,K_i\rangle-h^2\langle M,G_K\rangle. \tag{3.2} $$
For true stage slopes, \(G_K\in G_\rho \) under \(h\,\operatorname{Lip}_x(f)\le\rho\), because the two evaluations in each comparison have the same time. This holds for sentinel pairs whenever \(f(0,u)=0\).

**Strict feasibility.** Begin a refinement with the partition by times. Split each current block using the vectors of row sums over every current block, except that the block containing * is ignored when there is a sentinel. Every refinement preserves old distinctions. At stationarity all blocks are singletons. Indeed, otherwise choose the chronologically first label i whose stable block has an earlier label j; all preceding labels are in different blocks. The rows of both i and j use only labels before i. Equality of their block sums forces equality in every active preceding column, since the earlier labels are all separated, and an ignored block can only contain the earlier sentinel and no other earlier label in this argument. Both times coincide, contrary to the distinct keys. This also excludes a stationary nonsingleton sentinel block.

Let \(P_k\) be the successive partitions from \(k=0\) to m. Give each included block at each level its own orthogonal unit vector. Assign \(p_i=\sum_{k=0}^m\varepsilon^k e_{(k,P_k(i))}\), omitting every term for the sentinel block when applicable; in particular \(p_*=0\). The final-level coordinates ensure that the active Gram is positive definite. If same-time labels i,j first split at \(k\ge 1\), the numerator \(\Vert p_i-p_j\Vert \) is at most \(\sqrt{2/(1-\varepsilon^2)}\,\varepsilon^k\), whereas the norm of \(\sum_{l}(a_{il}-a_{jl})p_l\) is at least \(\varepsilon ^{k-1}\) times the nonzero Euclidean norm of the differing block sums at level \(k-1\). There are finitely many pairs. Thus all inequalities are strict for small enough \(\varepsilon \), for each \(\rho >0\). This constructs \(G_0\succ 0\) with \(\langle Q_e,G_0\rangle >0\). Any G in (3.1) is a limit of strict feasible positive-definite matrices \(G+\eta G_0\). If there are no pairs, the same argument simply gives a positive-definite Gram.

**Realization of a strict Gram with independent dissipations.** Write G as the Gram of tangent vectors \(p_i\) in \(\mathbb R^{|I|}\) and let \(z_i=\sum_j a_{ij}p_j\). Fix a step h, a unit vector u orthogonal to those tangent coordinates, and any numbers \(r_i\le 0\). Set, in chronological order for a small amplitude \(\delta >0\),
$$
w_i=\frac{\delta^2(r_i-h\langle z_i,p_i\rangle)}{1+h\sum_j a_{ij} w_j},\qquad
K_i=\delta p_i+w_i u,\qquad
Y_i=u+h\delta z_i+h\Big(\sum_j a_{ij}w_j\Big)u. \tag{3.3}
$$
All denominators are nonzero for small \(\delta , w_i=O(\delta ^{2})\), and \(\langle Y_i,K_i\rangle=\delta^2 r_i\) exactly. First consider fixed h and \(\rho =h\lambda \) where \(\lambda >0\). For same-time pairs, \(\Vert K_i-K_j\Vert /\Vert Y_i-Y_j\Vert \) tends to \(\Vert p_i-p_j\Vert /(h\Vert z_i-z_j\Vert )<\lambda \). Strict feasibility gives \(z_i\ne z_j\) for every compared pair, including \(z_* =0\) for comparisons to the sentinel. Thus each finite same-time sample is uniformly Lipschitz with a fixed constant strictly less than \(\lambda \) for small \(\delta \). Include \(Y_*=u,K_*=0\) if using the sentinel.

Here are the details of a smooth semibounded interpolation of the exact data. Perform it separately at each time. Use Kirszbraun to extend the finite samples to a map of Lipschitz constant \(\lambda'<\lambda\) and project its values on a centered ball of radius \(O(\delta )\) containing all \(K_i\). Both operations preserve the bound \(\lambda'\). Mollify and correct each sample by a smooth bump times its interpolation error, supported in disjoint balls at that time. The ball radii can be fixed small fractions of the same-time minimum separation, which is bounded below by a positive constant times \(\delta \). By taking the mollification length sufficiently short compared with these radii the corrections have arbitrarily small derivative norm and keep the sup norm \(O(\delta )\); correct the sentinel as well when present. In \(B(u,1/2)\), project the resulting map onto \(x^\perp \), smoothly in x. This does not increase its principal derivative bound, and differentiation of the orthogonal projection costs \(O(\delta )\). To restore the prescribed radial parts, subtract the vector field \((x/\|x\|)\sum_i d_i\psi_i(x)\), with \(d_i=-\delta ^{2}r_i/\Vert Y_i\Vert \ge 0\) and nonnegative, disjointly supported smooth bumps \(\psi _i\) equaling one at \(Y_i\). Their radii can be chosen proportional to \(\delta\), so both the radial amplitude and the extra derivative cost are respectively \(O(\delta ^{2})\) and \(O(\delta )\). The resulting field agrees with the exact data and has nonpositive radial scalar product everywhere in the ball. Multiply by a nonnegative smooth spatial cutoff equal to one on a smaller ball containing all samples and supported in \(B(u,1/2)\). A fixed-radius cutoff costs \(O(\delta )\) in the derivative. This gives smooth, bounded, semibounded slices of Lipschitz norm at most \(\lambda \) for sufficiently small \(\delta \); a disjoint nonnegative smooth time cutoff for each sampled time, equal to one there, yields the claimed smooth field. Its true stages are (3.3) by explicit recursion, not just approximately realized points. Its energy increment divided by \(\delta ^{2}\) tends to \(2hb^{\mathsf T}r-h^2\langle M,G\rangle\).

**Exact dual certificate.** In both reductions, if no step can increase energy for the smooth semibounded test fields at \(h\,\operatorname{Lip}_x(f)\le\rho\) (respectively also with the prescribed zero sample when using *), first take \(G=G_0\) and allow any \(r\le 0\). The independent radial terms imply \(b_i\ge 0\) for every active i: otherwise take \(r_i\) very negative and the other r's zero, then \(\delta \) sufficiently small. Next take \(r=0\) and all strict feasible Grams, followed by their closure, to get \(\langle M,G\rangle \ge 0\) for all \(G\in G_\rho \). Exactly this condition is equivalent to
$$ S=M-\sum_e \gamma_e Q_e \succeq0,\qquad \gamma_e\ge0. \tag{3.4} $$
Indeed, the cone of PSD matrices plus nonnegative linear combinations of the \(Q_e\) is closed: pairing a convergent sequence with \(G_0\) bounds every coefficient and bounds the trace of its PSD summand because \(G_0\succ 0\). Hence finite-dimensional separation and the self-duality of the PSD cone give (3.4). Conversely, (3.2) and (3.4) imply energy stability when \(b\ge 0\). This proves Theorem 2 after the unrestricted reduction. More constructively, whenever either requirement fails, the argument supplies a strict Gram G and some \(r\le 0\) with \(2hb^{\mathsf T}r-h^2\langle M,G\rangle>0\). If b has a negative entry use \(G_0\); otherwise use separation and add a small positive multiple of \(G_0\) to retain the strictly negative pairing with M.

### 4. The order obstruction: no bypass with zero weights

Set \(R=Ac\) on the reduced tableau, and \(R_*=c_*=0\) when needed. Any method of order at least five satisfies
$$ b^T c=\tfrac12,\qquad \sum_i b_i c_i R_i=\tfrac18,\qquad
\sum_i b_i(R_i-c_i^2/2)^2=0. \tag{4.1} $$
For a direct check start z,y at zero, take \(z'=t\) and use \(y'=t\), \(y'=tz\) and \(y'=(z-t^2/2)^2\) in separate problems. The stage values of z are exactly \(h^2R_i\). The exact increments of y are \(h^{2}/2, h^{4}/8\) and zero, respectively. All three test systems have \(f(0,(0,0))=0\), so they also verify (4.1) directly after the sentinel reduction. Thus no row-sum identity on that reduced tableau is needed. The last identity is the familiar classical-order stage-residual square.

Suppose \(b\ge 0\) and (3.4) holds for any \(\rho >0\). The first two equalities give \(c^{\mathsf T}Mc=2\sum_i b_i c_i R_i-(b^{\mathsf T}c)^2=0\). For every e, \(d_e^{\mathsf T}c=0\) (equality of time, also at sentinel). In (3.4), \(c^{\mathsf T}Sc=-\rho^2\sum_e\gamma_e(a_e^{\mathsf T}c)^2\ge0\), so every edge with \(\gamma _e>0\) joins stages of the same time and the same \(R_i\). Form the graph of these positive edges, keeping isolated vertices and the sentinel label if applicable. Every component has constant c and R. Call a component active-positive if it contains an index with \(b_i>0\). By (4.1), every active-positive component has \(R=c^{2}/2\).

Let Z be any component with \(c\ne 0\) and all weights zero, and let \(v_Z\) be its active-coordinate indicator. This component never contains *, so \(d_e^{\mathsf T}v_Z=0\) for every positively weighted edge (no positive edge crosses its boundary). Also \(v_Z^{\mathsf T}Mv_Z=0\) since \(Bv_Z=0\) and \(b^{\mathsf T}v_Z=0\). Testing (3.4) on \(v_Z\) shows \(a_e^{\mathsf T}v_Z=0\) for every positive edge, and \(Sv_Z=0\). Hence \(Mv_Z=0\), which reduces to \(BAv_Z=0\). Thus \((Av_Z)_i=0\) at every positively weighted stage, and the same quantity is constant along every component of the graph by \(a_e^{\mathsf T}v_Z=0\). It therefore vanishes at every stage of every active-positive component, including stages whose own weight is zero. We did not need this assertion for zero-time components, where the sentinel comparison may prevent it.

There is an active-positive component of nonzero time by \(b^{\mathsf T}c=1/2\). Choose the chronologically earliest stage i among all such components, not the earliest positive-weight stage; i itself may have zero weight. In computing \(R_i=\sum_Z c_Z(Av_Z)_i\), the terms for zero-time components vanish by \(c_Z=0\). Terms for nonzero-time, all-zero-weight components vanish by the preceding paragraph. And terms for nonzero-time active-positive components vanish by explicitness, since none of their stages precede i. This forces \(R_i=0\), contradicting \(R_i=c_i^{2}/2>0\). There is no certificate. Thus the strict witness in §3 exists for every \(h>0\) and every \(\lambda >0\), even with the sentinel restriction.

### 5. One fixed field defeating all small-step thresholds

It is insufficient for Theorem 1 to use a different field at each h. Use the sentinel reduction, fix the unit u once, and choose geometrically decreasing \(h_n\) with ratio smaller than \(\frac{\min_{c_i\ne0}|c_i|}{4\max_i|c_i|}\). Choose once a small fixed nonzero fraction of the minimum separation of the finite distinct nodes (including zero). Then at level n, pairwise disjoint temporal windows of that relative width times \(h_n\) around its nonzero sampled times are disjoint from all nonzero-level windows of every other n, and avoid zero. The window at zero at level n has radius less than half the smallest nonzero sampled \(|c_ih_n|\) in that level. All cutoffs may be taken smooth with derivatives bounded by \(C_A/h_n\). We allow the zero windows of different levels to overlap.

At level n take the strict witness from §4 for step \(h_n\) and a prescribed Lipschitz constant \(\lambda _n>0\) as small as needed. Leave its amplitude \(\delta _n\) free in (3.3). The energy sign is positive for every sufficiently small \(\delta _n\). Use the interpolation of §3 at nonzero times, where the spatial cutoff may have any fixed radius at that level, even tending to zero with n. At time zero modify the cutoff to an annular one as follows. Every active zero-time site has distance from u at least a positive constant times \(\delta _n\), by the strict sentinel comparison \(z_i\ne 0\); there are none if the sentinel exhausts the zero-time sites. Keep the extended, mollified and corrected input slice exactly zero at u. Its norm at x is bounded by its Lipschitz bound times \(\Vert x-u\Vert \). The tangent projection preserves this pointwise bound. The small radial corrections at the active zero-time sites have disjoint supports away from u, and their derivative costs tend to zero with \(\delta _n\); the radial correction at the sentinel is zero. Hence the completed local interpolating slice also vanishes at u and has norm at x at most \((\lambda _n+o(1))\Vert x-u\Vert \).

For precision, when some active stage has \(Y_i\ne u\), take the spatial shell \([a_n,b_n]\) in the variable \(\Vert x-u\Vert \) with \(a_n\) half the minimum of all strictly positive stage distances at this level and \(b_n\) twice their maximum (over every sampled time, not just zero). A radial cutoff vanishing outside \([a_n,b_n]\), equal to one on \([2a_n,b_n/2]\), has derivative bounded by \(C/a_n\) at the inner transition and \(C/b_n\) at the outer transition, using the product of two one-sided cutoffs. On either transition, multiplication by the preceding pointwise bound costs at most C'\((\lambda _n+o(1))\), with universal C' independent of the ratio \(b_n/a_n\). The active zero-time samples are retained and the sentinel stays zero. If there are no active zero-time samples, use the identically zero slice at zero; if every stage position equals u there is no annular requirement. All positive stage distances tend to zero with \(\delta _n\); choose \(\delta _n\) successively so the shells lie strictly below all previous shells. This is possible even if the smallest positive distance is of smaller order than \(\delta _n\), because there are only finitely many previous shells and their lower radii are strictly positive.

After multiplication by the time cutoffs, write \(F_n\) for the sum of this level's interpolating slices. Each is \(C^\infty\), compactly supported, and semibounded, with spatial derivative bound at most C''\(\lambda _n+o(1)\) for a universal constant; the o(1) is for \(\delta _n\to 0\) with \(n,h_n\) and its witness fixed, and the small mollification correction can be chosen to tend to zero. The sup norms are \(O_n(\delta _n)\) and the time derivative bounds are \(O_n(\delta _n/h_n)\). Choose \(\lambda _n\) first and then \(\delta _n\) so the sum of sup norms and both first derivative norms is at most \(2^{-n}\) times any prescribed small constant. This choice may also impose shell disjointness, support inside \(B(u,1/2)\), and strict energy increase. All windows can be inside one compact time interval. Therefore \(f=\sum_nF_n\) converges uniformly together with its first derivatives on all of time and space, is jointly \(C^{1}\) with the claimed global bound and compact support, and is everywhere semibounded by passing the pointwise inequalities to the limit. In particular \(f(0,u)=0\) and no derivative assertion at the accumulation point is made by mere pointwise patching.

At a stage time and stage position of the n-th intended step, all nonzero-time slices from other levels vanish by their disjoint temporal windows (also at \(t=0\)). All zero-time slices from other levels vanish there by the disjoint spatial shells, or because the stage position is u. Within the n-th level only the designated slice is active at its sample time, including at the sentinel. Consequently the full f has the exact values (3.3) on every intended stage at level n. Explicit recursion and exact reduction identify them with the stages of the original tableau. Each of these steps strictly increases energy, proving Theorem 1.

### 6. Attribution, near neighbors, and fourth-order attainment

* The energy identity is classical and used as Eq. (7) of Ranocha–Ketcheson. Their Theorem 3.2 rules out a distinct quadrature node already for time-dependent linear dynamics, and their [Theorem 3.10 and Remark 3.11](https://arxiv.org/html/1909.13215#S3.SS2) prove the stronger algebraic-stability conditions \(b\geq 0,M\succeq 0\) for nonconfluent methods, already testing the linear semibounded subclass with bounded coefficient and time-Lipschitz constant. Their proof adapts Burrage–Butcher by realizing independently specified slopes at distinct times. Their Propositions 3.7 and 4.13 concern different restricted settings or sufficient conditions. Neither the nonconfluent necessity nor the distinct-node obstruction is new. The new necessity argument realizes the full state-Lipschitz stage Gram and radial losses when genuine equal-time dependencies remain after deleting exact duplicate stages.
* Exact equal-stage merging is the explicit counterpart of the Hundsdorfer–Spijker reducibility described by Dahlquist–Jeltsch, BIT 46 (2006), 567–587, [DOI](https://doi.org/10.1007/s10543-006-0079-7), §2 Definition 2.5 and Proposition 2.6; their Def. 2.4 instead concerns deleting weights and unused columns. Their [1979 circle-contractivity report](https://ntrs.nasa.gov/citations/19790024769), Theorem 4.4 with Lemma 4.5 and Eq. (4.21), already proved the fourth-order explicit ceiling for the irreducible, positive-weight circle-contractivity setting and credits the fifth-order square to John C. Butcher. This is a two-trajectory contraction criterion under a different incremental hypothesis, not one-trajectory radial semiboundedness. Their [2006 paper](https://www.sam.math.ethz.ch/sam_reports/reports_final/reports2006/2006-03_fp.pdf), §4 Definition 4.1, expressly tests independent scalar values at confluent stages even though true equal-time scalar dynamics cannot supply those values. Neither deleting unused stages nor importing that independent-stage test yields (3.4) for genuine equal-time nonautonomous semibounded dynamics.
* [Ruuth–Spiteri, J. Sci. Comput. 17 (2002), 211–220](https://link.springer.com/article/10.1023/A:1015156832269), Eq. (9) and Lemma 4.2, subsequently use the same fifth-order square (4.1) with strictly positive output weights in the SSP setting. Here neither a nonnegative A nor strict positivity is assumed. The zero-weight-component argument prevents a high-order bypass via genuinely auxiliary stages, and the fixed-equation construction shows strict energy increase for one and the same f and u along arbitrarily small steps. The Part III attainment in fact has signed A.
* [Juhl–Shirokoff, arXiv:2405.13921](https://arxiv.org/html/2405.13921), §§2,4, derive SDPs for linear A- and \(A(\alpha )-stability\), not the realizable nonautonomous slope Gram of (3.1). [Barrios de León–Ketcheson–Ranocha, arXiv:2407.15365](https://arxiv.org/abs/2407.15365), study finite pseudo-energy-preservation order on Hamiltonian equations, not exact one-step nonincrease for all semibounded fields. [Kawano–Bullo, arXiv:2603.11349](https://arxiv.org/abs/2603.11349), consider strong two-trajectory contractivity under an infinitesimal incremental contraction hypothesis, not the present radial semibounded class.
* The fourth-order attainment is proved in Part III, Sections 1–3.


## Part III: A fourth-order explicit Runge–Kutta method with uniform nonautonomous energy stability


### 1. Theorem and precise class

We construct a fixed ordinary ten-stage, fourth-order explicit Runge–Kutta method that is energy stable for arbitrary nonautonomous semibounded, state-Lipschitz equations on a real or complex Hilbert space. In [Ranocha–Ketcheson, “Energy Stability of Explicit Runge–Kutta Methods for Nonautonomous or Nonlinear Problems”, SIAM J. Numer. Anal. **58** (2020), 3382–3405, §6](https://doi.org/10.1137/19M1290346) ([author text §6](https://arxiv.org/html/1909.13215#S6)), even existence in the nonautonomous problem is asked; older special higher-order cases do not cover the uniform class here. The new phenomenon here is cancellation of a two-dimensional stage Gram kernel without requiring any temporal approximation of the right-hand side.

**Theorem.** Suppose \(\operatorname{Re}\langle v,f(t,v)\rangle \le 0\) and \(\Vert f(t,v)-f(t,w)\Vert \le L\Vert v-w\Vert \) for all t,v,w, with uniform finite L. For every step whose evaluation times are in the domain and \(hL\le 1/2048\), the ordinary method below has \(\Vert u_+\Vert \le \Vert u\Vert \). The condition is void if \(L=0\). The exact order for smooth nonautonomous differential equations is four. No time regularity, finite-dimensionality, normality, commuting of operators, or linearity is used in the energy proof. This is not unconditional stability in h, strong stability preservation, B-stability between trajectories, or a statement for arbitrary unbounded generators.

The matrix and weights in the display are **300 A** and **24 b**, respectively, so they must be divided by those denominators. All undecorated numbers are ordinary real signed coefficients.
```
 c    |                         300 A
 0    |     0      0     0     0     0     0     0     0     0    0
 1/4  |    75      0     0     0     0     0     0     0     0    0
 1/2  |  -150    300     0     0     0     0     0     0     0    0
 3/4  |   -75    300     0     0     0     0     0     0     0    0
 1    |  -300    600     0     0     0     0     0     0     0    0
 0    |  1465  -1472  -634  -176   817     0     0     0     0    0
 1/4  |  -377    730  -148   -86   -44     0     0     0     0    0
 1/2  |  -203   -524  1490  -296  -317     0     0     0     0    0
 3/4  |    19   -494  -262   730  -368   150   300   150     0    0
 1    |  1273     76  -406 -1508  1465  -300  -300  -300   300    0
      +-----------------------------------------------------------
 24 b |     1      4     2     4     1     1     4     2     4    1 .
```

### 2. Exact rational and order certificates

Let \(C=\operatorname{diag}(c),\quad B=\operatorname{diag}(b),\quad M=BA+A^{\mathsf T}B-bb^{\mathsf T}\). Directly, \(c=A1\). If \(r=(0,0,1/4,1/4,1/2)^{\mathsf T}\), then \(Ac=(r,r)^{\mathsf T}\). In particular two rows at the same node have both equal row sum and equal c-weighted row sum. Write P for the \(10\times 5\) group lift which repeats a five-node vector on the first and last five stages, and X for the \(5\times 2\) matrix with columns 1 and \(x=(0,1/4,1/2,3/4,1)^{\mathsf T}\). The identities from the displayed table are
$$
\begin{gathered}M1=0,  Mc=0,  L_c:=P^{\mathsf T} M P=I_5-X(X^{\mathsf T} X)^{-1}X^{\mathsf T} ,\\
 (X^{\mathsf T} X)^{-1}=\begin{pmatrix}3/5&-4/5\\-4/5&8/5\end{pmatrix} .\end{gathered}
$$
For a direct check without any generalized inverses,
$$
10L_c=\begin{pmatrix}4&-4&-2&0&2\\-4&7&-2&-1&0\\-2&-2&8&-2&-2\\0&-1&-2&7&-4\\2&0&-2&-4&4\end{pmatrix}
$$
The full M has precisely kernel \(\operatorname{span}\{1,c\}\), not just containment: its first eight principal rows and columns have determinant \(-184812097/597196800000000\), whereas the two stated kernel columns are independent. The compressed \(L_c\) has precisely kernel \(\operatorname{span}\{1,x\}\) by its projector identity. These are exact rational computations. For reproducing the determinant and kernel calculations with integers, if T denotes the displayed integer 300 A and w the displayed row 24 b, then \((14400M)_{ij}=2(w_iT_{ij}+w_jT_{ji})-25w_iw_j\). The integer formula also checks the block sum by grouping i and i+5.

The complete rooted-tree order conditions through order four are
$$
\begin{gathered}b^{\mathsf T}1=1,\\
 b^{\mathsf T}c=1/2,\\
 b^{\mathsf T} c^{2}=1/3,      b^{\mathsf T} Ac=1/6,\\
 b^{\mathsf T} c^{3}=1/4,      b^{\mathsf T} C Ac=1/8,     b^{\mathsf T} A c^{2}=1/12,     b^{\mathsf T} A^{2} c=1/24 .\end{gathered}
$$
Here powers of c are coordinatewise. The distinct-node weights are \(\beta =(1/12,1/3,1/6,1/3,1/12)^{\mathsf T}\), giving the four displayed quadrature moments. From \(M1=0\) one gets \(b^{\mathsf T}A=b^{\mathsf T}-b^{\mathsf T}C\); the conditions on Ac and A \(c^{2}\) then follow. From \(Mc=0\), \(c^{\mathsf T}Mc=0\) gives \(b^{\mathsf T}CAc=(b^{\mathsf T}c)^2/2=1/8\), and the same row relation gives \(b^{\mathsf T}A^2c=b^{\mathsf T}Ac-b^{\mathsf T}CAc=1/24\). This checks all one, one, two, and four trees of orders one through four, not just the linear trees or the quadrature. It applies to nonautonomous smooth equations by augmentation with \(t'=1\) because \(c=A1\). The necessary fifth-order quadrature equality \(b^{\mathsf T}c^4=1/5\) fails, its value being 77/384, so the order is exactly four.

### 3. Stability on the true stage derivatives

Let \(Y_i=u+h\sum_j a_{ij}k_j\) and \(k_i=f(t+c_ih,Y_i)\). The first five stages are one seed at each node, the last five the corresponding correctors. Denote the seed derivatives by \(v_g\) in H, \(g=1,\ldots ,5\). In \(H^5\), take the orthogonal projection of v to the subspace \(\{(a+x_gb)_g:a,b\in H\}\). Denote the projected tuple by l and its residual by \(z=v-l\); let \(V=\Vert z\Vert _{H^5}\). This is a least-squares definition from five arbitrary vectors. It invokes **no** temporal Taylor polynomial, even when time values of f are discontinuous or otherwise unrelated.

Let \(E=\max_i\|k_i-(Pv)_i\|\). The error is zero for all seed indices by definition. The difference between a corrector and its corresponding seed state uses the difference of their A rows. Since both their row sums and their c-weighted row sums agree, this difference annihilates exactly the affine tuple P l. Therefore for each corrector and its seed, their state difference has norm bounded by h times the absolute row difference sum times (V+E). Their evaluation times are the very same. By state Lipschitz continuity and the displayed table,
$$
\begin{gathered}E \le  23 hL (V+E)   \quad\text{hence}\quad   E \le  V/88  \quad\text{if}\quad hL\le 1/2048.\end{gathered}\tag{1}
$$
For the row difference bound, every A row has absolute sum \(<20\) and each seed row has sum of absolute values \(\le 3\). If \(V=0, (1)\) forces \(E=0\); there is no division by a signal that might vanish. This is the crucial alignment of the true internal errors with the affine-node Gram kernel.

The classical exact energy identity is
$$
\begin{gathered}\Vert u_+\Vert ^{2}-\Vert u\Vert ^{2} =\\
  2h \sum_{i} b_i \operatorname{Re}\langle Y_i,k_i\rangle  - h^{2} \sum _{ij} M_{ij} \operatorname{Re}\langle k_i,k_j\rangle .\end{gathered}
$$
The first sum is nonpositive, since all \(b_i>0\). Because \(M1=Mc=0\), subtracting P l from the stage tuple does not change its Gram form. The ideal comparison tuple is now P z with each component norm at most V. Its Gram form is \(V^{2}\) because \(L_c\) is the orthogonal projector onto the residual node space. The actual centered tuple differs from this one by at most E per component. By the triangle inequality and (1), the change in its Gram form is at most
$$
\begin{gathered}(\sum _{ij} |M_{ij}|)(2VE+E^{2}) \le  11(2/88+1/88^{2}) V^{2} < V^{2}/2.\end{gathered}
$$
One may use \(\sum_{ij}|M_{ij}|\le1+2\sum_i b_i\sum_j|a_{ij}|=808/75<11\) from the displayed rows (the exact sum is 2249/225). The Gram term is therefore nonnegative, in fact at least \(V^{2}/2\), and the claimed norm bound follows. \(\square \)

### 4. How the table was constructed, and what remains

A short generating construction explains why a fourth-order table satisfying those exact kernels is possible. On the five nodes use the \(\beta , x\) and r from §2. Seek a weighted node matrix \(K=P^{\mathsf T}BAP\) whose row moments are \(K1=\beta \odot x\) and \(Kx=\beta \odot r\), and whose column moments are \(K^{\mathsf T}1=\beta\odot(1-x)\) and \(K^{\mathsf T}x=\beta\odot(1/2-r)\). Impose \(K+K^{\mathsf T}=\beta \beta ^{\mathsf T}+L_c\). Let Y have columns \(d=\beta \odot (x-1/2)\) and \(f=\beta \odot (r-1/4)\). The compatibility for a skew matrix R with \(RX=Y\) is exactly that \(X^{\mathsf T}Y\) be skew-symmetric. It holds by the moments \(\beta^{\mathsf T}x=1/2\), \(\beta^{\mathsf T}x^2=1/3\), \(\beta^{\mathsf T}r=1/6\), \(\beta ^{\mathsf T}(x\odot r)=1/8\). For an explicit choice let \(Z=X(X^{\mathsf T}X)^{-1}\) and \(D=X^{\mathsf T}Y\); then
$$
\begin{gathered}R = Y Z^{\mathsf T}-Z Y^{\mathsf T}-Z D Z^{\mathsf T},    K=(\beta \beta ^{\mathsf T}+L_c)/2+R.\end{gathered}
$$
One checks \(RX=Y\) using \(Z^{\mathsf T}X=I\) and \(Y^{\mathsf T}X=-D\). This gives the four prescribed moments and a positive definite Gram on the quotient by affine node values.

The first five seed rows use only earlier seeds and have row moments \((x_g,r_g)\). For the corrector columns at the first three nodes, send their required two weighted column moments into the two last correcting rows (nodes 3/4 and 1); the resulting two-by-two system is invertible. The penultimate corrector column needs only the last row because \(r_{3/4}=1/4\), and the last column needs nothing because \(r_1=1/2\). This yields the bottom-right five-by-five block of A in §1, whose only nonzero rows are (1/2,1,1/2,0,0) and \((-1,-1,-1,1,0)\). Fill each corrector's five seed-column entries with \(K_{g,h}/(\beta _g/2)\) minus the seed row entry and minus the corresponding just assigned same-node corrector-column entry. This gives exactly the table. By the four moments of K, the finished rows have their required two moments, and every seed column has its two weighted column moments after subtracting the already balanced corrector columns. Equivalently the whole resulting table has \(Me=Mc=0\). This is not a trial based on rounded feasibility or on commuting model operators.

The existing node-compression proof with a **strict** Gram gap off constants cannot reach order four: for such a matrix \(c^{\mathsf T}\) M c would be positive, while the order-four tree \(b^{\mathsf T}CAc=1/8\) forces \(c^{\mathsf T}Mc=0\). The present exact additional kernel and matching same-time state moments address that obstruction. This observation is not a fifth-order impossibility theorem; nor does a successful fit of the linear stability polynomial by itself imply a higher-order nonlinear theorem. The sharp fourth-order ceiling for the uniform class is established in Part II; Part I separates the unbounded pointwise autonomous class.

### 5. Attribution and literature bounds

The energy identity, confluent-node motivation, original autonomous examples and leading obstructions are from Ranocha–Ketcheson. Their Proposition 3.7 concerns commuting skew-symmetric families, Theorem 4.12 concerns an old second-order tableau for analytic autonomous ODEs, and their discussion of particular fourth-order autonomous methods is not the arbitrary-time result here. [Ranocha, IMA J. Numer. Anal. 41 (2021), 654–682](https://doi.org/10.1093/imanum/drz070) proves instability of many higher-order SSP methods, not a positive result for this signed paired scheme. [Sun–Wei–Wu, DOI 10.1137/22M1472218](https://doi.org/10.1137/22M1472218) treat a single bounded autonomous linear operator in their model equation. Old higher-order relaxation methods modify the effective step or the output; this method has one fixed ordinary Butcher tableau. The new result is the complete rational fourth-order table and the uniform stability argument for an affine stage Gram kernel tied to actual same-time state differences. Original title/identifier, nonautonomous order-four, confluent-node, affine-Gram and semibounded Hilbert searches did not expose the same table or a cited predecessor with these simultaneous quantifiers. Direct public GitHub repository-title searches under the same variants yielded no match. No general priority claim is made.

