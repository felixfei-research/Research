# Caflisch–Luke variance growth in scalar conductor and periodic Stokes models

**Felix Dongting Fei**  
December 24, 2026 (revised; original manuscript December 17, 2026)

**Abstract.** We prove particle-Palm variance lower bounds for two interacting sedimentation models in dimensions three and four. For the infinite stationary scalar floating-conductor model with exterior-only mass, finite-time sequential hard core and sufficiently large fixed separation, the lower bounds match the known upper orders: \(\sqrt T\) in dimension three and \(\log T\) in dimension four. For fully interacting mean-zero periodic rigid-particle Stokes flow, the directional variance is bounded below by order \(L\) and \(\log L\), respectively, under finite-time sequential hard core with fixed positive gap or under Matérn-I deletion. The vector lower bounds match the earlier upper orders wherever the original mixing hypotheses apply, in particular for Matérn-I.

The models differ both in the operator and in the limiting parameter. Part I concerns the infinite-volume scalar model with its original mass regularization. Part II concerns physical rigid motions in finite periodic boxes with no mass term. Equation and section numbers are local to each part.

## Part I: Sharp low-dimensional particle-variance growth in the scalar Caflisch–Luke problem

### 1. Statement and literature boundary

In [A. Gloria, *Commun. Pure Appl. Math.* 74 (2021), 1403–1452](https://doi.org/10.1002/cpa.21970), [author text, arXiv:1907.08182v3](https://arxiv.org/pdf/1907.08182v3), §1.1 question (III) asks for the second moment of the scalar velocity at a particle. For its massive regularization (1.3), Proposition 1.4 proves upper orders \(\sqrt T\) and \(\log T\) in dimensions 3 and 4, respectively. The text after the proposition and its §1.3 discuss the corresponding divergence as suggested by these upper bounds and by the explicitly solvable free-Laplacian comparison (1.11). A lower bound for the *interacting* scalar field, at a particle, is not a lower bound for that comparison field.

Take a Poisson process of unit intensity on \(\mathbb R^d\times[0,\tau]\) for fixed \(0<\tau<\infty\). Accept a proposed center in temporal order if there is no earlier accepted center at distance less than \(\rho\). The Penrose construction on all of \(\mathbb R^d\) gives the stationary hard-core process \(P=P_{\rho,\tau}\) of accepted centers. This is the *finite-time* hardcore Poisson example in Gloria's discussion below (1.8), equivalently the process of [Duerinckx–Gloria, *Ann. H. Lebesgue* 3 (2020), §3.4](https://www.numdam.org/item/10.5802/ahl.47.pdf#page=26) after rescaling its time coordinate and matching the minimum-center-distance convention.

Write \(B_z\) for the unit-volume ball around \(z\), \(\mathcal B=\bigcup_{z\in P}B_z\), and \(\theta=\mathbb P(0\in\mathcal B)\). All separations below are large enough that these balls are disjoint. The particle intensity equals \(\theta\). Put \(q_\theta=\theta/(1-\theta)\), \(m=T^{-1}\), and use unit force per particle. On each \(B_z\) the solution \(u_T\) is constant. We use precisely Gloria's weak equation, with the sign in (1.4): for compactly supported tests constant on the balls,
\[
a_P(u_T,\varphi)
=q_\theta\int_{\mathbb R^d\setminus\mathcal B}\varphi-\sum_{z\in P}\varphi(z),
\qquad
a_P(v,w)=\int\nabla v\cdot\nabla w
           +m\int_{\mathbb R^d\setminus\mathcal B}vw. \tag{1}
\]
In particular, the mass term is **not** integrated inside particles.

Write \(\mathbb E^0\) for particle Palm expectation, and \(V_T=\mathbb E^0[(u_T(0)-\mathbb E^0u_T(0))^2]\). There is a dimensional threshold \(\rho_*(d)\) such that for both \(d=3\) and \(d=4\), for every fixed \(\rho\ge\rho_*(d)\) and every fixed finite positive \(\tau\),
\[
V_T\asymp_{d,\rho,\tau}
\begin{cases}
\sqrt T,& d=3,\\
\log T,& d=4
\end{cases}
\qquad\text{for all sufficiently large }T. \tag{2}
\]
Only the lower bounds are new in (2). The proof uses the isolated proposal events of the original process without changing its distribution, and positive Green functions for (1), not an expansion in the inclusion intensity. Constants in (2) are allowed to depend on both fixed process parameters. There is no statement about the Stokes system, infinite-time parking, arbitrary stationary point processes, or the prefactor in (2).

Hereafter \(C,c>0\) may change. Where separation is increased, we specify which estimates have dimensional constants independent of \(\rho\). All equations in deterministic environments after a single point insertion keep the *same* value of \(q_\theta\) from the original intensity.

### 2. The known estimates and the particle-value Green function

Write \(\mathcal V_P\) for the closed subspace of \(H^1(\mathbb R^d)\) whose elements are constant on each \(B_z\). For \(m>0\), \(a_P\) is coercive there. For example, with all \(2B_z\) disjoint, a ball Poincaré inequality comparing its constant value with its surrounding fluid ring gives
\[
\int_{B_z}|v|^2\le C_d\left(\int_{2B_z\setminus B_z}|v|^2+
\int_{2B_z}|\nabla v|^2\right)\qquad(v\in\mathcal V_P). \tag{3}
\]
Summation gives the asserted coercivity with a coefficient depending on \(m\). For \(z\in P\), let \(G_z^P\in\mathcal V_P\) be the solution to
\[
a_P(G_z^P,\varphi)=\varphi(z),\qquad\varphi\in\mathcal V_P. \tag{4}
\]
The value \(\varphi(z)\) is its constant value on the ball; equivalently it is the integral on that unit-volume ball. In \(d>2\), the homogeneous Sobolev inequality bounds \(|\varphi(z)|\) by \(C_d\|\nabla\varphi\|_2\). Consequently \(\|\nabla G_z^P\|_2\le C_d\), independent of \(m\), and \(\int_{B_{r}(z)}|G_z^P|\le C_{d,r}\) for every fixed \(r\). Testing with the negative part gives \(G_z^P\ge0\). Symmetry of \(a_P\) gives the exact particle reciprocity
\[
G_z^P(x)=G_x^P(z)\qquad(x,z\in P). \tag{5}
\]

We will use the following consequence of Gloria's Lemma 2.7, whose point source as stated lies in the fluid away from the inclusions. For a fixed dimensional \(r_0\) and all \(|x-z|\ge 4r_0\),
\[
0\le G_z^P(x)\le C_d|x-z|^{2-d},\qquad
|\nabla G_z^P(x)|\le C_d|x-z|^{1-d}. \tag{6}
\]
The constants can be chosen depending only on \(d\) for \(\rho\) above a fixed dimensional threshold and \(T\) sufficiently large relative to the fixed \(\rho\). Here is a reduction which avoids applying that lemma at a source on a particle. Let \(r_b\) be the radius of the unit-volume ball. Choose \(r_0>10\max(1,r_b)\), and on \(r_b<r<2r_0\) solve the radial homogeneous equation \((m-\Delta)w=0\) with \(w(r_b)=0\), \(w'(r_b)=-1/|\partial B_{r_b}|\). Multiply by a fixed radial cutoff equal to 1 up to \(r_0\) and zero beyond \(3r_0/2\), and take the resulting function to be 0 inside \(B_z\). For \(\rho\ge 10r_0\) it belongs to \(\mathcal V_P\) and encounters no other particle. Integration by parts at the inner boundary of the fluid gives
\[
a_P(w,\varphi)=\varphi(z)+\int k_z\varphi .
\]
Here the flux is positive on that boundary because its outward normal in the fluid is the inward radial vector. The function \(k_z=(m-\Delta)w\) in the fluid is supported in the fixed annulus \(r_0<|y-z|<3r_0/2\) and has uniformly bounded \(L^1\) norm for \(0<m\le1\) by the radial ODE on a fixed interval. Its support is at positive, fixed distance from all inclusion neighborhoods excluded for the point source in Lemma 2.7. Thus \(G_z^P=w-\int G_{T,P}(\,\cdot\,,y)k_z(y)\,dy\), using the ordinary fluid-source Green representation of that lemma (also used in Gloria §3.2). The far-field bounds (2.9)–(2.10) in that paper apply to the integral. Dropping their exponential factors gives (6). A representative of \(G_z^P\) is locally Lipschitz away from the source neighborhood by the gradient bound, including across the flat particle interiors.

We use three other inputs from the original work. The deterministic Lemma 2.1 gives existence and uniqueness in \(H^1_{\mathrm{uloc}}\) with the stated constraints for every separated configuration, also if it has been changed in one ball. Its Theorem 1.3 and Proposition 1.4, applied to \(P_{\rho,\tau}\), give
\[
\sup_{T\ {\rm large}}\mathbb E|\nabla u_T(0)|^2<\infty,\qquad
m\mathbb E|u_T(0)|^2\longrightarrow 0,\qquad
\mathbb E|u_T(0)|^2\lesssim_{\rho,\tau}
\begin{cases}\sqrt T,&d=3,\\\log T,&d=4.\end{cases} \tag{7}
\]
The quantities in (7) are spatially averaged in the original estimates when necessary; stationarity gives their displayed single-point versions. The required multiscale Poincaré inequality is (1.8) of Gloria. Duerinckx–Gloria, §3.4, Proposition 3.5, states it for the dilute parameter range \(\tau(\rho/2)^d\le1\). For completeness, the same stabilization argument gives the needed non-uniform constants at every fixed finite \(\tau\), as follows.

Write the raw Poisson input as independent restrictions to unit spatial cubes times \([0,\tau]\). If the input in a block cube \(Q\) of side \(2\ell+1\) is replaced, a changed acceptance outside \(Q\) requires a time-increasing chain of raw proposals in the common exterior, starting within distance \(\rho\) of \(Q\), with all successive spatial jumps at most \(\rho\). Indeed an outside proposal can change its decision only through an earlier proposal at distance at most \(\rho\) which was changed; trace backwards until the last point in \(Q\) in forward time. Almost surely there is no infinite time-decreasing chain from a point in any bounded set, by the same factorial-moment estimate given next, applied to decreasing times. This is the action-radius construction of Duerinckx–Gloria §3.4. An admissible radius is \(2\rho+2\) plus the maximal distance reached by any such exterior chain, with supremum zero if none. As in their hypothesis (c) of Theorem 2.8, the event that this radius exceeds \(r\) is measurable from the exterior input inside the \(r\)-collar of \(Q\): after subtracting the deterministic margin, stop the chain at the first crossing of the reduced distance, which overshoots by at most \(\rho\). For \(r\) below the deterministic margin the event is automatic. This radius is defined from the unchanged exterior and is valid for every replacement of the interior.

For \(k\ge1\), the expected number of exterior chains with \(k\) vertices whose first vertex lies in the \(\rho\)-collar is bounded by
\[
 C_{d,\rho}(\ell+1)^{d-1}\, |B_\rho|^{k-1}\,\frac{\tau^k}{k!}. \tag{7a}
\]
This follows from the Poisson factorial moment formula: integrate the first location over the collar, each next over a \(\rho\)-ball, and the times over the ordered simplex in \([0,\tau]^k\). A chain reaching distance comparable to \(r\) must have a prefix of length at least \(c_\rho r\). By (7a) the tail of the action radius is bounded by \(C_{d,\rho,\tau}(\ell+1)^{d-1}\exp[-c_{d,\rho,\tau}r\log(2+r)]\), with constants enlarged for small \(r\). This gives (2.8) of Duerinckx–Gloria for large \(\ell\) and their \(\pi_0\) condition for \(\ell'\le\ell/4\), by absorbing polynomial factors into the superexponential tail. Their Theorem 2.8, (2.9), therefore gives (1.8) of Gloria after rescaling the integration radius, with constants allowed to depend on \(d,\rho,\tau\). This is an application of their original action-radius proof at a fixed horizon, not an assertion of bounds uniform in the horizon or density. We do not assume any multiscale inequality for the auxiliary grid-conditioned law below; (7) is only used for the original process.

### 3. A uniform positive Green mass on every intermediate annulus

Fix \(z\in P\), let \(R\ge C_d(\rho+1)\), and take a smooth \(0\le\chi_R\le1\) equal to 1 on \(B_R(z)\), zero outside \(B_{2R}(z)\), with first and second derivatives bounded by \(C_d/R\) and \(C_d/R^2\). Flatten it near each particle by replacing it with
\[
\phi_R=\chi_R+\sum_{z'\in P}\xi_{z'}\big(\chi_R(z')-\chi_R\big),
\]
where the translates \(\xi_{z'}\) of a fixed smooth \(0\le\xi\le1\) equal 1 on the unit-volume ball and have disjoint supports of fixed dimensional radius. The function \(\phi_R\) is admissible in (4), has \(\phi_R(z)=1\), lies between 0 and 1, and is supported in \(B_{2R+C_d}(z)\). The difference from \(\chi_R\) has gradient bounded by \(C_d/R\), with support in the union of the fixed neighborhoods of centers within a fixed distance of \(R\le |x-z|\le2R\). There are at most \(C_d(R/\rho)^d\) such centers by packing. From (6) we obtain
\[
\left|\int\nabla G_z^P\cdot\nabla(\phi_R-\chi_R)\right|
\le C_d \rho^{-d}. \tag{8}
\]
The identity (4), the bound \(\int_{B_{2R+C_d}(z)}G_z^P\le C_dR^2\) from (6) and the local Sobolev bound, and (8) give
\[
1\le\int\nabla G_z^P\cdot\nabla\chi_R+C_d\rho^{-d}+C_d\,mR^2.
\]
Increase the fixed threshold \(\rho_*(d)\) so the first error is at most \(1/4\). Fix \(\kappa(d)>0\) so the second is at most \(1/4\) when \(R\le\kappa\sqrt T\). The dimensional nature of the constants in (6) makes this choice possible. Integrating against \(-\Delta\chi_R\), and using positivity, gives
\[
\int_{\{R<|x-z|<2R\}}G_z^P(x)\,dx\ge c_d R^2. \tag{9}
\]
It follows that some point in this shell has \(G_z^P\ge c_dR^{2-d}\). The gradient bound (6) then gives a ball of radius \(\delta R\), centered at such a point and contained in \(R/2<|x-z|<3R\), throughout which
\[
G_z^P(x)\ge c'_d R^{2-d}. \tag{10}
\]
Here \(\delta\in(0,1/20)\) is a sufficiently small dimensional constant. We do not need a pointwise lower bound at every pair of sufficiently distant particles.

### 4. Insertion of a single conductor: monopole plus lower-order error

Suppose \(P^+=P^-\cup\{z\}\) is still separated by \(\rho\). Set \(u^\pm=u_{T,P^\pm}\) with the same forcing constants. Let \(B=B_z\), \(\overline u^-_B=\int_Bu^-\) (the volume is one), let \(\zeta_z=1\) on \(B\) be a smooth cutoff supported in a fixed neighborhood \(D_z\) intersecting no other particle, and set \(r_z=\zeta_z(u^--\overline u^-_B)\). The field \(u^--r_z\) is constant on all \(P^+\) particles. Ordinary Poincaré on the fixed neighborhood with the average on \(B\) gives
\[
\|r_z\|_2+\|\nabla r_z\|_2\le C_d\left(\int_{D_z}|\nabla u^-|^2\right)^{1/2}=C_d M_z .
\]
Test the two versions of (1) with any compactly supported \(\varphi\) which is constant on the \(P^+\) particles. Both equations admit that test. The right side loses exactly \((1+q_\theta)\varphi(z)\) upon inserting \(B\), and the exterior-only mass term of \(u^-\) loses \(m\overline u^-_B\varphi(z)\). Hence
\[
a_{P^+}\big(u^+-(u^--r_z),\varphi\big)
=\left(-\frac1{1-\theta}+m\overline u^-_B\right)\varphi(z)
 +a_{P^+}(r_z,\varphi). \tag{11}
\]
The use of (11) with a noncompact energy test is justified directly: its right side is a bounded linear functional on \(\mathcal V_{P^+}\), so Lax–Milgram gives a solution \(e\in\mathcal V_{P^+}\) of this localized difference problem. Then \(u^--r_z+e\) belongs to the deterministic \(H^1_{\rm uloc}\) class and solves the original \(P^+\) equation for compact tests. By the cited deterministic uniqueness it equals \(u^+\). Thus the difference in (11) is exactly \(e\), not just a local formal difference.

Take the test \(G_x^{P^+}\) for an existing distant particle \(x\in P^-\). Since \(r_z\) vanishes there, (4), (5), and (11) give the exact identity
\[
 u^-(x)-u^+(x)
= \frac{G_x^{P^+}(z)}{1-\theta}
 -m\overline u^-_B\,G_x^{P^+}(z)
 - a_{P^+}(r_z,G_x^{P^+}). \tag{12}
\]
When \(|x-z|\asymp R\) and \(R\) is large, the absolute value of the two error terms is at most
\[
C_d\Big(m|\overline u^-_B|\,R^{2-d}
        +M_z(R^{1-d}+m R^{2-d})\Big). \tag{13}
\]
In particular the gradient part of the response to forcing the new equipotential has one more inverse power of distance than the monopole. Estimate (13) follows from (6) on the fixed neighborhood \(D_z\); it does not assume deterministic smallness of \(M_z\) or the sign of the response for each configuration. Reciprocity in (12) is important: with the observer fixed and each source ball already present, all the main terms are the values of a *single* Green function in the same sample.

### 5. Independent insertions in the unmodified process

Choose deterministic cubes \(Q_j\) centered at \(Lj\), \(j\in\mathbb Z^d\), of side \(L>4(\rho+3)\). In each take a core \(C_j=B_1(Lj)\) (here of radius 1), and an annular guard \(B_{\rho+2}(Lj)\setminus C_j\), spatially disjoint between cells. Call the cell active, \(A_j=1\), if there are no raw Poisson proposals in its guard during \([0,\tau]\), and the core has zero or one proposal during that interval. The \(A_j\) are independent with a common probability \(s>0\). In an active core let \(b_j\) be the proposal count. Conditional on activity its law is Bernoulli(\(p\)), \(p=\tau |C_j|/(1+\tau |C_j|)\in(0,1)\). If \(b_j=1\), denote the location of its proposal by \(z_j\) and expose its time. If \(b_j=0\), generate an independent ghost location \(z_j\) and time with the same uniform law in the core and time interval. This does not change the law of the original proposals.

Expose the background sigma-field \(\mathscr F\) consisting of the entire raw process outside the cores, the activity indicators, the full proposals in inactive cores, and the candidate location and time in each active core, but not the remaining \(b_j\). Conditional on \(\mathscr F\), the bits on active cells are independent Bernoulli(\(p\)); this follows from independent Poisson core counts and independent raw guards, with the location/time conditional laws equal under the two possible counts. In an active core the proposal, when present, is isolated among all raw proposals at the exclusion distance. It is necessarily accepted and its addition or removal has no effect on the acceptance decisions anywhere else. Indeed it has no neighbor at that distance among the raw proposals, before or after its time. Thus, conditional on \(\mathscr F\), exposing or flipping a bit changes the original accepted process only by the presence of \(z_j\). In particular there is no need for a stability estimate of the chronological algorithm under general point resampling.

Put \(S_j=\mathbf1_{A_j=1}b_j\) (zero on inactive cells). The \(S_j\) are independent Bernoulli with positive parameter \(sp\), since the underlying core and guard sets are disjoint. The single observer used below is \(z_0\) on \(S_0=1\). It is an actual accepted particle, but, after \(\mathscr F\) is exposed, it is a fixed location and requiring its acceptance is *only* the condition \(b_0=1\). The proof does not assert independence of bits under the law of an arbitrarily chosen Palm point.

### 6. From shell mass to Palm variance

Let \(\overline u_T=\mathbb E^0 u_T(0)\). By stationarity and the particle Campbell identity, with unit ball volume and \(|Q_0|=L^d\),
\[
 \theta L^d V_T
 =\mathbb E\!\sum_{z\in P\cap Q_0}(u_T(z)-\overline u_T)^2
 \ \ge\ \mathbb E\big[S_0(u_T(z_0)-\overline u_T)^2\big]. \tag{14}
\]
The square is integrable by (7) and the particle second-moment identity
\(\theta\mathbb E^0[u_T(0)^2]=\mathbb E[1_{\mathcal B}(0)u_T(0)^2]\), which holds because the field is constant on the disjoint unit-volume balls. Using \(\mathscr F\) and conditioning only on \(b_0=1\) when active, let \(d_j(\mathscr F)\) be the difference of the conditional means observed at \(z_0\) between \(b_j=0\) and \(b_j=1\); take \(d_j=0\) if \(A_0A_j=0\), and omit \(j=0\). The other bits are still independent. The mean-centered normalized bits \((b_j-p)/\sqrt{p(1-p)}\) are orthonormal for this conditional law, each with coefficient \(-\sqrt{p(1-p)}d_j\) when projected on the centered output. Bessel's inequality, first for a finite list and then by monotone convergence, yields
\[
\theta L^d V_T\ge p^2(1-p)
\sum_{j\ne0}\mathbb E[A_0A_j d_j(\mathscr F)^2]. \tag{15}
\]
This is a lower bound by the first orthogonal projections, not a reversal of the Efron–Stein upper bound.

For a shell radius \(R\), set \(J_R=\{j:R/4\le |Lj|\le4R\}\). Assume \(R\) is above a sufficiently large fixed threshold and \(R\le\kappa\sqrt T\). On \(S_0 S_j=1\) evaluate (12) on the **actual** environment \(P\), with \(x=z_0,z=z_j\), and with \(P^-=P\setminus\{z_j\}\). Conditional independence and the equality of the environments off the single ball give
\[
p^2\sum_{j\in J_R}\mathbb E[A_0 A_j d_j]
=\mathbb E\sum_{j\in J_R} S_0 S_j\,
\big(u_{T,P\setminus\{z_j\}}(z_0)-u_{T,P}(z_0)\big), \tag{16}
\]
where terms with zero indicators are interpreted as zero. In particular after inserting all the actually present source balls, the main terms in (16) use the *same* \(G_{z_0}^{P}\) for each sample with \(S_0=1\).

We first lower bound that main sum even though the Green function depends on the cell bits. For each such sample, (10) produces a ball of radius \(\delta R\) in the annulus, of unknown location, throughout which \(G_{z_0}^{P}\ge cR^{2-d}\). Use a fixed deterministic mesh of finitely many coarse cubes of side \(c_\delta R\) covering \(B_{4R}(0)\) with small enough side that any such ball contains a full mesh cube in its concentric half-ball. The number of coarse cubes is bounded independently of \(R\); for all sufficiently large \(R\) each relevant cube contains at least \(c_{\delta,L}R^d\) of the \(Lj\), and a ghost location is within 1 of its center \(Lj\). Independently of the realized Green function, conditional on \(S_0=1\) there is probability at least \(1-Ce^{-cR^d}\) that *every* one of these coarse cubes contains at least \(c'_{\delta,L,s,p}R^d\) centers \(Lj\) with \(S_j=1\) (omitting \(j=0\)). This is the binomial Chernoff inequality and a finite union bound. In particular the cube contained in the high-value ball has that many accepted \(z_j\), all in the high-value ball, and all their indices are in \(J_R\). Indeed its center lies in the enlarged shell relative to \(z_0\), \(|z_0|\le1\), and the shell \(J_R\) includes a fixed extra margin. Since \(G_{z_0}^{P}\ge0\) also outside this ball,
\[
 \mathbb E\!\left[S_0\sum_{j\in J_R} S_j G_{z_0}^{P}(z_j)\right]
 \ge c R^2. \tag{17}
\]
No independence between a Green function and local occupancy was used: the good-count event holds simultaneously for all coarse cubes.

For the errors in (12), observe that for a nonnegative functional \(Z\) of \(P\setminus\{z_j\}\) and the fixed observer and candidate coordinates,
\[
\mathbb E\big[S_0S_j\,Z(P\setminus\{z_j\},z_j,z_0)\big]
=\frac{p}{1-p}\,
\mathbb E\big[S_0 A_j(1-b_j)\,Z(P,z_j,z_0)\big] . \tag{18}
\]
Here \(j\ne0\); this is conditioning on \(\mathscr F\) and all the bits except \(b_j\), so the configurations and coordinates coincide on the two branches. On the right the solution is that of the *original* process. Each \(z_j\) lies in its known core. Thus the local moments for (13) are bounded in expectation by the unconditioned moments in a fixed-radius enlarged ball centered at \(Lj\), multiplied by \(p/(1-p)\). From stationarity and (7), uniformly in \(j\),
\[
\mathbb E[S_0S_j M_{z_j}]\le C,\qquad
m\,\mathbb E[S_0S_j|\overline u^-_{B_{z_j}}|]=o(1).
\]
Since \(mR\le 1\) in the range considered for all large \(T\), the total expected absolute error in (16), from (13) and \(|J_R|\le CR^d\), is at most \(C R+o(1)R^2\), with the little-oh uniform in \(R\) in this range. Combining (16)–(18) and choosing the fixed lower threshold for \(R\) sufficiently large gives
\[
 \sum_{j\in J_R}\mathbb E[A_0A_j d_j]\ge cR^2.
\]
Cauchy–Schwarz on environment and cell index now yields
\[
 \sum_{j\in J_R}\mathbb E[A_0A_j d_j^2]
 \ge\frac{(\sum_{j\in J_R}\mathbb E[A_0A_j d_j])^2}
 {\sum_{j\in J_R}\mathbb E[A_0A_j]}
 \ge c R^{4-d}. \tag{19}
\]
For \(d=3\), take one shell with \(R=\kappa\sqrt T\) in (15). For \(d=4\), use \(R_n=R_{\min}32^n\) up to \(\kappa\sqrt T\). The index sets \(J_{R_n}\) are disjoint and their number is at least \(c\log T\) for all large \(T\). Bessel's sum in (15) allows their contributions from (19) to be added; no separate independence of shell outputs is asserted. This proves the lower bounds in (2). The upper bounds follow directly from (7) and the particle second-moment identity after (14).

A direct consequence, if phrased in the global stationary field language, is the absence of a square-integrable stationary full field \(u\) with finite-energy gradient solving the massless equation in the stationary weak space, at these parameters. Otherwise testing the subtracted stationary equations for \(u_T-u\) gives a uniform exterior \(L^2\) bound for \(u_T\), by Cauchy–Schwarz applied to the forcing \(-m u\) on the exterior. The uniform gradient bound in (7) and the disjoint shell extension estimate (3), summed per volume by stationarity, then give a uniform full \(L^2\) bound and hence a uniform particle second moment. This contradicts (2). This does not assume that the stationary-gradient corrector of the original work can otherwise be assigned a stationary, square-integrable additive normalization.

### 7. Provenance and limits

- The main prior is the original Gloria theorem on existence and its upper bounds; the sparse-array point-source Green estimate, deterministic uniqueness, quantitative moment estimates, and the action-radius multiscale inequality method for the specified process are all inputs. The independent guarded-bit extraction inside that process, exact signed insertion paired with the particle-value Green, positivity-driven shell mass lower bound, and conditional first-projection argument at real particles give the missing lower bounds here. The occupancy sampling argument is about the actual finite-time process, not an independently thinned proxy.
- [Duerinckx–Gloria, *Sedimentation of random suspensions and the effect of hyperuniformity*, arXiv:2004.03240](https://arxiv.org/pdf/2004.03240) develop upper estimates for the vector Stokes problem and the improvement under hyperuniformity. Their [*Batchelor's formula and infrared renormalization for sedimentation*, arXiv:2607.09995](https://arxiv.org/pdf/2607.09995), Theorem 1.4 and [§5.2 near Eq. (5.3)](https://arxiv.org/pdf/2607.09995#page=75), derive the dilute mean correction and explicitly distinguish prior fluctuation upper estimates from the expected growth. Those works do not supply (2) for the fully interacting scalar model. The free-kernel calculation in the original Gloria §1.3 is also credited; the Green in (12) is not that free kernel.

## Part II: The Caflisch–Luke variance lower bounds for genuine periodic rigid-particle Stokes flow

### 1. Setting and scope

For \(d\in\{3,4\}\) and side L, run the finite-time Poisson sequential hard-core process on the flat torus \(Q_L=(\mathbb R/L\mathbb Z)^d\). Raw proposals have intensity one on \(Q_L\times[0,\tau]\), \(\tau>0\) fixed. Accept a proposal when no earlier accepted center is at torus distance less than \(\rho\), where \(\rho>2\) is fixed. Denote the resulting set by P and the union of the unit-radius balls at its centers by I. One may alternatively use Matérn-I deletion: use a spatial Poisson process of any fixed positive intensity and retain exactly the points without any other raw point at distance less than \(\rho\). All results below expressly refer to the original law of the indicated process, not a thinning imposed on the Stokes equation to simplify its solution.

Use the periodic, mean-zero, fully interacting Stokes suspension of [Duerinckx–Gloria, Ann. PDE **8**, Article 2 (2022)](https://doi.org/10.1007/s40818-021-00115-0), [author text](https://arxiv.org/html/2004.03240), (1.1)–(1.5), with rigid balls, equal gravitational force per unit particle volume, zero particle torques, and the compensating periodic backflow on the fluid. Write \(u_{P}\) for the full velocity (including rigid motions on balls), e for a fixed unit gravity, and \(V_x(u)=|B(x)|^{-1}\int_{B(x)}u\) for particle translation. The Palm law below selects a typical particle by intensity, not a typical spatial point.

**Theorem.** For every fixed choice of \(\tau,\rho\) (or the indicated Matérn-I intensity and \(\rho\)), and all sufficiently large L, the actual translation has
$$
\operatorname{Var}^0\!\big[e\cdot V_0(u_P)\big]\ \ge\
c_{d,\rho,\tau}\begin{cases}L,&d=3,\\ \log L,&d=4.\end{cases} \tag{1}
$$
The same lower orders hold for the convention of sampling the environment conditional on being nonempty and then choosing a uniform particle within that environment. Thus the result already holds for the component along gravity, and in particular for the trace of the velocity covariance. It is not a statement about a spatially recentered velocity relative to its surrounding fluid.

The orders match the earlier upper orders in the class covered by the original (Mix+) theorem; in particular the finite-range Matérn-I law has the matching two-sided orders. The lower proof for finite-time sequential hard core works at every fixed positive horizon and every strictly positive interparticle gap without an assumption of (Mix+), a quantitative Green-function estimate, or a diluteness expansion. This does not settle the physically walled finite-container setting, the infinite-time parking model, dynamics of resuspension, or the leading constants.

The 2022 paper displays upper bounds on the standard deviation in (1.10) and labels their sharpness expected. Its introduction also speaks of “linear divergence,” but that is not a two-sided theorem. The authors' [2026 preprint, arXiv:2607.09995, §5.2 around (5.3)](https://arxiv.org/html/2607.09995#S5.SS2) explicitly distinguishes the predicted 3D divergence from their previous upper result. For \(d=4\) we use the 2022 standard-deviation normalization rather than an ambiguous logarithmic exponent attached to variance in the 2026 discussion. The 2026 paper's main result on the mean relative speed is not at issue here.

### 2. Variational normalization and the only prior-scale input needed for the lower bound

Let \(b=|B(0,1)|\) and \(\lambda_P=b\,\#P/L^d\) be the realized, not averaged, solid volume fraction. Let H be the space of mean-zero periodic \(H^1\) solenoidal velocities, with
$$
a(v,w)=\int_{Q_L}\nabla v:\nabla w,\qquad \|v\|_a^2=a(v,v).
$$
In H this also equals the form with \(2D(v):D(w)\) by periodic integration by parts and zero divergence. Let \(H_{P}\) be its closed subspace of fields with \(D(v)=0\) on every ball at a center in P. Their restriction to a ball is a rigid motion, and average on the ball is exactly its translation. The placement gap implies \(\lambda_P\le(2/\rho)^d<1\) on all sufficiently large tori by packing the disjoint balls of radius \(\rho\)/2.

The pressure and force/torque conditions (1.2), (1.4), (1.5) of the cited source give, for \(v\in H_P\),
$$
a(u_P,v)=-\frac{\lambda_P}{1-\lambda_P}\int_{Q_L\setminus I}e\cdot v
+b\sum_{x\in P}e\cdot V_x(v)
=\frac{b}{1-\lambda_P}\sum_{x\in P}e\cdot V_x(v).
$$
Here the boundary rotations couple to the zero torque, and the second equality uses zero full spatial mean of v and the exact volume average of the rigid motion on each ball. Thus for the rescaled field \(w_P=(1-\lambda_P)u_P\),
$$
a(w_P,v)=b\sum_{x\in P} e\cdot V_x(v)=\int_{Q_L}\mathbf1_I e\cdot v,\qquad v\in H_P. \tag{2}
$$
The rescaling and rigid-space projection are prior: see [Duerinckx–Gloria (2022), Remark 1.1(a)](https://arxiv.org/html/2004.03240). This removes exactly the random change in the compensating backflow when the particle count changes. Both equations are the unique mean-zero variational problems by coercivity in H. The solution is measurable in the random configuration, e.g. by Galerkin approximation on H followed by the penalty limit for the nonnegative term \(M\int_I |D(v)|^2\) as \(M\to\infty\); in that limit the energy bounds give the constraint and identify the unique mean-zero solution. Ball averages are continuous on \(H^1\) for fixed L and ball radius.

We need only the uniform energy bound
$$ \mathbb E\|w_P\|_a^2\le C L^d. \tag{3} $$
For self-containment this follows from covariance of the occupation field. The rule inside a fixed bounded set can be computed from the raw configuration in a surrounding radius r except when a backwards influence chain reaches its boundary. Each chain follows raw points at distinct, strictly decreasing marks with successive jumps \(\le\rho\). Expected numbers of initial chains of m vertices, starting in a fixed-volume region, are bounded by \(C\tau(\tau|B_\rho|)^{m-1}/m!\) by the Poisson factorial moment formula; the bound remains valid with torus distances for \(L\gg\rho\). In the Matérn-I rule the dependence radius is deterministic, with no chains. The occurrence indicator at a given spatial point depends on accepted centers within distance one. Truncate the determination at radii one fourth the periodic distance of two queried points; the truncated indicators are independent, and a failure requires a chain of length at least a fixed positive multiple of that distance. This gives a uniform integrable bound on \(|\operatorname{Cov}(1_I(0),1_I(x))|\), e.g. \(C\exp(-cr\log(2+r))\) for periodic distance r sufficiently large.

In Fourier variables normalized by the mean over \(Q_{L}\), the nonzero modes of \(1_{I}\) then have expected squared coefficients at most \(CL^{-d}\). Test (2) with \(w_{P}\) and use duality with the mean-zero quadratic gradient norm. It bounds \(\|w_P\|_a^2\) by \(L^d\sum_{k\ne0}|\widehat{1_I}(k)|^2/(2\pi|k|/L)^2\). At \(|k|\le L\), the expected sum after multiplication by \(L^d\) is bounded by \(CL^2\sum_{0<|k|\le L}|k|^{-2}\le CL^d\), since \(d>2\). At higher modes use the bounded factor and Parseval for \(1_{I}\). This proves (3). The free quadratic norm is used only in this upper energy estimate, never to lower bound the interacting velocity response.

### 3. Local solenoidal flattening, actual independent insertions, and first projections

Fix \(1<b_1<\rho/2\). For any \(H^1\) solenoidal v on \(B(x,b_1)\), and any constant q, one can construct a solenoidal \(R_x(v,q)\) supported in that ball, equal to \(v-q\) on B(x,1), with
$$
\|\nabla R_x(v,q)\|_2\le C_\rho\big(\|\nabla v\|_{L^2(B(x,b_1))}+
                                      \|v-q\|_{L^2(B(x,b_1))}\big).
\tag{4}
$$
Take a cutoff times \(v-q\), equal to it on the unit ball, and subtract the zero-boundary Bogovskii solution for its divergence on the annulus. That divergence is supported in the annulus and has zero integral since it is the divergence of the full compact cutoff vector. The usual annulus bound proves (4). All these local correctors have zero mean on the torus: after lifting their compact supports, the integral of each component equals the integral of \(\operatorname{div}(x_lR_x)=0\). If q is the ball or annulus-neighborhood average of v, the right side is bounded by \(C_\rho\|\nabla v\|\) on the larger ball. The correctors at distinct accepted centers have disjoint supports. We only use (4), not a Stokeslet estimate.

Take a torus grid \(X_{i}\) with m cells per side, \(m=\lfloor L/\ell\rfloor\) for fixed \(\ell\gg\rho+3\), \(N=m^d\), so the spacing \(L/m\) is uniformly bounded above and below independently of L. A cell is active (\(A_{i}=1\)) if there are no raw proposals in a concentric guard out to radius \(\rho\)+2 around its center outside a radius-one core, and the core count is zero or one. The guards and cores for different cells are disjoint. On active cells the core count \(b_{i}\) is a Bernoulli(p), with p strictly between zero and one. Reveal the background sigma-field F consisting of the indicators \(A_{i}\), all proposals outside the cores, the proposals of inactive cores, and an independent uniform position/time for each vacant active core, paired with the real position/time for an occupied active core. These vacant marks change no process law. Given F, the \(b_{i}\) on active cells are independent with common success probability p. An active core's real proposal, if present, is isolated from every other raw proposal at the exclusion distance. Therefore it is accepted and flipping its bit changes the accepted process by just that one entire inclusion, for either selection rule. Put \(S_i=A_i b_i\), zero when inactive, and denote the real or ghost center by \(z_{i}\) in its core. The \(S_{i}\) are independent across cells with common successful probability \(s>0\). In particular if \(\kappa_L=\mathbb E[\#P]/L^d\), then \(0<c\le\kappa_L\le C\). The grid does not condition or alter the actual sedimentation law.

Let \(Y_i=e\cdot V_{z_i}(w_P)\) on \(S_{i}=1\), defined arbitrarily otherwise, and \(d_{ij}\)(F) be its conditional mean at \(b_{j}=1\) minus at \(b_{j}=0\), each additionally conditioned on \(b_i=1\), for \(i\ne j\) and \(A_iA_j=1\). Put \(d_{ij}=0\) outside that case, and put \(d_{ii}=0\). On \(A_{i}=1\), under F and \(b_i=1\), the centered normalized other bits are orthonormal in conditional \(L^2\). Their coefficients against \(Y_{i}\) are \(\sqrt{p(1-p)}d_{ij}\). Consequently, with any constant \(m_{0}\),
$$
\mathbb E\sum_{x\in P}(e\cdot V_x(w_P)-m_0)^2
\ \ge\ \sum_i\mathbb E[S_i(Y_i-m_0)^2]
\ \ge\ p^2(1-p)\sum_{i\ne j}\mathbb E[A_iA_jd_{ij}^2]. \tag{5}
$$
Define the deterministic matrix \(D_{ij}=\mathbb E[A_iA_jd_{ij}]\), including zero diagonal. Its Frobenius norm squared is no larger than the last sum without the prefactor, by Jensen. The left side of (5) is exactly \(\kappa_L L^d\) times the Palm second moment about \(m_{0}\) by the Campbell identity. All relevant second moments are finite for each L, e.g. by periodic Sobolev and the deterministic energy bound of the bounded functional (2). Equation (5) is a lower bound from orthogonal projections; no independence is asserted after an unrestricted Palm choice and no Efron–Stein inequality is being reversed.

### 4. The exact influence identity on one common suspension

On \(S_{j}=1\) use the actual P and \(P^-=P\setminus\{z_j\}\). Let \(w^-=w_{P^-}\), and let \(r_j=R_{z_j}(w^-,q_j)\) from (4), with \(q_{j}\) a local spatial average. Then \(\|r_j\|_a\le C_\rho M_j\), where \(M_j=\|\nabla w^-\|\) on \(B(z_j,b_1)\), and \(w^--r_j\) belongs to \(H_{P}\). Testing both equations (2) against the same \(v\in H_P\) gives
$$
a(w_P-(w^--r_j),v)=b\,e\cdot V_{z_j}(v)+a(r_j,v).
\tag{6}
$$
Only measurements with \(i\ne j\) will be used, so \(r_{j}\) vanishes on the observation ball. For each present active center define \(g_i\in H_P\) to be the Riesz representer of \(e\cdot V_{z_i}\). By the mean-zero periodic Sobolev inequality and the fixed unit ball average, \(\|g_i\|_a\le C_d\) for \(d>2\), uniformly in L and P. Thus the actual difference at i induced by adding j is exactly
$$
e\cdot V_{z_i}(w_P-w^-)=b\,a(g_i,g_j)+a(r_j,g_i),\qquad i\ne j. \tag{7}
$$
In (7) \(g_{i}\) and \(g_{j}\) are in the same \(H_{P}\) for every occupied pair in a sample. This is the needed reciprocity; no random environment with j absent appears in the main symmetric matrix. The environment without j is used only in \(r_{j}\) and its error norm.

The removal conditional law also gives a uniform energy cost. For the nonnegative local \(M_j^2\) with ghost coordinates as above,
$$
\mathbb E[S_j M_j^2]=\frac{p}{1-p}\,
\mathbb E\!\left[A_j(1-b_j)\int_{B(z_j,b_1)}|\nabla w_P|^2\right]\le C.
\tag{8}
$$
The equality follows by conditioning on all but \(b_{j}\) and identifying the unchanged background. The last inequality is (3) and stationarity, after embedding the random ball in a fixed-radius neighborhood of its grid center. In particular \(\mathbb E\sum_j S_j M_j^2\le CL^d\). Similarly (7) integrated over \(S_{i}\) \(S_{j}\) weights equals \(p^2D_{ij}\) by conditioning on all but the two specified bits, or by first taking the conditional mean in \(b_{j}\) with \(b_{i}\) fixed to one.

For deterministic real weights \(f_{i}\) with \(|f_i|\le1\) set \(\Psi=\sum_i S_i f_i g_i\in H_P\) and \(F_P(v)=\sum_i S_i f_i e\cdot V_{z_i}(v)\), so that \(a(\Psi,v)=F_P(v)\). Then (7), together with the zero diagonal in D, gives the exact identity
$$
p^2\sum_{i,j}f_iD_{ij}f_j=
\mathbb E\!\left[
 b\|\Psi\|_a^2-b\sum_i S_i f_i^2\|g_i\|_a^2
 +a\!\left(\sum_j S_j f_jr_j,\Psi\right)
 -\sum_i S_i f_i^2a(r_i,g_i)
 \right]. \tag{9}
$$
The forcing field of \(F_{P}\) is the sum of signed unit-ball indicators with coefficient \(f_{i}\)/b times e on disjoint balls. Its \(L^2\) norm is \(O(L^{d/2})\). Periodic mean-zero Poincaré therefore gives the deterministic bound \(\|\Psi\|_a\le CL^{d/2+1}\), for every such choice of f. Disjoint supports of \(r_{j}\), followed by Cauchy–Schwarz and (8), give \(\mathbb E\|\sum_j S_j f_jr_j\|_a\le CL^{d/2}\). Both diagonal terms in (9) have expected absolute value \(O(L^d)\), by the uniform bounds on \(g_{i}\), (8) and the bound on the number of cells. Hence
$$
p^2 f^T D f\ \ge\ b\,\mathbb E\|\Psi\|_a^2-C L^{d+1} \tag{10}
$$
with one constant for the entire bounded weight family, not just for fixed modes. This is where a sum of correlated signed responses is controlled: the main term is an energy and the disjoint local correctors are summed before applying the energy inequality.

### 5. Many low-frequency tests, and the actual Palm result

For a nonzero integer \(k\in\mathbb Z^d\) let \(f_i=\sin(2\pi k\cdot X_i/L)\), \(v_0(x)=e_k\sin(2\pi k\cdot x/L)\), with \(e_k=e-k(k\cdot e)/|k|^2\). Thus \(v_{0}\) is mean-zero and solenoidal. Restrict k to \(|k\cdot e|\le3|k|/4\) and \(|k|\le c_0\sqrt L\); then \(|e_k|^2\ge7/16\). Flatten \(v_{0}\) to the constant \(v_0(y)\) at every actual particle \(y\in P\) using (4) on that ball (not just the active cells), subtracting the local \(R_y(v_0,v_0(y))\). The resulting \(v\in H_P\) is mean-zero and has \(a(v,v)\le CL^{d-2}|k|^2\). Indeed the Lipschitz constant of \(v_{0}\) is \(O(|k|/L)\), every local correction costs \(O(|k|/L)\) in gradient, the supports are disjoint, and their number is \(O(L^d)\). At a present active center,
$$
e\cdot V_{z_i}(v)
=|e_k|^2 f_i+O(|k|/L)
$$
uniformly, since the ghost/real displacement from \(X_{i}\) is at most one. Grid orthogonality gives \(\sum_i f_i^2=N/2\) for the range used, for large L. The expected forcing of the trial is therefore \(\mathbb E[F_P(v)]\ge cL^d\), uniformly over these directions and frequencies, since \(\mathbb E S_i=s>0\) and \(|k|/L\) tends to zero uniformly. From Cauchy–Schwarz for \(a(\Psi,v)=F_P(v)\), then Jensen, we obtain
$$
\mathbb E\|\Psi\|_a^2\ \ge\ c\,L^{d+2}/|k|^2. \tag{11}
$$
The inequality remains true with zero forcing on exceptional samples; it is an expected bound, requiring no conditioning on every Fourier count simultaneously.

Combining (10)–(11), by choosing \(c_0>0\) small enough once at fixed process parameters, yields \(f_k^{\mathsf T}Df_k\ge cL^{d+2}/|k|^2\) for all eligible k. The error \(O(L^{d+1})\) is smaller throughout this range, since \(|k|^2\le c_0^2L\). Select one representative of each pair \(\{k,-k\}\). The sampled vectors \(f_{k}\) are mutually orthogonal real sine vectors for these k: distinct frequencies neither coincide nor are opposites modulo m in this range. This remains true with any fixed origin for the cubic grid. The matrices \(f_k f_k^{\mathsf T}/\|f_k\|^2\) are therefore orthonormal in the full real Frobenius space of N by N matrices, including the diagonal. Testing the zero-diagonal D against them is legitimate and requires no orthogonality on the truncated index set. Bessel now gives
$$
\|D\|_F^2\ \ge\ c L^4
     \sum_{\substack{k\ {\rm as\ above}\\1\le |k|\le c_0\sqrt L}} |k|^{-4}. \tag{12}
$$
In \(d=3\) keep any single perpendicular-cone integer direction (for instance a coordinate axis making projection magnitude \(\ge\sqrt{2/3}\)). In \(d=4\) each sufficiently large dyadic shell in this cone has at least \(cR^4\) integer points before identification of \(\pm k\). For example place a cube of side cR in the interior of the cone-and-shell for each dyadic R and count grid points; choose its antipodal representative consistently. Each such shell contributes a positive constant to the sum. There are at least \(c\log L\) shells before \(c_0\sqrt L\). Thus (5) and (12), followed by choosing the Palm mean for \(m_{0}\), give (1) for \(w_{P}\).

Finally put \(V=e\cdot V_0(u_P)\), \(W=e\cdot V_0(w_P)=(1-\lambda_P)V\) under the same Palm law. The directional Palm mean is bounded uniformly: (2) tested on \(w_{P}\) gives \(b\sum_x e\cdot V_x(w_P)=\|w_P\|_a^2\), so
$$
0\le\mathbb E^0 V
=(b\,\kappa_L L^d)^{-1}\mathbb E[(1-\lambda_P)^{-1}\|w_P\|_a^2]\le C
$$
by (3), the packing bound and \(\kappa_L\ge c\). Center W by \((\mathbb E^0V)\mathbb E^0(1-\lambda_P)\) and use \(0\le1-\lambda_P\le1\). This gives \(\operatorname{Var}^0(W)\le2\operatorname{Var}^0(V)+C\). Since the proven lower orders diverge in both dimensions, (1) follows for the actual \(u_{P}\). For the alternative convention that chooses a uniform particle after selecting a nonempty environment, the Palm sampling law is dominated by a fixed multiple of this law: their environment likelihood ratio is \(\#P\,\mathbb P(\#P>0)/\mathbb E[\#P]\le C\) by packing and the intensity lower bound. Comparing every second moment about a constant and taking the infimum transfers the variance lower bound, as stated.

### 6. Upper-order comparison and attribution

The previous upper estimate in the (Mix+) class suffices for a matching order wherever it applies. Directly from [DG2022, proof of Theorem 2(i), (4.4)–(4.5)](https://arxiv.org/html/2004.03240#S4.SS1) one has the spatially averaged second moment about the average on a unit reference ball bounded by \(CL\) (\(d=3\)) or \(C\log(2+L)\) (\(d=4\)); integrate the squared displayed local \(L^2\) norm and use periodicity. The mean-zero spatial normalization can only decrease this integrated square. Jensen on each particle and Campbell give the same for the Palm translation variance, since the intensity is bounded below. In particular Matérn-I satisfies (Mix+) directly: resampling independent raw cubes changes retained points only in a fixed enlargement of the cube, so product Efron–Stein gives a sum of fixed-radius squared oscillations; averaging a shifted torus cube partition and integrating over one fixed interval of larger radii yields (2.2) with a bounded-support weight. This justifies two-sided orders in that canonical hard-core law. For finite-time sequential input the published discussion also lists periodized hardcore Poisson processes as (Mix+) examples, via the action-radius construction of [DG2020, Ann. H. Lebesgue 3, §3.4](https://www.numdam.org/item/10.5802/ahl.47.pdf#page=26). The lower proof here does not require an extension of their uniform-parameter mixing estimates: (3) uses only the elementary finite-horizon covariance bound proved above. The periodized finite-horizon input has the usual local stabilization required in \((\mathrm H_\delta)\): couple the raw process to the Euclidean restriction on \(Q_{L}\); for any fixed compact a.s. all its backward causal chains are contained in a finite random enlargement by the same factorial bound, so for large L the acceptance decisions agree. Matérn-I has deterministic action radius for this step.

Caflisch–Luke's original calculation [Phys. Fluids **28** (1985), 759–760](https://doi.org/10.1063/1.865095), the explicit free periodic approximation in DG2022 §2.6, and their rigorous upper estimates are prior work. The companion scalar proof uses the same guarded Bernoulli representation of the actual finite-time input and first conditional projection, plus positivity of its scalar Green function; no new claim is made for that extraction alone. For the vector problem, the signed two-index effect is tested by the full auxiliary Stokes energy, its local corrections are summed in the energy norm before estimation, and orthogonal Fourier rank-one tests collect the critical logarithm. That mechanism replaces, rather than assumes, any positivity or matching Green-kernel asymptotic. The 2026 mean cluster expansion and the [Oberwolfach note](https://publications.mfo.de/bitstream/handle/mfo/3859/OWR_2021_14.pdf?isAllowed=y&sequence=4#page=47) concern earlier upper/mean analysis, not (1).
