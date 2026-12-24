# A Flat Brownian Membrane with No Strong Solution: Atar–Budhiraja Problem 1a

**Author:** Felix Dongting Fei  
**Date:** December 17, 2026  
[PDF](flat-membrane.pdf) · [LaTeX](flat-membrane.tex) · [Cite](citation.bib)

## 1. Statement

Use symmetric semimartingale local time with the Tanaka normalization
\[
 |X_t|=|X_0|+\int_0^t\operatorname{sgn}(X_s)dX_s+L_t^0(X),
 \qquad \operatorname{sgn}(0)=0.
\]
Let \(W,B\) be independent standard Brownian motions. Start both coordinates at zero and consider
\[
 X_t=W_t+\int_0^t g(Y_s)\,ds,\qquad
 Y_t=B_t+\int_0^t b(Y_s)\,dL_s^0(X).                         \tag{1}
\]
Take smooth bounded functions with bounded derivatives, \(g(y)=y,\ b(y)=1\) on \([-1,1]\). In particular one may take \(b\equiv1\) and \(g(y)=y\chi(y)\) with a smooth compactly supported cutoff equal to one near \([-1,1]\).

**Theorem.** For every such choice of \(g,b\):

1. For each finite \(k\ge2\) there exist \(k\) solutions in one filtration with the **same** \(W,B\), pairwise different on **every** interval \([0,t]\), \(t>0\), almost surely.
2. The weak law including the drivers is unique. Given both drivers, the conditional law of the solution restricted to any positive initial interval is almost surely nonatomic, even when conditioning on the entire driving paths. There is no strong solution.

This gives a negative answer to [Atar and Budhiraja, Stochastic Processes and their Applications 125 (2015), Eq. (2.2) and Problem 1a, pp. 1913–1914](https://rami.net.technion.ac.il/files/2018/06/skewbm.pdf#page=4) ([preprint](https://arxiv.org/pdf/1402.5703#page=4)). The membrane vector is \((0,b(y))\), with normal component zero and even a constant tangential component allowed. The ordinary drift \((g(y),0)\) is essential to this example. We do not disprove the authors' weak theorem, or claim nonuniqueness for their driftless Eq. (1.1). A consequence for smooth nonflat membranes with a flat patch is given in §8.

The mechanism is a feedback loop. A difference in normal positions changes the local times and hence the tangential difference. The latter feeds into the time derivative of the normal difference. We use a smooth approximation throughout the separation argument. Under a change of probability the local difference dynamics preserves area exactly. At Brownian local-time scale \(r\) the two difference scales are \(r^5,r^3\); in this scaling we identify a martingale and a stable shear. A small fractional moment is strictly increased by that shear **even when its direction points toward zero**. Area preservation rules out escape of mass into scales where the asymptotic argument would be inapplicable.

## 2. The area-preserving auxiliary dynamics

Let \(\varphi\) be a nonnegative smooth even function supported in \([-1,1]\) of integral 1. Put \(\varphi_\epsilon(u)=\epsilon^{-1}\varphi(u/\epsilon)\) and \(F_\epsilon=|\cdot|*\varphi_\epsilon\), so \(F_\epsilon''=2\varphi_\epsilon\), \(|F_\epsilon'|\le1\), and \(F_\epsilon'=\operatorname{sgn}\) off \([-\epsilon,\epsilon]\). For a continuous real path \(w\) solve the ordinary equations
\[
 D'=Z,\qquad Z'=\varphi_\epsilon(w+D)-\varphi_\epsilon(w).
                                                               \tag{2}
\]
The flow is global forwards and backwards for fixed \(\epsilon>0\), and preserves Lebesgue area in \((D,Z)\): the time-dependent vector field has zero divergence. This remains true for observation times chosen solely from \(w\). Define the radius
\[
                  R(D,Z)=\max(|D|^{1/5},|Z|^{1/3}).
\]
When \(w\) is Brownian starting at zero let \(S_\ell=\inf\{t:L_t^0(w)>\ell\}\), the right-continuous inverse local time.

We prove the following gain estimate with **bounded** payoffs. In this estimate \(a=1/10,\ p=5a=1/2\).

**Lemma 1.** There exist \(r_*,\delta_*,c_*>0\) and \(K_*>1\) such that whenever \(0<r\le r_*,\ 0<\epsilon\le\delta_* r^5,\ 1/2\le h\le1\), and \(R(D_0,Z_0)=r\), the solution of (2) with standard Brownian input starting at zero satisfies
\[
 \mathbb E\!\left[\min\{|D(S_{hr})|^a,K_*r^p\}\right]
                       \ \ge\ |D_0|^a+c_* r^p .               \tag{3}
\]

## 3. A small-scale limit and its bracket

To prove the lemma take any sequence \(r\downarrow0,\ \epsilon/r^5\to0\). In Brownian scaled time write
\[
 w_t=r^{-1}w^{\mathrm{old}}_{r^2t},\qquad
 U_t=r^{-5}D_{r^2t},\qquad V_t=r^{-3}Z_{r^2t},\qquad
 d=r^4,\quad e=\epsilon/r .
\]
In the rest of this section indices indicating the sequence are usually suppressed. The new \(w\) is standard Brownian, \(e/d\to0\), and
\[
 U_t=u+\int_0^t V_sds,\qquad
 V_t=v+r^{-2}\int_0^t[\varphi_e(w_s+dU_s)-\varphi_e(w_s)]ds      \tag{4}
\]
with \(\max(|u|,|v|)=1\). Pass to converging initial data and use \(u,v\) also for their limits. Tanaka's smooth formula gives
\[
\begin{split}
 V_t &= v+M_t+r^{-2}(G_t-G_0)
                 -r^2\int_0^t F_e'(w_s+dU_s)V_sds,\\
 G_t&=F_e(w_t+dU_t)-F_e(w_t),\qquad |G_t|\le d|U_t|,\\
 M_t&=-r^{-2}\int_0^t
              [F_e'(w_s+dU_s)-F_e'(w_s)]dw_s .
\end{split}                                                     \tag{5}
\]
The scaled endpoint in (3), divided by \(r^5\), is \(U_{S_h}\) with \(S\) now the inverse local time of the new Brownian motion.

**Limit assertion.** The processes are tight on compact time intervals, jointly with \(w\) and its jointly continuous local-time field \(L_t^x\). Every subsequential limit satisfies, in the joint filtration,
\[
 \begin{split}
 &w\text{ is standard Brownian},\quad L_t^x=L_t^x(w),\\
 &U_t=u+\int_0^t V_sds,\quad V_0=v,\quad V\text{ a continuous local martingale},\\
 &[V]_t=4\int_0^t|U_s|\,dL_s^0,\qquad [V,w]=0 .
 \end{split}                                                   \tag{6}
\]
No uniqueness or independent-noise representation of the limiting system is assumed.

Here are details. Fix \(T<\infty\) and stop at \(\tau_A=\inf\{t:\max(|U_t|,|V_t|)\ge A\}\), \(A>2\). For \(e/d\le1\),
\[
 [M]_{t\wedge\tau_A}-[M]_{s\wedge\tau_A}
 \le 4\int_{-A-1}^{A+1}(L_t^{dz}-L_s^{dz})\,dz
 \qquad(0\le s\le t\le T),                                   \tag{7}
\]
where the superscript \(dz\) on \(L\) denotes the **level \(d\cdot z\)**, not integration. Indeed the integrand of the bracket is bounded by \(4/d\) and vanishes off \(|w|\le d(A+1)\) before stopping. Its stopped expectation at \(T\) is at most \(C_T(A+1)\) by the Gaussian heat kernel bound on the mean local time. In (5) the nonmartingale remainder through the stop has supremum at most \(C_T r^2(A+1)\). Using (4) for \(U\), Doob's inequality then gives \(\limsup\mathbb P(\tau_A\le T)\le C_T/A\) for large \(A\), the limsup taken along the sequence. For each fixed \(A\), (7) gives tight quadratic variations in the uniform topology by continuity of Brownian local times on compact sets. The martingale time-change theorem gives tightness of the stopped martingales. Equations (4)–(5) and removal of the stops prove the asserted tightness, also for the brackets. The covariation with \(w\) tends to zero in probability locally uniformly by the same occupation bound with factor \(2r^2\) instead of 4.

For identification, take an almost surely locally uniform representation of a convergent subsequence, including the local-time fields in the topology of uniform convergence on compact time-level rectangles. The joint law of Brownian motion and its field is the same along the sequence, hence also in the limit. To avoid ambiguity write the level in (7) as \(d\cdot z\), and the sequence index as \(j\). The exact occupation identity gives
\[
 [M^j]_t=
 \int_{\mathbb R}\int_0^t
 \big[F_{e_j}'(d_j(z+U_s^j))-F_{e_j}'(d_j z)\big]^2
                            \,d_s L_s^{j,d_j\cdot z}\,dz.       \tag{8}
\]
The time-level occupation formula is pathwise: equality of the occupation measures follows first on time-level rectangles, then for all Borel integrands on that path. In particular it applies to the random \(U_s^j\). On each realized compact time interval we may restrict \(z\) to a bounded interval by uniform convergence of \(U^j\). There the measures \(dz\,d_s L_s^{j,d_j\cdot z}\) converge weakly to \(dz\,d_s L_s^0\) by uniform convergence of the fields. The integrands converge to the square of the corresponding sign difference uniformly away from neighborhoods of \(z=0\) and \(z=-U_s\). These closed graphs have limiting measure zero by Fubini with \(dz\); the integrands are bounded. This proves convergence of (8) to \(4\int_0^t |U_s|dL_s^0\). The limit is continuous and the convergence is uniform on compact times by monotonicity.

The martingale identities pass to the limit in the joint filtration. Explicitly, stop \(M^j,w^j\) and their square and product identities at a common first level of \(\max(|M^j|,|w^j|,[M^j])\) and at a fixed time cap. The stopped identities have bounded variables, including the cross bracket by Cauchy–Schwarz. One can choose increasing deterministic levels tending to infinity for which the corresponding stopped paths converge almost surely: for a continuous path the capped first-passage time as a function of level is monotone with at most countably many discontinuities; use Fubini and uniform convergence. Testing the identities against bounded continuous functions of the joint past and removing the stops gives the local martingale identities. The Brownian characterization and (5) now prove (6). The filtration can be completed and made right-continuous.

## 4. The inverse clock and a strictly increasing fractional moment

Consider any limit (6). Use \(S_\ell=\inf\{t:L_t^0>\ell\}\) and write
\[
                 U^\circ_\ell=U_{S_\ell},\qquad
                 V^\circ_\ell=V_{S_\ell}.
\]
In the filtration at \(S_\ell\), the inverse clock is the usual pure-jump Brownian inverse local time, having Lévy measure \(c_0 z^{-3/2}dz\) on \(z>0\). We need its compensator in **this** filtration. Indeed \(w\) is Brownian there in the following physical-time sense: it is Brownian relative to the full filtration of (6) before the time change, so its future increments at \(S_\ell\) are independent of the full stopped past. The additivity of local time at the return to zero proves the stationary independent-increment assertion for \(S\) relative to the stopped filtration. For completeness,
\[
 \mathbb E\int_0^\infty e^{-\theta S_\ell}d\ell
 =\mathbb E\int_0^\infty e^{-\theta t}dL_t^0
 =\int_0^\infty e^{-\theta t}(2\pi t)^{-1/2}dt
 =(2\theta)^{-1/2}.
\]
Thus the Laplace exponent is \(\sqrt{2\theta}\), giving no drift, \(c_0=1/\sqrt{2\pi}\), and no fixed jumps. The jump measure has compensator \(d\ell\, c_0 z^{-3/2}dz\), first for elementary predictable integrands by independent increments and then in general.

By (6), \(V\) is constant across the intervals skipped by this clock, since its bracket is constant there. Consequently \(V^\circ\) is a continuous local martingale, and
\[
 U^\circ_\ell=u+\int_{(0,\ell]} V^\circ_{s-}\,dS_s,\qquad
 [V^\circ]_\ell=4\int_0^\ell |U^\circ_s|\,ds .                  \tag{9}
\]
For the martingale assertion one may first stop \(V\) when its absolute value or bracket reaches a large bound. Apply optional sampling to the bounded stopped martingale and its bounded square identity at the finite inverse times, then localize in inverse time; constancy throughout each skipped interval makes stopping commute with this time change at those levels. The bracket identity is substitution in the Stieltjes integral against local time. For \(U^\circ\), each skipped interval of length \(\Delta S_s\) gives exactly \(V^\circ_{s-}\Delta S_s\) by the physical equation for \(U\); the lengths sum to \(S_\ell\). This uses no independence between \(S\) and \(V^\circ\).

We claim for every \(0<h\le1\)
\[
                       \mathbb E|U^\circ_h|^a>|u|^a.           \tag{10}
\]
First, \(\mathbb E\sup_{\ell\le1}|U^\circ_\ell|^a<\infty\). To see this write \(A=\sup_{\ell\le1}|U^\circ_\ell|\) and use the continuous martingale time change of \(V^\circ-v\) by its bracket, with a Brownian motion extended if necessary. There is a random \(K\ge1\) with moments of every finite order such that this Brownian path has absolute value at most \(K(1+t^{3/5})\) for all \(t\ge0\). This follows by Brownian maximum bounds on the unit interval and the dyadic intervals, summing the \(L^q\) norms of the scaled maxima for \(q\ge1\). By (9)
\[
 A\le 1+S_1(1+K(1+(4A)^{3/5}))\le C(1+S_1 K)^{5/2}
\]
with the last bound obtained by absorbing the sublinear power. The \(1/2\)-stable \(S_1\) has all positive moments below \(1/2\) (also immediate from its Laplace transform by the fractional moment integral). Since \(5a/2=1/4\), Hölder with an exponent strictly between 1 and 2 on the \(S_1\) factor proves the assertion.

For any \(x\ne0,\ y\ne0\) and \(0<a<1/2\), the absolutely convergent integral is
\[
 \int_0^\infty (|x+yz|^a-|x|^a)\frac{dz}{z^{3/2}}
 = |y|^{1/2}|x|^{a-1/2} C_{\operatorname{sgn}(xy)} .
                                                               \tag{11}
\]
Clearly \(C_+>0\). In the other direction integration by parts, splitting at 1, gives
\[
 C_-=2a\big[\mathrm B(a,1/2-a)-\mathrm B(a,1/2)\big]>0 ,
\]
where \(\mathrm B\) is the beta integral. The positive term is from \(\int_1^\infty(z-1)^{a-1}z^{-1/2}dz\); the negative term is from \((0,1)\). The strict inequality follows by monotonicity in the second beta parameter. This is where both the one-sided nature and the index of the jump process matter.

To apply (11) without a singular test, use \(f_\eta=|\cdot|^a*\varphi_\eta\). The expression
\[
 J_\eta(x,y)=\int_0^\infty [f_\eta(x+yz)-f_\eta(x)]z^{-3/2}dz
\]
is the convolution in \(x\) of (11), hence nonnegative. This interchange is valid since the integral with absolute value inside (11) has the same power form with finite constants, locally integrable in \(x\). At \(y=0\) the expression is zero. At every \(y\ne0\) the lower limit as \(\eta\downarrow0\) is strictly positive, infinite if \(x=0\).

Stop (9) on first exit from a large box in \((U^\circ,V^\circ)\), retaining the exit jump. Sum the increments of \(f_\eta(U^\circ)\) and compensate the jumps of \(S\). There is no continuous part in \(U^\circ\); with bounded pre-jump \(V^\circ\) the increments are absolutely integrable, by bounded derivative for small jumps and the \(a\)-Hölder bound for large jumps. The stopping indicator through and including the stopping time is predictable. Removing the stops by the integrable supremum above on the left and monotone convergence on the right gives
\[
 \mathbb E f_\eta(U^\circ_h)- f_\eta(u)
      = c_0 \mathbb E \int_0^h J_\eta(U^\circ_{s-},V^\circ_{s-})ds .
\]
Now use uniform convergence \(f_\eta\to|\cdot|^a\) and Fatou. The continuous \(V^\circ\) cannot be identically zero on \([0,h]\): if \(v=0\) then \(|u|=1\), and such a path would have \(U^\circ=u\) but strictly increasing bracket in (9). More formally a continuous local martingale has zero bracket on every interval of constancy almost surely, by its Brownian time-change representation. Thus \(V^\circ\ne0\) on a set of positive time measure, proving (10).

**End of proof of Lemma 1.** If the uniform assertion failed, take \(r_j\le 1/j,\ \epsilon_j/r_j^5\le1/j\), initial data on the rescaled unit boundary and \(h_j\in[1/2,1]\) violating (3) with cap \(j r_j^p\) and gain \(r_j^p/j\). Pass to a subsequence as in §3, with \(h_j\to h\) deterministic. Uniform convergence on compact times of local times at zero implies convergence of the inverse times at \(h_j\) to \(S_h\) almost surely in the representation: \(S_h\) is finite and \(S\) has no jump at deterministic \(h\). Consequently \(U^j_{S^j_{h_j}}\to U^\circ_h\). Divide by \(r_j^p\) and take the lower limit using Fatou for the nonnegative growing-cap payoffs. The result contradicts (10). \(\square\)

## 5. From a microscopic seed to a macroscopic separation

Let \(\zeta\downarrow0\) be a seed radius, and set
\[
 m=\zeta^2,\qquad \epsilon=\zeta^{11},\qquad
 C_\zeta=[-\zeta^5,\zeta^5]\times[-\zeta^3,\zeta^3].
\]
Use two independent uniform seeds \((x_i,y_i),(x_j,y_j)\) in \(C_\zeta\), independent of a standard Brownian motion \(W^0\). In (2) use input \(w=x_i+W^0\) and initial point
\[
             (D_0,Z_0)=(x_j-x_i,y_j-y_i).
\]
For each fixed \(t>0\),
\[
 \lim_{\rho\downarrow0}\limsup_{\zeta\downarrow0}
       \mathbb P\!\left(\sup_{0\le v\le t}R(D_v,Z_v)<\rho\right)=0 .
                                                               \tag{12}
\]

To prove this, let \(\tau\) be the first zero of \(w\), and consider the clock \(T_\ell=\tau+S_\ell\) of the Brownian motion restarted at that zero. Brownian scaling or the reflection principle gives \(\mathbb P(\tau>t/2)\to0\). At **each fixed** \(\ell\), conditional on \(W^0\) and the entire first seed, the second seed is uniform in \(C_\zeta\), and the map of the initial difference to the difference at \(T_\ell\) preserves area. Thus
\[
 \mathbb P\{R(D_{T_\ell},Z_{T_\ell})<m\}
                 \le (m/\zeta)^8 .                             \tag{13}
\]
The bound would not follow in this way at a general time selected by both differences.

Fix a local-time horizon \(H>0\) and \(\rho<r_*\). Observe the trace starting at \(\ell_0=0\). At a current \(\ell_j\) stop if \(\ell_j\ge H\), if the current trace radius \(r\) is below \(m\), or if it is at least \(\rho\). Otherwise increase the clock by the largest \(2^q m\le r\) with integer \(q\ge0\). This increment lies in \([r/2,r]\). The observation times all lie on the deterministic grid of multiples of \(m\), and the number of steps to stopping is at most \(1+\lceil H/m\rceil\). They are stopping times in the trace filtration; for example the next step, including its duration, is chosen from the current data and takes grid values. At these observed zeros Brownian increments in physical time are fresh, by the strong Markov property (or by decomposing over the grid). Also \(\epsilon/r^5\le\zeta\) whenever \(r\ge m\).

Use the common payoff
\[
                  F(D)=\min(|D|^a,K_*\rho^p).
\]
It equals \(|D|^a\) at an active step's start, and its cap at the end is at least that in Lemma 1. Conditional on the observed history each active step has expected gain at least \(c_* r^p\) for sufficiently small \(\zeta\). This applies also to random \(r\) and step length chosen from the current data since (3) is a pointwise bound for the Brownian transition from every such state. Telescoping to the stop, whose index is denoted by \(J\), gives
\[
 c_*\mathbb E\sum_{j<J}r_j^p\le K_*\rho^p,\qquad
 \mathbb E\,\ell_J\le \rho^{1-p}\mathbb E\sum_{j<J}r_j^p\le C\rho ,
                                                               \tag{14}
\]
where \(r_j\) denotes the observed radius. Here \(p<1\) is important. The probability of stopping below \(m\) before \(H\) is at most \((1+\lceil H/m\rceil)(m/\zeta)^8=o(1)\) by the grid union bound from (13). Stopping at or beyond \(H\) has probability at most \(C\rho/H\) by (14). If neither occurs, radius at least \(\rho\) was attained by \(T_H\). Consequently the inner limsup in (12) is bounded by
\[
                     C\rho/H+\mathbb P(S_H>t/2).
\]
Let \(\rho\downarrow0\), then \(H\downarrow0\). The inverse clock tends to zero in probability, proving (12). In particular this conclusion uses no assumed behavior of an unregularized difference process at its diagonal.

## 6. Constructing many solutions in the same filtration

For fixed \(k\ge2\), take independent uniform seeds in \(C_\zeta\), independent of common standard Brownian motions \(W,B\). In this section superscripts \(i\) distinguish the \(k\) copies. Solve
\[
 \begin{split}
 X_t^i&=x_i+W_t+\int_0^t g(Y_s^i)ds,\\
 L_t^i&=\int_0^t\varphi_\epsilon(X_s^i)ds,\qquad
 Y_t^i=y_i+B_t+\int_0^t b(Y_s^i)dL_s^i.
 \end{split}                                                   \tag{15}
\]
These are globally Lipschitz equations for each fixed \(\epsilon\). All are adapted to the common driving filtration enlarged at time zero by the seeds. The notation \(L^i\) in (15) denotes an approximation, not yet a local time.

There are joint subsequential limits on continuous path space over \([0,\infty)\), and all are systems of weak solutions of (1) in their common filtration. We justify this before proving separation. The \(X^i\) have tight moduli by boundedness of \(g\). Itô's formula gives
\[
 L_t^i=F_\epsilon(X_t^i)-F_\epsilon(x_i)
       -\int_0^t F_\epsilon'(X_s^i)g(Y_s^i)ds
       -\int_0^t F_\epsilon'(X_s^i)dW_s.                       \tag{16}
\]
The last terms are martingales with bracket increments at most the elapsed time, hence tight on compact intervals, with uniform fixed-time moments of every finite order there. The other terms are tight by the uniform Lipschitz bound on \(F_\epsilon\) and boundedness of the integrand. Thus the \(L^i\) are tight and so are the \(Y^i\), using monotonicity of \(L^i\) and boundedness of \(b\). In particular for \(0<t\le1\),
\[
 \mathbb E\sup_{v\le t}|Y_v^i|\le \zeta^3+C(\sqrt t+t).          \tag{17}
\]
Indeed the expected value of \(L_t^i\) satisfies this latter order bound without the seed term by (16) and the first equation of (15).

In a locally uniform representation of any convergent subsequence include the martingales in (16). The drivers remain a Brownian pair in the joint filtration by passage of the martingale and covariance identities against the joint past. The first equations of (15) pass to the limit, as do the Stieltjes integrals for \(Y^i\), since the increasing integrators converge uniformly on compact intervals and the limiting integrands are continuous. Each limiting \(X^i\) has bracket \(t\), so it spends zero Lebesgue time at zero by occupation. Thus along the representation \(F_\epsilon'(X^i)\) converges for almost every time to the sign of the limiting \(X^i\). Dominated convergence handles the time integrals and the brackets and covariations with \(W\) of the martingales in (16). Their moment bounds allow passage of their martingale, square and product identities. It follows that each limiting martingale is \(\int\operatorname{sgn}(X^i)dW\), since subtracting that stochastic integral leaves bracket zero. Equation (16) and Tanaka now identify the limiting \(L^i=L^0(X^i)\). These arguments use the same limiting filtration containing all copies; the initial seeds tend to zero.

To prove separation for any pair \(i\ne j\), work first in (15). Change measure up to time 1 by
\[
 \frac{d\mathbb Q_i}{d\mathbb P}
 =\exp\left[-\int_0^1 g(Y_s^i)dW_s-\tfrac12\int_0^1 g(Y_s^i)^2 ds\right].
\]
Under \(\mathbb Q_i\), \(W^0=W+\int_0^{\,\cdot\wedge 1}g(Y_s^i)ds\) and \(B\) are standard independent Brownian motions. They are independent of the initial seeds, which retain their joint law: the exponential is a true martingale even with the seeds in the initial sigma field, and the new drivers are Brownian in that enlarged filtration. This statement on infinite paths uses zero drift change after time 1. Also
\[
                     \mathbb P(A)\le C\,\mathbb Q_i(A)^{1/2}   \tag{18}
\]
uniformly, by the second moment of the inverse density for bounded \(g\).

Until time 1 or until \(|Y^i|\) or \(|Y^j|\) reaches 1, the actual differences \(D=X^j-X^i,\ Z=Y^j-Y^i\) in (15) solve (2) with \(w=x_i+W^0\) and the seeds of §5. This uses the ordinary drift \(g(y)=y\) there. Continue the auxiliary equation (2) for all time, calling this auxiliary pair \((\widetilde D,\widetilde Z)\). By (17), (18), for \(0<t\le1\)
\[
\begin{split}
 \mathbb P\left(\sup_{v\le t}R(D_v,Z_v)<\rho\right)
 &\le 2\zeta^3+C(\sqrt t+t)\\
 &\quad +C\mathbb Q_i\left(\sup_{v\le t}R(\widetilde D_v,\widetilde Z_v)
                               <\rho\right)^{1/2}.
\end{split}                                                     \tag{19}
\]
The last term vanishes in the successive limsup as \(\zeta\downarrow0\) and limit as \(\rho\downarrow0\), by (12). No area property has been used after the nonlinear coefficients in (15) become active.

For the limiting pair the event on the left with strict inequality is open in the compact-time uniform topology. Its probability is bounded above by the liminf of the approximating probabilities. Passing in (19) then sending \(\rho\downarrow0\) gives probability at most \(C(\sqrt t+t)\) of equality on \([0,t]\). Equality on any fixed positive initial interval implies equality on all shorter ones; letting \(t\downarrow0\) proves that it has probability zero. Intersect over rational endpoints and all pairs to obtain the first assertion of the theorem.

## 7. Conditional laws have no atoms

Theorem 2.1 of Atar–Budhiraja supplies joint weak uniqueness. Here it also follows directly. On any fixed horizon change probability as in §6 to remove the normal drift of a single solution. Under the changed probability \(X,B\) are independent Brownian motions and \(L^0(X)\) is determined by \(X\). The equation \(Y=B+\int b(Y)dL^0(X)\) has a unique measurable solution by iteration with the continuous increasing integrator and Lipschitz \(b\). The old driver \(W\) is recovered from the first equation of (1); changing back uses the exponential with integrand \(g(Y)\) against \(X\), whose joint law is determined, for instance by deterministic left-endpoint sums. Thus the law of the solution and drivers on every finite horizon and hence on infinite paths is unique.

For each \(t>0\) let \(\kappa_t(W,B)\) be the conditional law of the solution segment \((X,Y)|_{[0,t]}\) given the full pair of Brownian paths. In the \(k\)-fold coupling all conditional marginals equal this kernel by joint uniqueness. Almost surely the conditional coupling gives probability 1 to the Borel set of pairwise distinct segments. Fix a driver path having both of these properties. For **each** possible segment \(z\) at most one of the \(k\) samples can equal \(z\) on that set, so \(k\kappa_t(W,B)(\{z\})\le1\). There is no exceptional set to union over \(z\), since the conditional marginals agree as measures on a Polish space. Intersect the full-measure driver sets over integers \(k\) and rational positive times. It follows that all these kernels have no atoms, also for any longer interval by projection to a shorter rational one (equivalently use one conditional kernel on infinite paths and its restrictions). In particular a strong solution, which would give a point mass conditionally on the drivers, does not exist. This completes the proof.

## 8. The surface question with a flat patch

The universal formulation with a smooth interface in [Atar–Budhiraja, Problem 1b, p. 1914](https://rami.net.technion.ac.il/files/2018/06/skewbm.pdf#page=4) also fails even if the surface must be nonflat somewhere. To be precise, take \(b\) as above supported in \([-2,2]\). Replace the interface by the graph \(x=f(y)\) for a smooth, nonzero \(f\) supported in \((4,5)\). On this graph prescribe the vector \((0,b(y))\), tangent to the interface everywhere. Use the same ordinary drift as in (1). Wherever the interface vector may be nonzero, the signed normal distance in a neighborhood of the graph is exactly \(x\). Thus its local-time integral is identical to that in (1). For example one can first use the global defining function \(x-f(y)\): locality of semimartingale local time on the open time set \(\{|Y|<3\}\) gives equality there to \(dL^0(X)\), while outside this set the vector vanishes. The same conclusion holds with the signed-distance convention by restricting to a smaller tube over the support, since only zero-level times contribute. Conversely the surface equation reduces there to (1). The smooth flattening \((x,y)\mapsto (x-f(y),y)\) is globally invertible and Itô's formula gives the corresponding equation of the form (2.4) in that paper. Invertibility preserves the common-driver failure of uniqueness. This consequence uses a genuinely nonflat graph but only a flat active patch; it says nothing about requiring nonzero curvature throughout that patch or requiring a nonzero normal push.

## 9. Scope and prior work

* R. Atar and A. Budhiraja, [On the multi-dimensional skew Brownian motion](https://doi.org/10.1016/j.spa.2014.12.001), 2015. The published [author-hosted text](https://rami.net.technion.ac.il/files/2018/06/skewbm.pdf) distinguishes the driftless (1.1) from (2.2) with ordinary drift. Their discussion of Zaitseva on p. 1912 concerns constant normal skew for the former. In our case removal of the ordinary drift by Girsanov works perfectly for **one** solution. It does not preserve a driftless equation simultaneously for **both** solutions with their same noise; their drift difference is exactly the feedback in (2).
* S. Takanobu, [On the uniqueness of solutions of stochastic differential equations with singular drifts](https://content.ems.press/assets/public/full-texts/serials/prims/22/5/3311/online/10.2977-prims-1195177258.pdf#page=3), 1986, p. 815, defines the uniqueness in Theorem B by laws. The present result concerns pathwise uniqueness and strong existence, not a contradiction of weak uniqueness.
* [R. F. Bass and K. Burdzy, Pathwise non-uniqueness for Brownian motion in a quadrant with oblique reflection, Theorem 2.3](https://arxiv.org/pdf/2405.06144#page=5) already give same-noise nonuniqueness and absence of a strong solution for an additive Brownian Skorokhod equation in a quadrant in a specified range of oblique reflection directions. Here the singular push is purely tangential on a flat, two-sided permeable membrane with no corner; the one-sided stable shear comes from feedback through a smooth ordinary drift. No general priority for such failures with additive Brownian noise is claimed.
* The Brownian inverse local time, occupation identity, continuous-martingale time change and equivalent probability changes are standard. The proof combines the limiting difference equation with its one-sided stable shear, the strict fractional gain, and its use with a deterministic grid and area preservation before passing to the common-noise limit.

* [Hess-Childs–Rowan, Theorem 1.3 and Sections 4–6 (2026)](https://arxiv.org/html/2604.23883v1) established instantaneous same-driver nonuniqueness with weak uniqueness for an additive time-dependent drift. This earlier general phenomenon does not resolve the autonomous two-sided local-time membrane. The result here distinguishes paths on initial intervals, not necessarily their values at every fixed time.
