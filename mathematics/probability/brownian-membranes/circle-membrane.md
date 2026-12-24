# A Circular Brownian Membrane with No Strong Solution: Atar–Budhiraja Problem 1b

**Author:** Felix Dongting Fei  
**Date:** December 17, 2026  
[PDF](circle-membrane.pdf) · [LaTeX](circle-membrane.tex) · [Cite](citation.bib)

## 1. Statement

Let \(J(x_1,x_2)=(-x_2,x_1)\), let \(W\) be standard planar Brownian motion, and let \(\lambda\) be **any fixed real number other than zero**. Consider
\[
 X_t=x_*+W_t+\lambda\int_0^t JX_s\,dL_s,\qquad
           |x_*|=1,\qquad L=L^1(|X|).                           \tag{1}
\]
Here \(L^1\) denotes symmetric local time at level 1 in the Tanaka normalization. This is the surface local time: the signed distance is \(|X|-1\) and the radial bracket is \(dt\) in a neighborhood of the circle. The coefficient on the circle is smooth, purely tangential and nowhere zero. There is no ordinary drift. This is a two-sided membrane, not a reflecting domain.

**Theorem.** The law including the driving path is unique. Nevertheless, for every finite \(k\ge2\) one can realize \(k\) solutions adapted to a common filtration with the **same planar Brownian motion** and the **same starting point**, almost surely pairwise different on every positive initial interval. The conditional law of any such solution segment given the entire driving path has no atoms. In particular there is no strong solution.

This answers the smooth-interface pathwise question in [Atar–Budhiraja (2015), Problem 1b, p. 1914](https://rami.net.technion.ac.il/files/2018/06/skewbm.pdf#page=4) negatively for a genuinely curved example, without the flat patch or the ordinary drift of [the flat-membrane companion](flat-membrane.md). A local smooth flattening gives their Eq. (2.4) up to chart exit. The separation occurs already before any such exit. The theorem is for the original common **Cartesian** driver. Changing to a state-dependent rotated noise separately for each solution would change the pathwise question.

The argument is self-contained relative to the companion. In the flat-membrane companion the limit on the local-time clock has a one-sided stable shear, produced by an ordinary drift difference. Here curvature produces a *stochastic* shear, a symmetric Cauchy process on that clock, with different scaling. We prove a strict fractional moment gain for it and transfer the gain to regularized dynamics preserving planar area. These two facts, not a uniqueness assertion for the singular limiting pair, are used to construct the coupling.

## 2. Log-polar coordinates and smooth approximation

Identify the plane with \(\mathbb C\) for writing angles. Take a smooth nonnegative even mollifier \(\varphi\) of integral one supported in \([-1,1]\) and put \(\varphi_\epsilon(x)=\epsilon^{-1}\varphi(x/\epsilon)\). Use
\[
 dX=dW+\lambda |X|^{-2}JX\,\varphi_\epsilon(\log |X|)\,dt .
                                                               \tag{2}
\]
The field, extended by zero at the origin, is smooth and compactly supported, and has zero divergence since the scalar factor is radial. For each fixed continuous driving path the map from the starting point to \(X_t\) preserves planar area, by subtracting the additive path and applying the ordinary Jacobian formula. The flow is global and invertible for each fixed \(\epsilon>0\).

For either (1) or (2), started away from zero, the radius has the two-dimensional Bessel equation by Itô's formula: the tangential term has no radial part. It never hits zero. This reasoning can first be stopped on annuli, then the standard nonhitting and nonexplosion properties of planar Brownian radius remove the stopping. In the increasing clock
\[
 u(t)=\int_0^t |X_v|^{-2}dv,\qquad
 t(u)=\int_0^u e^{2w_s}ds,\qquad
 w_u=\log |X_{t(u)}|,
\]
the log radius and the continuous angular lift satisfy
\[
 w_u=w_0+A_u,\qquad
 \theta_u=\theta_0+B_u+\lambda
 \begin{cases}
 L_u^0(w), &\text{in (1)},\\
 \int_0^u\varphi_\epsilon(w_s)ds, &\text{in (2)} .
 \end{cases}                                                   \tag{3}
\]
Here \(A,B\) are independent standard Brownian motions in the changed filtration. In fact the log-radius and angle gradients are the radial and tangential unit vectors divided by the radius; both functions are locally harmonic. This gives the martingale brackets, and the angle gradient pairs with \(JX\) to give 1. The radial local time transforms with derivative 1 at radius 1 and then by the time change. The clock is unbounded: a finite limiting bracket would make the log radius converge to a finite value, contradicting finiteness of the clock. Conversely the integral defining \(t(u)\) diverges as \(u\to\infty\) by Brownian recurrence and infinite occupation of a fixed interval.

Equation (3) determines the joint law in (1), since \(X_{t(u)}=\exp(w_u+i\theta_u)\) and \(W\) is recovered from (1). It also constructs a weak solution by starting with \(A,B\): the exponential map gives, in physical time, a continuous martingale part with identity bracket density and the stated angular push. In (2), as \(\epsilon\downarrow0\) and the initial point tends to \(x_*\), (3) yields convergence in law locally uniformly, including the drivers and the increasing clocks of the angular pushes before multiplication by \(\lambda\). Indeed couple with fixed \(A,B\); the smoothed local times converge on compact intrinsic intervals by joint continuity of Brownian local times, the increasing physical clocks and their inverses converge locally uniformly, and the drivers follow by subtracting the pushes. More explicitly the latter are Stieltjes integrals of \(\lambda JX\) against the increasing functions \(\int_0^{u(t)}\varphi_\epsilon(w_s)ds\); uniform convergence of integrands and increasing integrators to continuous limits on compacts suffices. This argument applies to independent random initial points tending to \(x_*\) as well.

## 3. Difference equations in the first particle's clock

Consider two solutions of (2) with a common Cartesian driver. In the first particle's clock write \(w,\theta\) for its log radius and lifted angle, \(w+D,\theta+Z\) for those of the second. Set
\[
 P=e^{-D}\cos Z-1,\qquad Q=e^{-D}\sin Z .
\]
Rotating the two orthonormal frames relative to each other in (3) gives the following exact equations, with \(A,B\) the first particle's intrinsic Brownian pair:
\[
 \begin{split}
 dw&=dA,\qquad dD=P\,dA+Q\,dB,\\
 dZ&=-Q\,dA+P\,dB+
      \lambda[e^{-2D}\varphi_\epsilon(w+D)-\varphi_\epsilon(w)]du .
 \end{split}                                                    \tag{4}
\]
In particular the factor multiplying the first mollifier is exactly the bracket density of \(w+D\) in this clock. The Brownian characterization is valid in the joint time-changed filtration, including initial seeds, as the original Cartesian driver is Brownian there before time change. The smooth equations restart at any observed return of the first log radius to zero, with fresh \(A,B\) increments; the absolute angle is absent. Lifts may be reset at such times by adding a multiple of \(2\pi\) to \(Z\). Local Lipschitz uniqueness of (4) and the two-particle realization ensure that the law from each starting pair is well defined for all finite intrinsic times.

Write
\[
 R(D,Z)=\max(|D|^{1/3},\operatorname{dist}(Z,2\pi\mathbb Z)^{1/2}).
\]
From a return with \(w_0=0\), let \(S_\ell=\inf\{u:L_u^0(w)>\ell\}\). Put \(a=1/10,\ p=3a\).

**Lemma 1.** There are positive constants \(r_*,\delta_*,c\) and \(K>1\) such that for \(0<r\le r_*,\ 0<\epsilon\le\delta_* r^3,\ 1/2\le h\le1\), and every starting pair with \(w_0=0,\ R(D_0,Z_0)=r\), one has
\[
       \mathbb E\min(|D(S_{hr})|^a,K r^p)\ge |D_0|^a+c r^p .    \tag{5}
\]

## 4. Identification at scales \(r^3,r^2\)

Take \(r\downarrow0,\ \epsilon/r^3\to0\) along any sequence. Choose the short representative of \(Z_0\) and then a continuous lift. Use the scaled variables
\[
 U_t=r^{-3}D_{r^2t},\qquad V_t=r^{-2}Z_{r^2t},\qquad
 d=r^2,\qquad e=\epsilon/r .
\]
In this section \(t\) is scaled intrinsic time; write \(w,B\) anew for the two scaled standard Brownian motions \(A_{r^2t}/r,B_{r^2t}/r\). With scaled initial values \(u,v\), \(\max(|u|,|v|)=1\), put
\[
 P_r=\frac{e^{-r^3U}\cos(r^2V)-1}{r^2},
 \qquad Q_r=\frac{e^{-r^3U}\sin(r^2V)}{r^2}.
\]
The exact equations are
\[
 \begin{split}
 dU&=P_r\,dw+Q_r\,dB,\\
 dV&=r(-Q_r\,dw+P_r\,dB)+
       \lambda r^{-1}[e^{-2r^3U}\varphi_e(w+dU)-\varphi_e(w)]\,dt .
 \end{split}                                                    \tag{6}
\]
In arguments of functions \(dU\) means the product \(d\cdot U\), whereas preceding an equality or inside a stochastic integral it denotes a differential. We have \(P_r\to0,\ Q_r\to V\) uniformly on bounded state sets. Write \(F_e=|\cdot|*\varphi_e\). In view of the exact bracket
\[
                   \frac{d[w+d\cdot U]_t}{dt}=e^{-2r^3U_t},
\]
Itô's formula with \(G_t=F_e(w_t+d\cdot U_t)-F_e(w_t)\) gives
\[
 \begin{split}
 V_t&=v+M_t+\lambda r^{-1}(G_t-G_0)
       +r\int_0^t(-Q_r\,dw+P_r\,dB)
       -\lambda r\int_0^t F_e'(w+d\cdot U)dU,\\
 M_t&=-\lambda r^{-1}\int_0^t
                  [F_e'(w+d\cdot U)-F_e'(w)]dw,\qquad
 |G_t|\le d |U_t|.
 \end{split}                                                    \tag{7}
\]
The \(U\)-integral in (7) is Itô. This identity avoids approximating the mollified force by a derivative at the microscopic scale.

**Limit assertion.** The processes are tight on compact time intervals jointly with \(w,B\) and the continuous local-time field of \(w\). Along any subsequential limit (also writing \(u,v\) for limiting starts) the pair \(w,B\) is standard Brownian relative to the joint filtration and
\[
 U_t=u+\int_0^t V_s\,dB_s,\qquad V_0=v,\qquad
 V\text{ a continuous local martingale},\quad
 [V]_t=4\lambda^2\int_0^t |U_s|\,dL_s^0(w),\quad
 [V,w]=[V,B]=0 .                                                \tag{8}
\]

To prove this, stop on reaching \(\max(|U|,|V|)=A_0>2\), using \(\sigma\) for that time. For all large indices \(e/d\le1\). With \(L_t^z=L_t^z(w)\), the occupation formula gives
\[
 [M]_{t\wedge\sigma}-[M]_{s\wedge\sigma}
   \le4\lambda^2\int_{-A_0-1}^{A_0+1}(L_t^{d\cdot z}-L_s^{d\cdot z})\,dz .
                                                               \tag{9}
\]
Indeed the integrand in the bracket before stopping is bounded by \(4\lambda^2/d\) and supported on \(|w|\le d(A_0+1)\). Thus \(\mathbb E[M]_{T\wedge\sigma}\le C_T(A_0+1)\), where this expectation is of the quadratic variation, by the Brownian heat kernel. The stopped brackets have tight moduli by joint continuity of the local times and the martingales are tight by the continuous martingale time change. Up to the stop and fixed \(T\) the last three terms of (7) after \(v+M_t\) vanish uniformly in probability and in mean square of the supremum, by the bound on \(G\), \(|F_e'|\le1\), bounded coefficients of the stopped \(U\), and Doob's inequality. Thus
\[
 \limsup \mathbb E\sup_{t\le T}|V_{t\wedge\sigma}|^2\le C_T(A_0+1).
\]
Since \(P_r,Q_r\) converge uniformly to \(0,V\) on the stopped box, Doob's inequality applied to (6) gives the same limsup bound for the stopped \(U\). In particular \(\limsup\mathbb P(\sigma\le T)\le C_T/A_0\). Tightness of stopped \(U\) follows also from bounded bracket density on this box. This proves the required tightness after removal of stops, including that of the joint brackets of \(U,M,w,B\).

For identification, take a locally uniform almost sure representation along a convergent subsequence, including the local-time fields in the compact time-level topology. The law of \(w,B\) and the field is fixed along the sequence, hence also in the limit. Writing \(j\) for the sequence index, the exact bracket is
\[
 [M^j]_t=\lambda^2\int_{\mathbb R}\int_0^t
  [F_{e_j}'(d_j(z+U_s^j))-F_{e_j}'(d_j z)]^2
                           \,d_s L_s^{j,d_j\cdot z}\,dz .       \tag{10}
\]
The time-level occupation identity holds pathwise as an equality of measures, by first taking rectangles, so allows the random path integrand. On realized compact times \(z\) can be restricted to a bounded interval since the \(U^j\) converge uniformly there. The measures \(dz\,d_s L_s^{j,d_j\cdot z}\) converge weakly to \(dz\,d_s L_s^0\) on these rectangles by uniform convergence of the fields. The integrands converge to the squared sign difference uniformly off neighborhoods of \(z=0\) and \(z=-U_s\). These graphs have zero limiting measure by integration in \(z\) first. Boundedness then gives the bracket in (8), uniformly on compacts by monotonicity and continuity. The cross bracket with \(w\) vanishes in the limit by the same bound as (9) with prefactor \(2|\lambda|r\), and that with \(B\) is zero already. The cross bracket with \(U\) vanishes by the bounded stopped coefficients and the corresponding total variation bound for \([M,w]\). The limiting brackets of \(U\) with itself, \(B\) and \(w\) are respectively \(\int V^2dt,\int Vdt,0\) by (6).

For clarity, the martingale, square and product identities of \(U,M,w,B\) pass to the limit by stopping at common bounds on their absolute values and diagonal brackets, with a deterministic time cap. Cross brackets of the stopped martingales are then bounded by Cauchy–Schwarz. One can choose increasing deterministic levels for which stopped paths converge almost surely, since the capped first-passage time of the maximum of these continuous coordinates as a function of level has only countably many discontinuities, and one may apply Fubini. Test against bounded continuous functions of the joint past, then remove the stops. The Brownian characterization and (7) give the asserted martingales. Subtracting the indicated stochastic integral from \(U-u\) gives a continuous local martingale of zero bracket. This establishes (8), with the usual augmentation of the filtration.

## 5. A Cauchy shear at inverse local time

Take any limit (8), with \(S_\ell=\inf\{t:L_t^0(w)>\ell\}\) and \(C_\ell=B_{S_\ell}\). In the filtration at \(S_\ell\), the pair of inverse clock and sampled tangent Brownian motion has stationary independent increments. Indeed \((w,B)\) is a Brownian pair relative to the full filtration of (8), so strong Markov at the inverse times gives fresh increments independent of the stopped past, and local time restarts at zero. The Laplace exponent of \(S\) is \(\sqrt{2\theta}\), since
\[
 \mathbb E\int_0^\infty e^{-\theta S_\ell}d\ell
 =\mathbb E\int_0^\infty e^{-\theta t}dL_t^0(w)
 =\int_0^\infty e^{-\theta t}(2\pi t)^{-1/2}dt .
\]
Thus \(S\) has no drift or fixed jumps, and \(S_1\) has all positive moments below \(1/2\). Conditional on the clock alone, \(B\) is standard Brownian by independence from \(w\), so \(C\) is the symmetric Cauchy process with characteristic exponent \(|\xi|\), Lévy measure \(dz/(\pi z^2)\) and no Gaussian part. In particular the Lévy compensator is valid in the stopped filtration. This does **not** posit independence from the limiting difference processes.

Put \(U^\circ_\ell=U_{S_\ell},\ V^\circ_\ell=V_{S_\ell}\). By (8), \(V\) is constant on every interval where \(L^0(w)\) is constant, by the continuous-martingale time change. Consequently \(V^\circ\) is a continuous local martingale with
\[
 [V^\circ]_\ell=4\lambda^2\int_0^\ell |U^\circ_s|ds,\qquad
 U^\circ_\ell=u+\int_0^\ell V^\circ_{s-}dC_s .                  \tag{11}
\]
For the first statement stop \(V\) at bounds on its absolute value and bracket, apply optional sampling of the bounded stopped martingale and square identity, and remove the bounds in inverse time. Constancy of the process and bracket on all skipped intervals makes this stopping commute with the clock. The bracket uses substitution against the local-time measure. To check the second assertion, approximate \(V^\circ\) by its left step values along a uniform partition of \([0,\ell]\). The sums against \(C\) converge in probability to the indicated semimartingale integral. The same sums are Itô integrals of step processes against \(B\) over the corresponding stopping intervals \((S_{s_i},S_{s_{i+1}}]\). The physical integrand \(V_t=V^\circ_{L_t^0}\) throughout, so the step errors are bounded by the uniform modulus of the continuous \(V^\circ\) on \([0,\ell]\), including the skipped intervals. The squared errors integrated up to \(S_\ell<\infty\) tend almost surely to zero, giving convergence in probability of the stochastic integrals by localization. This proves (11) first at deterministic \(\ell\), then as processes by right continuity. Simply replacing a time-changed Itô integral by a jump integral without this constancy check would not suffice.

We need a moment bound for the potentially large jumps. Let
\[
 A_*=\sup_{0\le t\le S_1}|U_t|,\qquad D_*=\sup_{0\le t\le S_1}|V_t|.
\]
The continuous martingale time changes in (8) give, with a common random \(K_0\ge1\) having moments of every finite order,
\[
 D_*\le C K_0(1+A_*^{3/5}),\qquad
 A_*\le C K_0(1+(S_1 D_*^2)^{3/5}).
\]
Indeed the brackets through \(S_1\) are bounded respectively by \(4\lambda^2 A_*\) and \(S_1 D_*^2\). For each time-change Brownian motion, extended if necessary, the supremum of its absolute value divided by \(1+t^{3/5}\) has all finite moments by summing the scaled maximum bounds on dyadic intervals. Substitution and absorption of a power \(18/25<1\) yield
\[
                  A_*\le C(1+K_0)^C(1+S_1^{15/7}).
\]
No independence is needed. By Cauchy–Schwarz and \(2a\cdot15/7<1/2\) this proves \(\mathbb E A_*^a<\infty\).

We claim that for every \(0<h\le1\),
\[
                     \mathbb E|U^\circ_h|^a>|u|^a .            \tag{12}
\]
For \(0<a<1\), the symmetric jump integral for \(f(x)=|x|^a\) is, for \(x\ne0\),
\[
 \int_0^\infty [f(x+z)+f(x-z)-2f(x)]\frac{dz}{z^2}
                  = c_a |x|^{a-1},\qquad
 c_a=2a\int_0^1\frac{s^{-a}-s^a}{1-s^2}ds>0 .                 \tag{13}
\]
To check this scale to \(x=1\), integrate by parts, and combine the derivative integrals as \(a\,\mathrm{pv}\int_{\mathbb R}\operatorname{sgn}(s)|s|^{a-1}/(s-1)\,ds\). The integral reduces to \(2a\,\mathrm{pv}\int_0^\infty s^a/(s^2-1)ds\); substitute \(s\mapsto1/s\) on the part above 1. The boundary terms vanish by the second difference at zero and sublinear growth at infinity. The integral of the absolute second difference in (13) is finite with the same power bound, locally integrable in \(x\).

For the smooth test \(f_\eta=f*\varphi_\eta\), the integral on the left of (13) is therefore \(c_a(|\cdot|^{a-1}*\varphi_\eta)(x)\) by Fubini. For the shear in (11) the compensated drift of \(f_\eta(U^\circ)\) is this expression times \(|V^\circ|/\pi\) at the pre-jump state. Indeed pair the positive and negative jumps of the Cauchy compensator integrals, canceling the odd truncation term; scaling contributes the factor \(|V^\circ|\). More explicitly the Itô formula first stopped on leaving a bounded box has integrable large jumps by \(a<1\), and square-integrable compensated small jumps by bounded derivative and bounded pre-jump \(V^\circ\). Taking expectations, including the exit jump, then removing the stops gives
\[
 \mathbb E f_\eta(U^\circ_h)-f_\eta(u)
  =\frac{c_a}{\pi}\mathbb E\int_0^h
       |V^\circ_s| (|\cdot|^{a-1}*\varphi_\eta)(U^\circ_{s-})ds .
\]
Use the integrable supremum above on the left and monotone convergence for the nonnegative stopped drift. Letting \(\eta\downarrow0\), uniform approximation on the left and Fatou on the right give strict positivity: the limiting integrand is positive whenever \(V^\circ_s\ne0\), with infinite limit there if \(U^\circ_{s-}=0\). The continuous \(V^\circ\) cannot vanish identically on \([0,h]\) almost surely. If \(v=0\) then \(|u|=1\), and on such an interval (11) would keep \(U^\circ=u\) but give \(V^\circ\) positive bracket growth, impossible by continuous martingale time change. This proves (12).

To finish Lemma 1 suppose there were violations for \(r_j\le1/j,\ \epsilon_j/r_j^3\le1/j,\ K=j,\ c=1/j\). Pass to a limit as in §4, with convergent normalized starts and \(h_j\to h\in[1/2,1]\). In the locally uniform representation the inverse times at \(h_j\) converge almost surely to \(S_h\) by convergence of the local times at zero and absence of a jump of \(S\) at the fixed \(h\). Brownian scaling identifies \(D(S_{h_jr_j})/r_j^3\) in the unscaled notation with \(U^j_{S^j_{h_j}}\) in the scaled notation. Divide the violated inequality by \(r_j^p\); Fatou applied to the nonnegative growing-cap payoffs contradicts (12). This proves the lemma.

## 6. Planar area and the adaptive clock

By rotation take \(x_*=(1,0)\). Fix any finite number \(k\ge2\) of solutions of (2), all driven by the same Cartesian Brownian motion. Use independent initial seeds (also independent of that motion), uniform in planar area on
\[
 \big\{\exp(w+i\theta): |w|\le\zeta^3,\ |\theta|\le\zeta^2\big\},
 \qquad m=\zeta^2,\qquad \epsilon=\zeta^7,\qquad \zeta\downarrow0 .
\]
The seed area is comparable to \(\zeta^5\). Fix a pair and work with (4). Let \(\tau\) denote the first time in the first particle's intrinsic clock when its log radius reaches 0. After that time use the inverse Brownian local-time clock \(S_\ell\) of the restarted log radius. The observation at local-time level \(\ell\) is at **physical** time
\[
                T_\ell=\int_0^{\tau+S_\ell}e^{2w_s}ds .
\]
At each deterministic \(\ell\) this time depends only on the first seed and the Cartesian driving path. Conditional on them, the second seed evolves by a map preserving planar area at \(T_\ell\). At this time the first point has modulus 1, so the set of second points with \(R(D,Z)<m\) has area at most \(C m^5\), by the log-polar Jacobian \(e^{2w}\) and use of circular angular distance. Hence
\[
  \mathbb P\{R(D,Z)<m\text{ at observation }\ell\}
                            \le C(m/\zeta)^5.                  \tag{14}
\]
No conditioning on a time selected by both particles has been used here.

Fix \(0<\rho<r_*\) and a local-time horizon \(H>0\). Start at observation \(\ell_0=0\). At \(\ell_j\) stop if the current radius is below \(m\), at least \(\rho\), or if \(\ell_j\ge H\). Otherwise, writing \(r_j\) for the current radius, advance by the largest \(2^q m\le r_j\), \(q\) a nonnegative integer. This increment lies in \([r_j/2,r_j]\) and all observations lie on the deterministic grid of multiples of \(m\). These are stopping times in the inverse filtration, by construction using the currently observed pair. At each observation the Brownian pair of (4) restarts with fresh increments by strong Markov at the return time, or by decomposing over deterministic grid levels. The normal and angular differences meet the hypotheses of Lemma 1 at each active step since \(\epsilon/r_j^3\le\zeta\). Resetting the angular lift by a multiple of \(2\pi\) does not change the payoff.

For all sufficiently small \(\zeta\), the conditional gain in the common bounded payoff \(\min(|D|^a,K\rho^p)\) at an active step is at least \(c r_j^p\): it starts uncapped and the cap at the end is no smaller than that in (5). Write \(J_0\) for the stopping index. Telescoping over at most \(1+\lceil H/m\rceil\) steps gives
\[
 c\,\mathbb E\sum_{j<J_0}r_j^p\le K\rho^p,\qquad
 \mathbb E\ell_{J_0}\le\rho^{1-p}\mathbb E\sum_{j<J_0}r_j^p
                         \le C\rho .                           \tag{15}
\]
Thus the probability of reaching or overshooting the clock horizon is at most \(C\rho/H\). The probability of stopping with radius below \(m\) before it is at most \(C(1+\lceil H/m\rceil)(m/\zeta)^5=o(1)\) by the grid union bound using (14). Otherwise radius at least \(\rho\) has been attained by \(T_H\).

For every fixed physical \(t>0\),
\[
 \lim_{H\downarrow0}\limsup_{\zeta\downarrow0}\mathbb P(T_H>t)=0 .
\]
In fact the initial log radius is at most \(\zeta^3\) in absolute value, so the intrinsic Brownian first hit of zero tends to time zero in probability. Its physical duration does too by tightness of the Brownian maximum on bounded times. After that hit the remaining duration has the fixed law of \(\int_0^{S_H}\exp(2w_s)ds\) for standard Brownian motion started at zero, tending to zero as \(H\downarrow0\). Applying (14)–(15), then sending \(\rho\downarrow0\) at fixed \(H\) and finally \(H\downarrow0\), gives
\[
 \lim_{\rho\downarrow0}\limsup_{\zeta\downarrow0}
  \mathbb P\!\left(\sup_{0\le v\le t}
       R\big(\log(|X^2_v|/|X^1_v|),\arg X^2_v-\arg X^1_v\big)<\rho\right)
                                   =0 .                        \tag{16}
\]
Here the superscripts label the chosen pair. The law of each finite system of regularized particles is used, not a proposed dynamics of singular particles started off the diagonal.

## 7. Passing to common-noise solutions

By the marginal convergence in §2 the finite families are jointly tight, including the common driver and all increasing push clocks. Take a subsequential limit on continuous infinite paths with the compact-time topology. Each marginal with the driver is the weak solution of (1), including its local time. In the joint limiting filtration the common driver is still Brownian: independence of future increments from bounded continuous functions of the joint past passes under joint convergence and then extends by a monotone class argument. The almost sure integral equations therefore hold simultaneously in this filtration. The local times are the same in it, for example by the occupation definition since the bracket density of the radius is one.

All limiting radii are positive on each fixed compact interval almost surely. On paths avoiding zero the strict event inside (16) is open, since the angular distance is continuous without a choice of lift. Intersecting it with avoidance of zero gives an open set in the full compact-time path space. By the open-set bound for weak convergence, (16) implies zero probability that this pair agrees on the interval. Take the finite union over pairs and countable union over positive rational endpoints. This proves the simultaneous instantaneous separation.

To deduce diffuseness, disintegrate with respect to the entire Cartesian driving path. By the joint weak uniqueness in §2, all conditional marginals for any fixed segment \([0,t]\) are the same kernel, independently of \(k\). For almost every driver its \(k\)-fold conditional coupling is supported on pairwise distinct segments. At most one segment can equal a prescribed \(z\) on this event, so the common marginal gives \(\{z\}\) mass at most \(1/k\). This holds for all \(z\) at once since the conditional marginal measures agree as measures on the path space. Intersecting over \(k\) and rational endpoints proves absence of atoms; restrictions to longer intervals inherit this by projecting to a shorter rational one. A strong solution would be a measurable function of the Cartesian driving path and could not have these conditional distributions. This finishes the proof.

## 8. Scope and attribution

* [Atar and Budhiraja, On the multi-dimensional skew Brownian motion, 2015](https://doi.org/10.1016/j.spa.2014.12.001), published p. 1914, pose the smooth-surface pathwise problem after local flattening. The unit circle has no flat part. On a neighborhood of the starting point the map to log radius and local angle is a smooth invertible flattening. In the **original physical time and original Cartesian noise** its Itô equation has smooth nonconstant diffusion matrix with rows the log-radius and angle gradients and singular vector \((0,\lambda)\) on the flattened interface. The local time of the log radius agrees with the circle local time since the radial derivative at 1 is one. Restricting the coupled solutions until either leaves the chart shows failure there already. One must not conclude that a driftless membrane with constant diffusion on a flat hyperplane has thereby been disproved.
* [R. F. Bass and K. Burdzy, Pathwise non-uniqueness for Brownian motion in a quadrant with oblique reflection, Theorem 2.3](https://arxiv.org/pdf/2405.06144#page=5) already give same-noise nonuniqueness and absence of a strong solution for an additive Brownian Skorokhod equation in a quadrant in a specified range of oblique reflection directions. Here the interface is a smooth, two-sided permeable circle with no corner or ordinary drift; the relative Cauchy shear uses curvature and a purely tangential push of any nonzero constant strength. No general priority for such failures with additive Brownian noise is claimed.
* The log-polar Brownian representation and the Cauchy law from inverse Brownian local time are classical. The Cauchy process here is a **relative shear of two synchronously driven particles**, not just the tangential trace of one. The flat-membrane companion uses a different limiting shear in a model with ordinary drift. Here curvature alone suffices, even at constant tangential strength.

* [Takanobu, Theorem B](https://doi.org/10.2977/prims/1195177258) treats uniqueness of laws; the present pathwise failure is compatible with weak uniqueness.

* [Hess-Childs–Rowan, Theorem 1.3 and Sections 4–6 (2026)](https://arxiv.org/html/2604.23883v1) established instantaneous same-driver nonuniqueness with weak uniqueness for an additive time-dependent drift. This earlier general phenomenon does not resolve the autonomous two-sided local-time membrane. The result here distinguishes paths on initial intervals, not necessarily their values at every fixed time.
