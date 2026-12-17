# Persistence and the Meander of Integrated Random Walks in Stable Domains of Attraction

Felix Dongting Fei · 17 December 2026

**Abstract.** We prove the discrete persistence exponent proposed by Profeta and Simon in a strictly stable domain of attraction, and strengthen it to regular variation of the survival probability. The joint conditioned area–velocity path converges to a canonical integrated stable meander. The result covers arbitrary uncentered stable attraction in the stated nonmonotone range, including lattice increment laws, and does not identify the slowly varying amplitude.

## Statement
Let $X_i$ be independent identically distributed real increments. Assume their uncentered sums divided by a positive sequence $a_n$, regularly varying of index $1/\alpha$, converge to $L_1$ for a nondegenerate strictly $\alpha$-stable Lévy process $L$, $0<\alpha<2$. Assume $L$ is nonmonotone, with $\rho=\mathbb P(L_1>0)\in(0,1)$, and put
$
 \theta=\frac{1-\rho}{1+\alpha\rho},\qquad
 D_s(a,b)=(s^{1+1/\alpha}a,s^{1/\alpha}b).
$
For a fixed start $(a,b)$ put $S_j=b+\sum_{i=1}^jX_i$, $A_j=a+\sum_{i=1}^j S_i$, and $\tau=\inf\{j\ge1:A_j\le0\}$. A positive-height start is called reachable when it can visit positive height and nonnegative velocity before killing with positive probability; we also allow the origin with this first-step convention. Write $u(n)=\mathbb P(\tau>n)$. Interpolate $A_j$ linearly in time and take $S_j$ as a right-continuous step path.

**Theorem.**
For every such start $u(n)=n^{-\theta}\ell(n)$, with $\ell$ positive and slowly varying. The conditional joint paths
$
 \left(A_{nt}/(n a_n),\ S_{\lfloor nt\rfloor}/a_n\right)_{0\le t\le1}
 \ \big|\ \{\tau>n\}
$
converge in joint Skorokhod $J_1$ topology to the integrated stable meander described below. Its unit-time marginal is a probability $\nu$ on strictly positive height, the quasi-stationary distribution of the killed integrated stable Lamperti kernels in the finite-weight class specified in the proof.

Profeta and Simon [1], p. 467 after Theorem A explicitly ask for the general discrete persistence exponent. Their continuous theorem is used here after sign reflection: their process stays below zero, and replacing their stable driver by $-L$ changes the positivity parameter to $1-\rho$. Vysotsky [2], Theorem 1 previously treats specialized one-sided classes, including exact equivalents there. Our claim gives no exact amplitude or bridge, and does not cover centering the velocity by a nonzero time-dependent centering sequence. The uncentered assumption is especially relevant at $\alpha=1$.

## Attraction and block inputs
Let $Z^z_t=(a+bt+\int_0^tL_s\,ds,b+L_t)$ for $z=(a,b)$, with $\tau_L$ the first loss of strict positivity in the area. For an interior start the minimum area on a compact time interval has no atom at zero. To justify this, the free two-coordinate density is bounded uniformly on each time interval bounded away from zero. After scaling, its characteristic-function modulus is bounded by
$
 \exp\!\left(-c\int_0^1|ut+v|^\alpha dt\right)
       \le \exp[-c'(|u|^\alpha+|v|^\alpha)] .
$
The second inequality is equivalence of positively homogeneous continuous functions on the unit circle. To exclude hitting $(0,0)$ at times between $\delta>0$ and $T$, enter an open box about it of radii $\varepsilon^{1+1/\alpha},\varepsilon^{1/\alpha}$. On entry before $T$ the strong Markov property and stable scaling give probability bounded below to stay for time $\varepsilon$ in a fixed multiple of the box. Indeed the scaled noise remains bounded in supremum with positive probability. The expected occupation of that larger box is at most $C\varepsilon^{1+2/\alpha}$ by the density bound, but at least $c\varepsilon$ times the entry probability. Let $\varepsilon\downarrow0$ and range over compact positive time intervals. No velocity jump occurs at area zero, by compensating jumps of absolute size exceeding any fixed $\eta>0$ against the predictable area and its absolutely continuous time marginals, and then sending $\eta\downarrow0$. A zero minimum in the interior of a time interval would therefore occur at a velocity continuity time and have derivative zero, an excluded hit of the origin. At the terminal time equality to zero has probability zero by the density bound.

The iid stable invariance principle gives $J_1$ convergence of the normalized velocities, jointly with uniform convergence of their integrated paths; on a $J_1$ coupling integration converges by boundedness and convergence at almost every time. The discrete area interpolation differs from this integral by at most $2\max_{j\le n}|S_j|/(n a_n)$ on unit time. We also use, for every $0<q<\alpha$,

$$
\sup_n \mathbb E\left[\left(\max_{j\le n}
 \left|\sum_{i=1}^jX_i\right|/a_n\right)^q\right]<\infty .\tag{1}
$$

For detail, at threshold $t a_n$, $t\ge1$, regular variation and Potter bounds give a large-jump probability and a centered truncated Kolmogorov bound at most $C t^{-\alpha+\eta}$ for arbitrarily small $\eta>0$. The latter uses $n\mathbb E[X^2;|X|\le t a_n]/(t a_n)^2$. The truncated deterministic drift divided by $t a_n$ has the same bound when $\alpha\ne1$, by the tail first-moment integral using zero uncentered mean for $\alpha>1$, and the truncated first absolute moment for $\alpha<1$. At $\alpha=1$ the normalized truncated expectation at $a_n$ is bounded by convergence of the truncated Lévy drift; Potter bounds the additional interval between $a_n$ and $t a_n$ by $Ct^{-1+\eta}$, and the original contribution by $C/t$. Thus for sufficiently large $t$ the drift is less than half the threshold, and integrating the tail proves (1). The continuous stable maximal moment follows from Lévy–Itô truncation, or the same estimates using stable scaling. In particular powers strictly below $q$ are uniformly integrable under block convergence.

Fix $\alpha\theta<p<q<\alpha$, and put $r(z)=\max(|a|^{1/(1+\alpha)},|b|)$, $w=1+r^p$. The continuous estimate of [1], scaling, and common-noise monotonicity in both state coordinates give

$$
\mathbb P_z(\tau_L>T)\le C\min(1,(1+r)^{\alpha\theta}T^{-\theta}).\tag{2}
$$

For a strictly positive dominating state use height $(1+r)^{1+\alpha}$ and velocity $1+r$ and scale from $(1,1)$. For weak nonnegative survival one may additionally raise the start by $(1,1)$. For strictly positive starts dominated by $(r_0^{1+\alpha},r_0)$, the same upper estimate uses $r_0^{\alpha\theta}$ instead of $(1+r)^{\alpha\theta}$. In particular raising a near-dead bounded start $(a,b)$ with $a<\delta,b<\varepsilon$ to $(2\delta,2\varepsilon)$ makes its weak survival probability vanish as $\delta,\varepsilon\downarrow0$ on each fixed positive horizon.

Let $U=\sup_{s\le T}|L_s|/T^{1/\alpha}$. Divide $[0,T]$ into intervals with endpoints $T2^{-j-1},T2^{-j}$, $j\ge0$. Each scaled maximal increment in that block has $p$-moment at most $C2^{-jp/\alpha}$, independently of survival to the left endpoint. Sum the increments using Minkowski in $L^p$ for $p\ge1$, or subadditivity of $p$th powers when $p<1$, on the final survival event. The geometric series converges by $p/\alpha>\theta$, giving
$
 \mathbb E_z[U^p;\tau_L>T]\le C T^{-\theta}(1+r)^{\alpha\theta}.
$
The same arguments apply to a raised start for weak survival and to a small dominating $r_0$ with the improved factor.

For $R\ge4,\ T=R-1$, set $K_R f(z)=\mathbb E_z[f(D_{1/R}Z^z_T);\tau_L>T]$. The deterministic area contribution from initial velocity is bounded, in the outer radius, by a constant times
$
 R^{-1/\alpha}(Rr)^{1/(1+\alpha)}
    \le C(1+R^{-1/\alpha}r).
$
For this inequality split at $r=R^{1/\alpha}$: below it the left side is at most one; above it divide by $R^{-1/\alpha}r$. Together with the initial-area, initial-velocity and integrated-noise terms this yields

$$
r(D_{1/R}Z^z_T)\le C[1+R^{-1/\alpha}r+U+U^{1/(1+\alpha)}].\tag{3}
$$

The added constant is multiplied by survival, controlled in (2); the deterministic term $R^{-p/\alpha}r^p$ needs no survival factor. The noise expectation on survival is controlled by the preceding dyadic sum. Thus

$$
K_R w\le C R^{-\theta}w,\qquad
 \frac{K_R w(z)}{w(z)}
 \le C R^{-p/\alpha}+\frac{C}{1+r^p}.\tag{4}
$$

The second estimate uses unconditional moments and is used only in the far region. Both estimates also hold for weak survival with a raised start, adjusting constants. These estimates do not require a quantitative strong approximation.

## Return, discrete transfer and conditional tightness
Let $K=[1,2]^2$. From starts in $K$, survival to $R/2$ has probability at least $cR^{-\theta}$ by [1] and monotonicity. Remove outputs at time $R/2$ of large normalized radius $>M$, at cost $CR^{-\theta}M^{-p}$ by the survival-weighted moment and deterministic area bound. Remove also outputs of height $<\delta$ but bounded radius, by splitting at $R/4$ and using the bounded free area density after rescaling and the survival upper estimate at $R/4$. Its cost is $C\delta R^{-\theta}$ (the constant can depend on the already fixed $M$). Choose $M$ large and $\delta$ small. Surviving mass at reasonable height and radius is at least $c'R^{-\theta}$. Scale time by $R$; the remaining duration is in $[1/4,1/2]$. From this compact we can steer the integrated path into $K^\circ$ with uniformly positive probability while keeping positive area.

Here is the support fact used for steering. A smooth strictly positive area curve with prescribed initial height and velocity and terminal jet in $K^\circ$ exists by choosing a Hermite interpolant and adding a large positive multiple of $t^2(T-t)^2$. Close uniform velocity approximation suffices. For strictly stable noise every Lipschitz velocity-control target starting from zero has a tube of positive probability. Truncate the Lévy–Itô decomposition at a small cutoff: the centered compensated small-jump martingale has small supremum with positive probability, by its vanishing quadratic variation in expectation. On the independent larger jumps, approximate the detrended velocity control by a step function, requiring finitely many jumps in suitable disjoint time and size neighborhoods and excluding the others. If both jump signs occur this is possible directly with elementary jumps; for one-sided nonmonotone stable noise $\alpha>1$, and the compensating drift in the opposite direction tends in magnitude to infinity as the cutoff decreases. The detrended Lipschitz control is then monotone with the available jump sign. Jumps can be chosen small compared with the tube width but larger than the cutoff; first discretize the control in value at such an increment and then make disjoint neighborhoods of its finitely many jump events. This gives positive probability, and robust margins with a finite cover of initial states and durations give uniform positivity on the compact used above. For a live wall start $a=0,b>0$, begin with velocity uniformly positive for a short prefix; after that use the same argument. This is also an open event for $J_1$ convergence and suffices for strict discrete survival near such wall starts.

It follows that the $K$-to-$K^\circ$ killed transition of $K_R$ is at least $cR^{-\theta}$, with $c>0$ independent of large $R$. Put $W_k=(A_k/(k a_k),S_k/a_k)$. For any sequence of blocks $k\to\infty,\ k'/k\to R$, free path convergence over the block with these scalings gives the stable dynamics up to $R-1$ followed by $D_{1/R}$. Upper bounds on any fixed compact in nonnegative height use weak nonnegative survival, a closed condition on the limiting continuous area. Weighted expectations have uniform integrability by (1). Lower transfer from $K$ uses the strict open controlled event, or interior killed transition convergence by the no-grazing argument. Interior weak path convergence of the killed transition is uniform on compact starts by the same sequential argument. Endpoint factors follow from regular variation of $a_k$. Outside a compact, use the deterministic estimate in (3) with the block scale ratios and unconditional block noise moments. The constants are uniform for sufficiently late blocks at fixed $R$, and the far estimate is $CR^{-p/\alpha}+C/(1+r^p)$. In particular choose $R$ first, then a far cutoff $M_R\ge R^{1/\alpha}$ large enough.

For sufficiently large deterministic $k$, the walk can reach $W_k\in K$ before killing with positive probability. If the stable driver has a positive heavy tail, start with an increment in a fixed narrow relative interval around $1.5a_k$, which has positive probability by attraction. Choose subsequent increments near two fixed bounded support values of opposite signs to keep velocities within $O(1)$ of this initial value, greedily choosing the sign to bring the deviation towards zero. One may use neighborhoods of radius $1/k$ to bound cumulative errors. If there is no positive stable tail, the nonmonotone driver is spectrally negative and $\alpha>1$; now $a_k/k\to0$. Starting with a fixed positive buffer, greedily track a ramp from that buffer to $1.5a_k$ by $k/4$, then hold that target: opposite bounded support values permit a uniform $O(1)$ deviation since the ramp slope tends to zero. The limits of the height and velocity after scaling are strictly between 1 and 2. A reachable fixed start is reduced to these constructions after a fixed finite prefix on a bounded positive-probability set of positive-height nonnegative-velocity states, adding a fixed buffer if needed. The origin is handled by the same positive first steps. Iteration at times $k_j\sim R^j k_0$ now gives upper and lower survival factors $CR^{-\theta}$ and $cR^{-\theta}$ per block (the lower event restricts outputs to $K$). By monotonicity between block times and then $R\to\infty$, this already proves $\log u(n)/\log n\to-\theta$.

For a fixed sufficiently large $R$, the initial factor $CR^{-p/\alpha}$ in the far drift estimate is strictly smaller than $cR^{-\theta}/16$. After choosing $M_R$ as above, choose near-dead thresholds $\delta,\varepsilon$ small. Outside the good compact
$
 C=\{r\le M_R,\ a\ge\delta\ \hbox{or}\ r\le M_R,\ b\ge\varepsilon\}
$
the killed weighted block expectation is at most $a_0 w$, for $a_0<\lambda_K$, where $\lambda_K>0$ is a common lower return bound to $K^\circ$ from $K$. At far radius this follows by the chosen cutoff; at the bounded near-dead states use raised comparison and the dyadic weighted moment with small dominating $r_0$. Compact sequential transfer proves the same for all sufficiently late discrete blocks. On $C$ the weighted output is bounded by a constant $b_0$, and its return to $K^\circ$ is bounded below by $\lambda_C>0$ by the same compact-control argument, including positive-velocity wall starts.

Let $s_j=\mathbb E[w(W_{k_j});\tau>k_j]$, $m_j=\mathbb P(\tau>k_j,W_{k_j}\in K)$, $c_j=\mathbb P(\tau>k_j,W_{k_j}\in C)$. Then
$
 s_{j+1}\le a_0s_j+b_0c_j,\qquad
 m_{j+1}\ge\max(\lambda_Km_j,\lambda_C c_j).
$
The seed has $m_0>0$, and $s_{j+1}/m_{j+1}\le(a_0/\lambda_K)s_j/m_j+b_0/\lambda_C$ stays bounded. At intermediate times the unconditional partial-block moments are uniformly bounded relative to $s_j$, as their start and end scales differ by at most a fixed factor. Survival there is at least $m_{j+1}$. Consequently the conditional measures $\mu_n=\mathcal L(W_n\mid\tau>n)$ have bounded $w$-moments and $u(\lfloor n/2\rfloor)/u(n)$ is uniformly bounded (for $R\ge4$, at most two successive block ratios are needed). The conditional height also stays away from zero in the tightness sense: split at $\lfloor n/2\rfloor$ and condition on prior survival and state. The free normalized area innovation over the remaining block has distribution converging to a bounded continuous density, so the supremum over translations of its mass in an interval of length $\delta$ is at most $C\delta+o(1)$. Divide by survival using the ratio just obtained. Thus every limit of $\mu_n$ has positive height and mass uniformly concentrated on interior compact sets, as the compact set grows.

## The stable spectral law
Work on the Banach lattice of continuous functions on $a\ge0$ with $f/w$ vanishing at infinity, norm $\sup |f|/w$. For $a=0,b>0$ use positivity at times $t>0$; for $a=0,b\le0$ set the killed row to zero. These are the boundary values implied by the small dominating-start estimate. For $Q,R>1$ scaling gives $K_QK_R=K_{QR}$. Indeed the second surviving block lasts $(R-1)Q$ in the original clock after the first block of length $Q-1$, and both transitions together scale by $D_{1/(QR)}$. Each operator preserves the weighted space: at infinity split $f$ into a bounded piece plus a piece of size at most $\epsilon w$ and use (4).

For continuity and compactness on good compact sets, take a short free initial step of length $\eta$ and follow it by the remaining killed transition, with zero extension to invalid initial heights. The probability cost of the short startup tends uniformly to zero on a compact of positive-height or positive-velocity starts: near the wall height is protected by a strictly positive initial velocity, and elsewhere initial height is bounded away from zero. The error in weighted total variation tends uniformly to zero by Hölder and the larger $q$-moment of the free terminal state. The first free-step density is integrable and translated by the deterministic state dependence. Translation continuity in weighted total variation follows by truncation using that larger moment. It follows that killed weighted rows are equicontinuous there. At the dead wall the small dominating-start bound gives vanishing weighted rows by the same moment argument or the improved dyadic estimate.

Choose a continuous cutoff $\chi=1$ on $C$, supported in a compact enlargement touching only the positive-velocity wall. Then $\chi K_R$ is compact by Arzelà–Ascoli; $(1-\chi)K_R$ has norm at most $a_0$. The positive return bound gives $r(K_R)\ge\lambda_K>a_0$. The positive quasi-compact operator theorem yields a nonnegative right eigenfunction $h$ and a nonnegative left eigenmeasure $\nu$ at $r(K_R)$. The left object is a measure with finite $w$ moment by weighted $C_0$ duality. Killed transition has an absolutely continuous output, so $\nu$ is supported in the interior; the control construction makes the transition charge each nonempty interior open set from every interior start. Thus $\nu$ has full interior support and $h>0$ there. Equality in the integrated triangle inequality for any peripheral eigenfunction forces a common complex phase on the full interior support of a killed row. This implies no other peripheral root and geometric simplicity: if two independent positive principal functions existed, a linear combination would change sign inside or vanish at an interior point without vanishing identically. A Jordan vector is ruled out by pairing with the positive left eigenmeasure. We obtain, in weighted operator norm,
$
 r(K_R)^{-j}K_R^j\longrightarrow h\nu/\nu(h).
$
The identity $K_R^j1(z)=\mathbb P_z(\tau_L>R^j-1)$ and [1] identify $r(K_R)=R^{-\theta}$. Normalize $\nu$ to be a probability. The spectral convergence gives uniform normalized weak attraction for starting measures with common bounded $w$ moment and common positive mass on a fixed interior compact, because their $h$-integrals stay bounded below. For any $Q>1$, commutation and simplicity show $\nu K_Q=c(Q)\nu$. Using (2) and the lower continuous survival bound on a favorable compact, integrate the survival probabilities at times $Q^j-1$ to get $c(Q)^j\asymp Q^{-j\theta}$, hence $c(Q)=Q^{-\theta}$. Uniqueness of the quasi-stationary law is asserted only among probabilities with finite $w$ moment on live starts.

## Regular variation and full path convergence
Given any sequence $n\to\infty$ fix a large integer $J$ and start at $m=\lfloor n/R^J\rfloor$. Along a subsequence $\mu_m$ has an interior weak limit, with uniform moment and interior compact-mass bounds. Each of the $J$ normalized blocks tends to $K_R$ on interior compact starts. Iteration follows by weak convergence of the unnormalized killed laws; the tighter compact restrictions at intermediate stages follow either from the free moment bound and the area-density estimate at positive elapsed time or from the interior limiting laws. After normalizing, the limiting survival denominator is positive. Spectral attraction as $J\to\infty$ is uniform over all possible starting limits, proving $\mu_n\Rightarrow\nu$. For $Q>1$ the transition from $n$ to $\lfloor Qn\rfloor$ now yields $u(\lfloor Qn\rfloor)/u(n)\to\nu K_Q1=Q^{-\theta}$. Inverting block ratios proves the same for $0<Q<1$. The continuous stable process from a fixed interior start also has regularly varying survival and conditional endpoint $\nu$: use the same kernel attraction and semigroup decomposition into a growing number of $R$ blocks and a remaining factor in $[1,R]$, where the weighted norms remain bounded and $\nu K_Q=Q^{-\theta}\nu$.

For the path near time zero, Potter bounds for $u$ and $a_n$, and independence of each velocity block from survival to its left endpoint, give

$$
\limsup_n \mathbb E\left[\left(\max_{j\le\delta n}|S_j|/a_n\right)^p
                     \,\middle|\,\tau>n\right]
 \le C\delta^{\,p/\alpha-\theta-(p+1)\eta}\tag{5}
$$

for $\eta>0$ small. Indeed take dyadic blocks of index size $l$ between a fixed large cutoff and $\delta n$. On each block the contribution to the $p$th moment is bounded by $C(a_l/a_n)^p u(l)/u(n)$. Potter bounds this by $C(l/n)^{p/\alpha-\theta-(p+1)\eta}$, and sum either the $p$th roots (Minkowski) or the bounds themselves ($p<1$). The finite earliest block, including the fixed velocity, costs $O(a_n^{-p}/u(n))\to0$. The early area is bounded by the early velocity maximum times the time length, plus a vanishing fixed initial height.

On every $[\delta,1]$, conditional on survival through $\lfloor\delta n\rfloor$, the initial rescaled law converges to $D_\delta\nu$; independent future increments give joint stable path convergence. Further strict survival is a continuity event by the no-grazing result on an interior start, and its limiting probability is $\delta^\theta$ by regular variation. Thus the limit fragment is the integrated stable path started with law $D_\delta\nu$, conditioned to survive the remaining duration. These fragment laws are consistent by the Markov property and the eigenmeasure scaling. Estimate (5) supplies a vanishing initial segment in probability in the uniform metric, hence also for $J_1$ splicing at deterministic $\delta$, where limiting paths have no velocity jump almost surely. Together this establishes the full $J_1$ convergence from the origin in scaled path coordinates. The same late fragments and early bound hold for the continuous stable process started at a fixed interior point and conditioned on a long survival, using its survival regular variation, scaling and continuous maximal moments. This also constructs the canonical meander claimed in the theorem, without asserting a positive limit of the slowly varying factor or any bridge principle.

## References

1. [Profeta and Simon, Persistence of integrated stable processes](https://doi.org/10.1007/s00440-014-0577-5).
2. [Vysotsky, Positivity of integrated random walks](https://doi.org/10.1214/12-AIHP487).
