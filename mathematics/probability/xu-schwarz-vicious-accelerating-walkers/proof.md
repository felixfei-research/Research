# Persistence of Vicious Accelerating Walkers: the Xu–Schwarz Bound and Cone Exponents

Felix Dongting Fei · 17 December 2026 · revised 24 December 2026

**Abstract.** For $N$ independent Brownian accelerators killed at the first collision, the exact persistence exponent is strictly below $N(N-1)/8$ for every $N\ge3$, proving the conjectured Xu–Schwarz bound. The exponent is of order $N^{3/2}$. We obtain exact survival equivalents in all proper full-dimensional open convex polyhedral cones through the killed kinetic Ornstein–Uhlenbeck semigroup. For a planar wedge the exponent is continuous, strictly decreases with opening, and diverges at order the inverse square root of the opening.

## Statements
Let $W$ be standard Brownian motion in $\mathbb R^d$, $V_t=v+W_t$, and $A_t=x+\int_0^t V_u\,du$. For a full-dimensional proper open convex polyhedral cone $C$, possibly with lineality, let $\tau_C=\inf\{t>0:A_t\notin C\}$. The start is any $x\in C,v\in\mathbb R^d$. Write $D_t(x,v)=(t^{3/2}x,t^{1/2}v)$.
**Theorem 1.**
There are $\theta(C)>0$, a strictly positive $H_C$ in $C\times\mathbb R^d$, and $\eta>0$ such that at every fixed interior start $z$,
$
 \mathbb P_z(\tau_C>t)=H_C(z)t^{-\theta(C)}+O_z(t^{-\theta(C)-\eta}).
$
The exponent is minus the logarithm of the spectral radius at time one of the killed Lamperti semigroup described below. The amplitude is killed-harmonic in physical time and $H_C(D_b z)=b^{\theta(C)}H_C(z)$ for $b>0$.

**Theorem 2.**
For a planar wedge of opening $\gamma\in(0,\pi)$, $\theta(\gamma)$ is continuous and strictly decreasing,
$
 \theta(\gamma)\asymp\gamma^{-1/2}\quad(\gamma\downarrow0),\qquad
 \theta(\pi/2)=1/2,\qquad \lim_{\gamma\uparrow\pi}\theta(\gamma)=1/4.
$

**Theorem 3.**
In the strict ordering cone $x_1<\cdots<x_N$ of independent Brownian accelerators of common variance, the exact exponent $\theta_N$ is strictly less than $N(N-1)/8$ for all $N\ge3$. For $N=2$ it is $1/4$, and for $N=1$ it is zero. Moreover $cN^{3/2}\le\theta_N\le CN^{3/2}$ for all sufficiently large $N$, with universal positive constants.

Xu and Schwarz [6], Sections II–III and Figures 2–3, proposed continuous decrease in the wedge opening and the pair-count upper bound for accelerating Gaussian walkers. Their exact orthant and half-plane exponents follow from the scalar random-acceleration exponent. We use that scalar theory [3, 2], not a reflection principle for these coupled constraints. The statements do not give the exact exponent for $N\ge3$, leading narrow-wedge or large-$N$ constants, or discrete, unequal-variance, or Lévy analogues.

## Killed Lamperti semigroup and exact equivalents
With $t=e^s-1$, set $X_s=e^{-3s/2}A_t$ and $Y_s=e^{-s/2}V_t$. The resulting process satisfies

$$
dX_s=(Y_s-\tfrac32 X_s)ds,\qquad dY_s=-\tfrac12Y_s ds+dB_s.
 \tag{1}
$$

The transformed killing constraint is unchanged by dilation.

The spectral mechanism is related to the general killed-semigroup Lyapunov theory of Guillin, Nectoux and Wu [4], Theorem 2.2 and Section 5. Indeed, with $P=Y-\tfrac32 X$, (1) is the kinetic Langevin process
$
 dX=P\,ds,\qquad dP=(-2P-\tfrac34X)\,ds+dB_s
$
in a quadratic confining potential. We give a direct verification on the closed polyhedral cone below, including its nonsmooth boundary, and use the resulting principal eigenvalue for the specific cone comparisons and many-walker estimates; the general spectral mechanism is not claimed as new. The specific smooth-domain result of [4], Theorem 6.9, does not directly treat arbitrary polyhedral corners.

Use the closed position cone to define
$K_s f(z)=\mathbb E_z[f(X_s,Y_s);\ X_u\in C,\ 0<u\le s]$.
A boundary start is dead if some active face has nonpositive inward velocity. Negative inward velocity exits immediately; zero inward velocity is regular for exit: the event of a positive time interval without leaving the scalar positive half-line, starting at zero position and velocity, is a germ event, and by symmetry and the nondegenerate one-time marginal cannot have probability one. The initial comparison with small strictly positive scalar starts uses the same order coupling and this immediate exit. Inward velocity at every active face makes a boundary start live. We use the Banach space of continuous functions on the closed position cone times velocity space with $f/w$ vanishing at infinity, for an exponential Gaussian weight $w$.

We give the compactness and positivity details. In coordinates in which the invariant covariance of (1) is identity, the linear conditional mean is $M_s z$ and innovation covariance $C_s=I-M_sM_s^*>0$ for $s>0$; the rank follows since the noise controls velocity and its integral. With $w=e^{a|z|^2}$, $0<a<1/2$, the free exponential-moment ratio is
$
 \frac{\mathbb E_z w(X_s,Y_s)}{w(z)}
 =\det(I-2aC_s)^{-1/2}
 \exp\{a z^*[M_s^*(I-2aC_s)^{-1}M_s-I]z\}.
$
The exponent matrix is strictly negative for $s>0$: the relevant squared singular values yield ratios $\lambda/(1-2a+2a\lambda)<1$. This ratio is bounded for bounded $s$, tends to zero at infinity for fixed $s>0$, and the same statements hold for a slightly larger $a<1/2$.

At any compact set approached by dead-face data, survival to a fixed time tends uniformly to zero along convergence to those data. Bound the projected scalar start from above by small positive height and velocity in the common-noise order and use origin exit regularity (or scalar scaling). Hölder's inequality and the larger exponential moment then make the weighted killed row tend to zero at such a point. On a compact subset of live starts, the probability of exit in a short initial interval tends uniformly to zero. Indeed, near any live start the currently active or near-active constraints have strictly inward derivative bounded away from zero for a short time with probability tending to one; the other constraints have positive initial slack. Compare $K_s$ on this compact set to a free initial Gaussian step of length $\delta$ followed by killed evolution (zero extend functions outside the domain). The error tends uniformly to zero as $\delta\downarrow0$ in weighted total variation, again by the larger moment. For fixed $\delta$ the free smoothing is continuous in the initial vector in weighted total variation. Thus killed rows are equicontinuous on compact subsets of the live set and extend by zero at dead points. The vanishing far rows and Arzelà–Ascoli now prove compactness of $K_s$ for every $s>0$.

The killed transition from a live start charges every nonempty open subset of the interior phase space. A smooth control with given starting and terminal position and velocity jets can be made to keep position strictly inside the convex cone at all positive times: first shorten the two endpoint velocity adjustments to stay in small interior balls (or follow the strictly inward jet at the initial boundary), then smoothly join the resulting points inside the cone. Brownian support for a smooth velocity control gives positive probability of a small uniform tube, preserving these constraints including the positive initial inward derivative when needed. The killed law has no terminal boundary mass, being dominated by the free nondegenerate Gaussian at positive time.

For completeness, restrict to functions zero on dead points, since the range is in that ideal. On this space the live transition positivity and a uniform positive compact-interior return bound imply a positive spectral radius. The compact positive-operator Perron theorem gives a nonnegative eigenfunction and eigenmeasure. Positivity of each live row implies that the eigenfunction is positive on the live set and the eigenmeasure charges every interior open set. It has no boundary mass by the transition identity. The triangle inequality $|K_s f|\le K_s |f|$, integrated against that eigenmeasure, implies equality for any peripheral eigenfunction; full support of each killed row forces a single complex phase on the interior. Positive eigenfunctions at the radius are therefore unique up to scale: otherwise a linear combination of two would take both signs or vanish at a live point without being identically zero. No Jordan vector at this radius is possible by pairing with the positive left eigenmeasure. The radius is strictly below one: survival from a fixed interior start is at most scalar survival for any one support face, which is $O(t^{-1/4})$ in physical time. A putative radius at least one contradicts that decay by the compact spectral decomposition applied to the function $1$, which has positive eigenmeasure mass.

Write $r(K_1)=e^{-\theta}$. Commutation makes the principal right and left eigenspaces semigroup invariant; the multiplier is $e^{-s\theta}$ by positivity, continuity and the multiplicative identity. The strict spectral gap gives, for killed survival in log time, $e^{-s\theta}H_C(z)+O(w(z)e^{-(\theta+\eta)s})$: first use integer times, then interpolate by the uniformly bounded fractional-time operators from the moment estimate. This proves the asserted exact equivalent in physical time with $\eta$ decreased to at most one. Brownian scaling of that equivalent gives the amplitude homogeneity. Unwind the identity $K_s H_C=e^{-s\theta}H_C$ using this homogeneity to obtain killed harmonicity in physical time.

## Wedge exponents
Align wedge bisectors. For strictly nested wedges, the positive principal amplitude for the larger wedge restricts to the weighted space for the smaller wedge (weights may be chosen the same). At each smaller interior start, there is positive probability to leave the smaller wedge while staying in the larger wedge and end in its interior. This follows by choosing a smooth controlled path with these properties and applying Brownian support. Comparing the two killed kernels on the larger amplitude and integrating against the smaller left eigenmeasure gives strict inequality between the radii, and hence strict decrease of the exponent.

To vary the opening locally within $(0,\pi)$, map the wedges linearly to a common reference wedge, applying the same map to velocity. Only the positive definite covariance of the driving Brownian motion varies. We record the operator-norm argument. A fixed large time $s$ gives the far-row estimates uniformly in a small covariance neighborhood, with a common Gaussian weight: choose it in invariant coordinates at the base point and use strict contraction in the displayed Gaussian ratio, which is stable by continuity. Near-dead row estimates are also uniform because every inward scalar variance stays bounded above and away from zero. For any convergent sequence of covariance parameters and live initial states, couple the free drivers using the continuous positive square root. On a time interval away from zero there is almost surely no tangential first hit of a face: each face position is a continuously differentiable Gaussian process with uniformly bounded one-time densities on compact positive times, so Bulinskaya's lemma [1] excludes a zero with zero derivative. A boundary equality at a positive deterministic terminal time has probability zero. At live boundary starts use a short initial interval of strictly inward derivative at the active faces. Hence killed prefix endpoint laws converge weakly by uniform path convergence under this coupling. To upgrade to weighted total variation, replace killing over the final interval of length $\delta$ by a free smoothing step; the weighted discrepancy tends to zero uniformly on good compact sets as $\delta\downarrow0$. Otherwise along a compact convergent subsequence a hit in the shrinking final interval would imply a first hit at the terminal time or tangential contact, both null; the moment bound gives the weighted version. At fixed $\delta$, Gaussian smoothing converts weak convergence to weighted total variation by truncating the prefix states and covering their compact set by finitely many Gaussian kernels continuous in state and covariance in weighted total variation. These arguments, together with the uniformly small dead and far rows, prove norm continuity of $K_s$. Its simple isolated principal eigenvalue is continuous, giving continuity of $\theta$.

The orthant survival factors into independent scalar survivals and the half-plane retains just one scalar condition, yielding $1/2$ and $1/4$ respectively. As $\gamma\uparrow\pi$, monotonicity bounds $\theta(\gamma)$ below by $1/4$. To prove the reverse limiting bound, fix a compact interior box $B$ in the half-plane. At any sufficiently large fixed time $S$ in log time the half-plane spectral decomposition gives $K_S(z,B)\ge c e^{-S/4}$ on $B$, by testing against a nonnegative continuous function supported there. As the wedges increase to the half-plane this lower bound, with $c/2$, holds uniformly on $B$ for all sufficiently large openings. Indeed the controlled convergence of the free paths, absence of deterministic terminal hits, and compactness of initial states apply as above; alternatively use monotone uniform convergence for the continuous test by the compactness of $B$. Iterating gives $\theta(\gamma)\le 1/4-\log(c/2)/S$, then let $S\to\infty$.

### Small openings
Put $\kappa=\tan(\gamma/2)$, so survival requires $X_\parallel>0$ and $|X_\perp|<\kappa X_\parallel$. The two processes are independent. Set $R=\kappa^{-1/4}$ and $w=\kappa R/4$. On each unit log-time interval steer the longitudinal coordinate near $R$, staying in $[R/2,2R]$ and returning to a fixed relative compact neighborhood of $(R,3R/2)$ in position and velocity. A bounded smooth relative control costs $O(R^2)$ in squared Cameron–Martin norm. A symmetric fixed Brownian tube under that shift has probability at least its unshifted probability times the exponential of minus half the norm squared, by conditional Jensen and symmetry. Independently require transverse confinement $|X_\perp|<w$ and return to a smaller interior position–velocity box every $w^{2/3}$ units. Scaling position by $w$, velocity by $w^{1/3}$, and time by $w^{2/3}$ gives bounded drift and standard noise, and a uniformly positive return probability by compact families of controlled tubes. Iteration costs at most $\exp[-CT(R^2+w^{-2/3})]$ up to a fixed positive factor. The chosen starting points are allowed because the exponent is independent of interior start. Thus $\theta\le C\kappa^{-1/2}$.

Conversely, sample at distance $\delta=C_0(\kappa R)^{2/3}\le1$ in log time, with $C_0$ large, and write $m=\lfloor T/\delta\rfloor$. The covariance matrix of the centered longitudinal positions has bounded diagonal and row sums at most $C/\delta$, by exponential covariance decay. Its Gaussian quadratic moment consequently gives
$
  \mathbb E \exp\{c\delta\sum_{j=1}^m (X_{\parallel,j}
                            -\mathbb E X_{\parallel,j})^2\}
  \le e^{CT};
$
use the eigenvalue bound and trace estimate in the Gaussian determinant formula. The squared mean contributes at most $C_z$ in the $\delta$-weighted sum because it decays exponentially (with a possible change in constants). Thus the probability that at least half the samples exceed $R$ is at most $e^{-cR^2T+CT+C_z}$, up to harmless rounding. Otherwise condition on the longitudinal history and select at least $m/2$ times with $X_\parallel\le R$; survival requires $|X_\perp|\le\kappa R$ there. Given the transverse history through the preceding selected time, its position innovation has variance at least $c\delta^3$, by the integral of $(e^{-u/2}-e^{-3u/2})^2$. Thus each constraint has conditional probability at most $C\kappa R/\delta^{3/2}<1/2$. Their product is at most $e^{-cT/\delta}$ asymptotically. This proves the opposite exponent bound $c\kappa^{-1/2}$.
 
## Order of the many-walker exponent
In log time let $R=N^{1/4}$. For the upper exponent bound, take equally spaced centers in $[-R,R]$ with distance $w\asymp R/N$. Start near their stationary jets $(c_i,3c_i/2)$ and require each position to stay within $w/3$ of its center. Relative to the centered processes, the displacements require constant Brownian controls $3c_i/4$; the symmetric confinement sets and conditional Jensen give a total squared-control cost $O(T N R^2)$. The centered confinement cost is at most $O(TN w^{-2/3})$ in the negative logarithm, from the small-box returns just used. Both terms are $O(TN^{3/2})$.

For the lower exponent bound use a grid with $\delta=C_0(R/N)^{2/3}$. If at least half the observation times have at least half the walkers outside $[-R,R]$, the same Gaussian quadratic estimate, multiplied over independent particles, bounds the probability by $e^{-cTNR^2+CTN+C_z}$ asymptotically. Otherwise at least half the times have at least $l=\lfloor N/2\rfloor$ walkers inside that interval. Given the state at a preceding grid time, the next position innovations are independent Gaussians of variance at least $c\delta^3$. For any fixed subset of $l$ labels the ordered subregion of $[-R,R]^l$ has volume $(2R)^l/l!$, whatever the prescribed ordering. Thus the probability for one time is at most
$
 2^N (C\delta^{-3/2})^l (2R)^l/l!\le e^{-cN}
$
by taking $C_0$ sufficiently large. For any fixed subset of observation times, multiply through conditional expectation. The union over such subsets costs at most $2^m$, negligible against $e^{-cNm}$ for large $N$. This yields rate at least $c N/\delta\asymp N^{3/2}$, as claimed.

## The strict Xu–Schwarz bound
### Scalar slope inequality
Let $h(a,v)=a^{1/6}H(v/a^{1/3})$ be the positive killed harmonic for integrated standard Brownian motion, normalized as in [3, 2]. For $u=v/a^{1/3}$ its equation is
$
 H''=(2/3)u^2H'-(1/3)uH.
$
Common-noise monotonicity of survival and the scalar equivalent give $H'\ge0$. A zero at $u\ne0$ would have $H''=0$ there, contradicting the equation. A zero at $u=0$ would give $H''(0)=0$ and $H'''(0)=-H(0)/3<0$, again impossible. Hence $F=H/H'>0$ is smooth.

Up to positive constants, the two factors of the explicit formula [2], Eq. (4) are
$
 \begin{cases}
  u\, U(1/6,4/3,2u^3/9), & u>0,\\
  (-u)e^{2u^3/9}U(7/6,4/3,-2u^3/9), & u<0,
 \end{cases}
$
where $U$ is the confluent hypergeometric function. Its positive-argument expansion
$
 U(a,b,z)=z^{-a}\bigl[1-a(1+a-b)/z+O(z^{-2})\bigr]
$
and the differentiated version give
$
 \begin{aligned}
 F(u)&=2u+\tfrac32u^{-2}+O(u^{-5}) &&(u\to+\infty),\\
 F(u)&=\tfrac32u^{-2}+O(|u|^{-5}) &&(u\to-\infty).
 \end{aligned}
$
In both tails $F''=9u^{-4}+O(|u|^{-7})>0$. Differentiating these asymptotics is justified by the corresponding positive-argument expansions for the successive $U$ derivatives, or by $U_z(a,b,z)=-aU(a+1,b+1,z)$ [5].

Direct differentiation of the scalar equation yields

$$
F'=1+(u/3)F(F-2u),\tag{2}
$$

$$
F''=F(F-4u)/3+(2u/3)(F-u)F',\tag{3}
$$

$$
F'''=(2/3)[2(F-2u)F'+u(F')^2-2F]
               +(2u/3)(F-u)F''. \tag{4}
$$

For $u>0$, $F>2u$: the difference is positive near both endpoints and at any zero its derivative is $-1$ by (2). If $F''(u)=0$ at $u\ne0$, put $t=F/u$, which cannot equal 1 by (3). This equation gives $F'=t(4-t)/(2(t-1))$, and (4) simplifies to
$
 F'''=-\frac{F(t-2)(t^2-2t+4)}{2(t-1)^2}.
$
Thus zeros on the negative side would all be strict upcrossings and on the positive side all strict downcrossings (where $t>2$), excluded by the positive tail signs. At zero $F''=F^2/3>0$, so $F''>0$ everywhere. Convexity and $F(-\infty)=0$ imply $F'\ge0$. For $u<0$ this gives $F-uF'>0$; for $u\ge0$ use the derivative $-uF''$ and limiting value zero at $+\infty$.

The perspective $rF(v/r)$ for $r>0$ is convex and positively homogeneous of degree one, hence subadditive. It is strictly increasing in $r$ for each $v$, by $F-uF'>0$. Since $(a+b)^{1/3}<a^{1/3}+b^{1/3}$, the reciprocal logarithmic velocity slope $f=h/h_v$ obeys

$$
f(a+b,v+w)<f(a,v)+f(b,w)
       \qquad(a,b>0;\ v,w\in\mathbb R).
 \tag{5}
$$

The same inequality holds for $h_2$, the harmonic of variance-two velocity noise, by rescaling both state coordinates.

### Product subharmonicity and the strict exponent comparison
In the ordering cone define $G=\prod_{i<j}h_2(x_j-x_i,v_j-v_i)$, and write $g_{ij}=\partial_v\log h_2(x_j-x_i,v_j-v_i)>0$, with $f_{ij}=1/g_{ij}$. Each factor is harmonic for the physical generator $\mathcal L=\sum_i(v_i\partial_{x_i}+\frac12\partial^2_{v_i})$. The product cross terms between disjoint pairs vanish. Each triple $i<j<k$ contributes to $\mathcal LG/G$ exactly
$
 g_{ij}g_{ik}-g_{ij}g_{jk}+g_{ik}g_{jk}
   =g_{ij}g_{ik}g_{jk}(f_{ij}+f_{jk}-f_{ik})>0,
$
because positions and velocities of consecutive gaps add and (5) is strict. Consequently $\mathcal LG>0$ for $N\ge3$. The dilation degree of $G$ is $p=N(N-1)/8$, by the degree $1/4$ of each factor. The Lamperti generator therefore maps $G$ to $\mathcal LG-pG$.

Apply the stopped Itô identity to $e^{ps}G(X_s,Y_s)$, localizing inside positive gaps and bounded radius. At a first true collision some gap vanishes with nonpositive relative velocity, and its scalar harmonic tends to zero there, including at the origin by homogeneity and continuity. The product has polynomial growth by the scalar formula and thus finite dominating moments on finite-time Ornstein–Uhlenbeck path suprema. The stopped values converge in expectation to the killed terminal value. The drift integrals increase by localization and are strictly positive, since every interior-start path stays interior for a nonzero initial interval almost surely. Therefore $K_sG>e^{-ps}G$ at every interior start for $s>0$. The product belongs to the exponential weighted space, and the principal left measure $\nu$ has $0<\nu(G)<\infty$; integration gives $e^{-s\theta_N}\nu(G)>e^{-ps}\nu(G)$. This is the desired strict bound. For two walkers the relative gap is scalar and has exponent $1/4$.

## References

1. [Bulinskaya, On the mean number of crossings of a level by a stationary Gaussian process](https://doi.org/10.1137/1106059).
2. [Denisov and Wachtel, Exit times for integrated random walks](https://doi.org/10.1214/13-AIHP577).
3. [Groeneboom, Jongbloed and Wellner, Integrated Brownian motion, conditioned to be positive](https://doi.org/10.1214/aop/1022677447).
4. [Guillin, Nectoux and Wu, Quasi-stationary distribution for strongly Feller Markov processes by Lyapunov functions and applications to hypoelliptic Hamiltonian systems](https://doi.org/10.4171/JEMS/1418), J. Eur. Math. Soc. 26 (2024), 3047–3090.
5. NIST Digital Library of Mathematical Functions, [§13.7](https://dlmf.nist.gov/13.7) and [§13.3](https://dlmf.nist.gov/13.3).
6. [Xu and Schwarz, Vicious accelerating walkers](https://arxiv.org/abs/1108.2490v2), [published DOI](https://doi.org/10.1209/0295-5075/96/50009).
