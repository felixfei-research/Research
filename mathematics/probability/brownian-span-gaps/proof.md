# Accumulation, Boundary Dimension and Ranked Gaps in the Brownian Span Set

**Felix Dongting Fei**  
December 17, 2026

**Abstract.** The span set records the time differences at which one-dimensional Brownian motion revisits a value. Almost surely, intervals inside and outside the set accumulate below the longest span. Near every boundary point, the boundary has Hausdorff and both box dimensions one half, and the lengths on both sides have rank exponent minus two. After multiplication by the square of the rank, the two ranked length sequences converge in probability to positive random limits determined by the same occupation density. The paper treats these limits, not the full joint distribution of the ordered lengths.

Part I proves accumulation at the longest span by a marked stable-clock construction. Part II combines that construction with the Gaussian and scaling estimates proved in the appendix to obtain the local dimension and rank exponent. Part III uses the same estimates and the positive occupation near the longest span to identify the leading random limits. Notations and equation numbers are local to each part unless a different part is explicitly named. In particular, the symbol for the longest span in Part I is not the occupation-density limit in Part III.

## Part I: Almost sure gaps accumulating at the longest Brownian span

**Theorem.** For standard real Brownian motion $W$ let
$$
 S=\{t-s:0\le s\le t\le1,\ W_s=W_t\},\qquad L=\max S.
$$
Almost surely, arbitrarily close to $L$ from below there are both interior points of $S$ and interior points of its complement. In particular each has infinitely many connected components with nonempty interior. This gives a negative answer to Evans–Pitman–Tang [1], Open Problem 3.8(2), and the almost surely infinite alternative in 3.10(1). It does not identify the ranked gap lengths.

We first study two independent standard Brownian motions $X,Y$ on the half-line. Put
$$
 M(h)=\max_{s+t=h}(X_s+Y_t),\qquad m(h)=\min_{s+t=h}(X_s+Y_t),\qquad s,t\ge0.
$$
Both functions are continuous (rescale the optimizing interval to $[0,1]$). For $c>0$ let $T=\inf\{h:M(h)\ge c\}$. We prove that for Lebesgue-almost every $c>0$, almost surely $0<T<\infty$, $m(T)<c=M(T)$ and both $M(h)<c$ and $M(h)>c$ occur arbitrarily close to $T$ from the right. The level quantifier here suffices for the theorem.

### 1. A symmetric stable path on the level axis

For this two-motion assertion take $c$ independent exponential of mean one, independent of the motions. Write
$$
 A(u)=\inf\{s:X_s>u\},\quad B(v)=\inf\{t:Y_t>v\},\qquad u,v\ge0.
$$
These are the right-continuous versions, with $A(0)=B(0)=0$. Their left limits at positive levels give the first times of reaching those levels; at zero use zero. They are independent driftless stable subordinators of index $1/2$: the strong Markov property and the Brownian hitting transform give $\mathbb E e^{-\lambda A(u)}=e^{-u\sqrt{2\lambda}}$ and stationary independent increments. A jump of $A$ at $u$ is the length of the excursion of $X$ below its running maximum $u$ on $(A(u-),A(u))$, and likewise for $B$. We use the standard Brownian excursion marking theorem: conditionally on both subordinators and the independent $c$, these excursions, taken as positive depths, normalized to unit duration and divided by the square root of their duration, are independent normalized Brownian excursions. This is the Poisson excursion description of reflected Brownian motion (the regulator is the running maximum), disintegrated by lifetime; the normalized law is the three-dimensional Bessel bridge [5]. Conditioning on the jump locations and sizes conditions on the subordinators, since they have no drift.

Almost surely there are no jumps at $c$ or simultaneous jumps of $A(u)$ and $B(c-u)$, by independence and diffuseness of $c$. On $[0,c]$ form the càdlàg path
$$
 Z(u)=A(u)+B((c-u)-)-B(c).
$$
Conditionally on each fixed $c$ up to a null set, this is a symmetric strictly stable Lévy path of index $1/2$ stopped at $c$: reverse the increments of $B$ with a minus sign. In particular the **joint** law of path and horizon is that of such a Lévy process stopped at an independent exponential time. Positive jumps are from $A$, negative ones from $B$ in reverse. This statement does not assert independence from $B(c)$.

For a stable path as above the minimum, allowing left limits, is attained at a unique interior continuity point $u_*$. Here are details. Zero is regular for both half-lines (by symmetry, scaling and the zero-one law at zero), excluding a minimum at the start, and by reversal at the end. No value immediately after a jump gives the minimum, by the strong Markov property at the successive jumps larger in absolute value than $1/n$, for all $n$; reversal on the fixed horizon likewise excludes the pre-jump value. Two separated minimizing locations can be enclosed in disjoint rational subintervals separated by a positive gap. The two infima cannot coincide, since the intervening increment has a continuous law independent of the two within-interval increments. These arguments apply conditionally on the horizon. In particular both subordinators are continuous at the corresponding levels $u_*,v_*=c-u_*$.

At every split level $u$, the first possible total time to have $X_s\ge u$ and $Y_t\ge c-u$ is
$$
 F(u)=A(u-)+B((c-u)-)=B(c)+\min\{Z(u-),Z(u)\}.                         \tag{1}
$$
At endpoints use the single available value. If $X_s+Y_t\ge c$ with one term negative, the other already exceeds $c$ and the total time is at least $F(0)$ or $F(c)$. Otherwise some split is feasible. Thus $T=\min F=s_*+t_*$ with $s_*=A(u_*),\ t_*=B(v_*)$, and $X_{s_*}=u_*,Y_{t_*}=v_*$. At time $T$ no other pair can reach $c$ by (1) and uniqueness; in particular $m(T)<c$. Values $M(h)>c$ occur arbitrarily soon after $T$: keep $t_*$ fixed and take first hits by $X$ of levels decreasing to $u_*$ from above, using continuity of $A$ at $u_*$.

### 2. The two processes rising from the minimum

Read the path outwards, with the value at the minimum subtracted, on the right by $Z(u_*+w)-Z(u_*)$ and on the left by $Z((u_*-w)-)-Z(u_*)$. Stop at their respective end lengths. Denote the resulting paths by $Z^+,Z^-$. We need the following precise local fact: for every fixed $b>0$, the joint subprobability law up to $b$ on the event that **both lengths exceed $b$** is absolutely continuous with respect to two independent copies of the symmetric stable process conditioned to stay positive, started at zero, restricted to $[0,b]$. We use no assertion of independence given a fixed split or given the two Brownian paths.

Indeed, for the independent exponential horizon the two stopped outward paths are independent and identically distributed by Lévy splitting and time reversal [2, proof of Theorem 4, first paragraph, applied with signs reversed]. Equivalently one can approximate on mesh $1/n$: the last index is geometric, and cutting at the unique minimum gives two paths with positive partial sums, with independent product weights since the geometric factor separates by the two lengths and the increments are symmetric. This splitting is under the joint exponential-horizon law.

For the marginal statement, realize $Z$ as the restriction of an ordinary stable process at the independent killing time. On survival of the right piece for $b$, it agrees to time $b$ with the initial segment of an excursion above the running minimum. Indeed the minimizing value is attained continuously and not attained again even at a left limit. No excursion of lifetime greater than $b$ can have its initial segment in a set null under the corresponding Itô excursion measure $\mathbf n$ restricted to those lifetimes, by the excursion point process. By Chaumont–Doney [3, (3.8)] this restricted measure on the initial segment satisfies
$$
 \mathbf n(H;\ b<\zeta)
    =k\,\mathbb E^\uparrow_0[{\bf1}_H/h_0(V_b)],\qquad h_0(x)=x^{1/4},        \tag{2}
$$
with a normalization constant $k>0$, where $V$ denotes the conditioned process. This proves the marginal assertion and hence the joint one. Here [3, §2, (3.1)–(3.2), Theorem 2] gives the excursion convention, the Doob transform on the positive half-line and the Feller entrance from zero; [4, §3.2] gives the stable harmonic function, since the index is $1/2$ and the positivity parameter is $1/2$. The underlying stable process oscillates, with both half-lines regular, so this is a conservative transform with $V_b>0$ almost surely. Its scaling is $(V_{rw}/r^2)_{w\ge0}\overset{d}=V$ from zero, by the homogeneous Doob transform and the Feller entrance.

We record two consequences. First, $V$ is of finite variation and pure jump on bounded intervals, even from zero. This follows from (2), which gives equivalence since the density is strictly positive and finite. Indeed the unconditioned stable paths are of finite variation and pure jump, and on an excursion the running minimum is constant up to the return. The excursion point process therefore gives the same path property $\mathbf n$-almost everywhere before the return (a positive-measure bad set would occur with positive probability, using any finite positive local-time interval; the oscillating process has unbounded local time at the minimum). Second, from $x>0$, $1/h_0(V_w)$ is a nonnegative supermartingale by the Doob transform. Hence
$$
 \mathbb P^\uparrow_x\left(\inf_{w\ge0}V_w\le y\right)\le (y/x)^{1/4},
                    \qquad 0<y<x,                                         \tag{3}
$$
by the maximal inequality, first on finite rational grids and then by approximation and right continuity. Thus $\inf_{w\ge b}V_w>0$ almost surely for every fixed $b>0$.

### 3. Synchronized jumps on infinitely many scales

For the moment take two independent full copies of $V$. For a path $v$ let $E_r(v)$ be the following requirements, writing $d=r^2$:

1. There is a positive jump in level-time $(r,2r)$ of size in $(4d,5d)$, and on $[0,2r]$ the sum of absolute sizes of all other jumps is less than $d/8$.
2. $\inf_{w\ge2r}v(w)>2d$.

The probability of $E_1(V)$ is strictly positive. Indeed, for small deterministic $\eta>0$ the total variation up to $\eta$ is less than $1/32$ with positive probability, and $x=V_\eta>0$. From each such $x$, under the original unconditioned stable law on $[\eta,2]$ there is positive probability of one positive jump of size in $(4,5)$ at a time in $(1,2)$ and total remaining variation less than $\min(x/2,1/32)$. To see this, split off all jumps above a small absolute threshold and prescribe exactly that one jump for the finite Poisson process; the independent sum of absolute smaller jumps has expectation tending to zero with the threshold. This event stays positive, so has positive probability also by the Doob transform. From the resulting value greater than $4$ at time $2$, (3) gives positive probability for the second requirement.

For $r_n=2^{-n}$ the probability that **both** independent paths satisfy $E_{r_n}$ is thus a fixed positive number by scaling. The limsup has at least that probability. In fact it has probability one. By (3), for each fixed $b>0$ we may replace the infinite tail in requirement 2 by $[2r_n,b]$ for all sufficiently large $n$, almost surely, without changing this limsup. It belongs modulo null sets to the germ at zero of the pair process. This germ is trivial by the Feller zero-one law. Explicitly, the pair has a Feller semigroup by independence and tensor approximation. If an event belongs modulo null sets to every initial sigma field at times $b\downarrow0$, condition any bounded product of continuous compactly supported tests at fixed strictly positive times on those sigma fields. By the Markov property, strong continuity of the Feller semigroup and right continuity at the deterministic starting point, these conditional expectations converge to the unconditional expectation. The event is therefore independent of all such cylinder tests and hence of itself. No independence across scales was used.

Transfer the probability-one assertion with the truncated tails to $Z^+,Z^-$ by Section 2 for each positive rational $b$ smaller than the two lengths. Away from the minimum, on the remaining compact pieces of $Z$, the gap above its minimum is strictly positive even allowing left limits, by uniqueness and compactness of the completed graph of a càdlàg path. Thus almost surely there are infinitely many common scales meeting both requirements on the actual two finite pieces, with requirement 2 extending to their ends. We can ignore jumps exactly at $2r_n$ in either piece: there are none almost surely at any of these deterministic distances within the pieces, by local absolute continuity and the Doob transform away from zero. In particular (1) gives
$$
 F(u)>T+2d\qquad\text{if } |u-u_*|\ge2r.                                  \tag{4}
$$

### 4. Putting the Brownian excursion shapes back

At such a scale the large jump on the right is an $A$ jump at a level in $(u_*+r,u_*+2r)$; the large jump on the left is a $B$ jump at a level in $(v_*+r,v_*+2r)$. The corresponding excursion starts are respectively within $d/8$ after $s_*$ and $t_*$, since the positive jumps before the large one sum to less than $d/8$. The negative jumps on the opposite pieces also give
$$
 A((u_*-2r)-)>s_*-d/8,\qquad B((v_*-2r)-)>t_*-d/8 .                         \tag{5}
$$
Here take scales small enough for both levels to be positive. These statements use the original pure-jump subordinators, the no-coincidence property and the reversal of signs on the left.

Given $c,A,B$, all selected jumps are fixed. On distinct dyadic scales they are different, since their size bands are disjoint. For each selected pair require both normalized excursions to have depth greater than $2$ throughout $[1/16,1/3]$. This has the same strictly positive probability for each pair, independently over these scales, by the excursion marking in Section 1. Positivity follows for example from the representation as the norm of three independent Brownian bridges and full support of a real bridge on continuous paths with zero endpoints. Thus almost surely infinitely many scales pass this further test. The use of marks is under the original independent-level model, **not** after conditioning on an actual Brownian endpoint increment.

On each passing scale
$$
 X_{s_*+w}<u_*-2r,\qquad Y_{t_*+w}<v_*-2r
                \qquad(d/2\le w\le9d/8).                                \tag{6}
$$
Indeed these offsets, measured from the excursion starts and divided by their durations, are between $(1/2-1/8)/5$ and $(9/8)/4$, inside the prescribed interval; the unscaled depth exceeds $4r$.

Suppose $s+t=T+d$ and $X_s+Y_t\ge c$. Neither term can be negative, by the endpoint cases of (4). Choose any feasible split $u$ as in (1). By (4) it must be within $2r$ of $u_*$, so $X_s\ge u_*-2r$ and $Y_t\ge v_*-2r$. By (5), $s-s_*,t-t_*>-d/8$; they sum to $d$, so at least one is in $[d/2,9d/8]$, contradicting (6). Compactness gives $M(T+d)<c$.

This proves the two-motion assertion with the independent exponential level, hence for Lebesgue-almost every positive level by its strictly positive density. Its part up to any deterministic $H>0$, required only on $\{T<H\}$, depends just on the two motions up to $H$ and the level. In particular this part remains true under any joint law absolutely continuous with respect to the product of the two Brownian path laws on $[0,H]$ and Lebesgue measure on the positive levels.

### 5. Localizing at the longest span without leaving other pairs

Almost surely $0<L<1$ by Brownian returns near zero and $W_1\ne W_0$, and the compact equality set attains $L$. We verify that there is almost surely a **unique** attaining pair. If two different pairs attain $L$, their four times are distinct: a shared end and start would give a longer span. Enclose the four times separately in disjoint nondegenerate closed rational intervals with positive gaps, using relative interiors in $[0,1]$. Write the intervals for one pair as $I,J$ in time order, the others as $I',J'$. Let $D$ be the largest equality lag from $I'$ to $J'$ (a fixed negative sentinel if none). On the putative event $D=L$.

Choose a deterministic piecewise linear function $f$ starting at zero equal to one on $J$ and zero on the other three intervals. Split off a scalar Gaussian coordinate:
$$
 W=W^0+\xi f,\qquad \xi=\frac{\int_0^1 f'(s)\,dW_s}{\int_0^1 |f'(s)|^2 ds}.
$$
By covariance $\xi$ is independent of $W^0$ and has a density. Given $W^0$, $D$ is fixed. On the event, the continuous difference $W_t-W_s$ has no zero on $\{s\in I,t\in J:t-s>D\}$, a nonempty convex set since the second endpoint is in the relative interior and the pair can be extended on at least one side ($L<1$). Thus it has a single strict sign there. The zero at the attaining pair is approached from this set. It follows that $-\xi$ is either the infimum or supremum of $W^0_t-W^0_s$ over this fixed set. This conditional event has probability zero. Countably many choices of intervals prove uniqueness.

For each rational $0\le p<q\le1$ and rational $H>0$ with $2H<q-p$, use
$$
 X_s=W_{p+s}-W_p,\quad Y_t=W_q-W_{q-t},\quad C=W_q-W_p
                         \qquad(0\le s,t\le H).
$$
The motions are independent, and given them $C$ has a normal density of variance $q-p-2H>0$ by the independent middle increment. Apply Section 4 on $C>0$ and to the simultaneously negated paths and level on $C<0$. Almost surely these conclusions hold for every such rational choice; levels zero can be excluded. In that window for $0\le h\le H$, all pairs of lag $q-p-h$ lying in $[p,q]$ are represented by $(p+s,q-t)$ with $s+t=h$. In the chosen sign convention equality is possible precisely when $m(h)\le |C|\le M(h)$.

Now choose $p,q$ around the unique attaining pair $(s_0,t_0)$, containing it in the relative interior, so close to its endpoints that $h_*=q-p-L$ is positive and less than some rational $H<(q-p)/2$. Such choices exist even at a window endpoint, since $0<L<1$. There can be no window equality for $h<h_*$, and at $h_*$ there is one. Since $M(0)=0<|C|$ and $M$ is continuous, its first hit of $|C|$ is exactly at $h_*$. By the two-motion assertion $m(h_*)<|C|$, and arbitrarily near $h_*$ from above there are strict hits $m(h)<|C|<M(h)$ and strict misses $M(h)<|C|$, both persistent on open intervals.

Finally, equality pairs not both in the relative interior of $[p,q]$ form a compact set omitting the unique maximizing pair. If nonempty their maximum lag is strictly less than $L$. Hence none can fill the window misses sufficiently near $L$. The strict hits and misses converge to $L$ from below and yield alternating open intervals in $S$ and its complement, proving the theorem.

### References

[1] S. N. Evans, J. Pitman and W. Tang, *The spans in Brownian motion*, Ann. Inst. H. Poincaré Probab. Statist. **53** (2017), 1108–1135. [Journal DOI](https://doi.org/10.1214/16-AIHP749). [Preprint pp. 12–13](https://arxiv.org/pdf/1506.02021#page=12). Their support argument just before 3.8 gives positive probability of at least $k$ interval components separately for each fixed $k$.

[2] J. Ivanovs, *Zooming in on a Lévy process at its supremum*, [proof of Theorem 4](https://arxiv.org/pdf/1610.04471#page=12), citing the classical exponential-time splitting. We use the splitting, not convergence in distribution as a substitute for an almost sure assertion.

[3] L. Chaumont and R. A. Doney, *On Lévy processes conditioned to stay positive*, [§§2–3, Theorem 2 and equation (3.8)](https://arxiv.org/pdf/math/0502012#page=9).

[4] M. E. Caballero and L. Chaumont, *Conditioned stable Lévy processes and the Lamperti representation*, [§3.2](https://arxiv.org/pdf/math/0603613#page=14).

[5] For the standard excursion facts see D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, Chapters VI and XII (Lévy reflection identity and Itô excursion theory), and P. Biane, *The Riemann zeta function and probability theory*, [equation (36) and p. 25](https://www.dam.brown.edu/people/menon/publications/notes/biane.pdf#page=25) for disintegration by duration. We use ordinary Poisson marking, not an independence assertion conditional on a globally chosen longest pair.

## Part II: Local boundary dimension and the rank exponent of Brownian span gaps

**Theorem.** Let $W$ be standard real Brownian motion on $[0,1]$, and put
$$
 S=\{t-s:0\le s\le t\le1,\ W_s=W_t\},\qquad
 U_+={\rm int}(S),\quad U_-=[0,1]\setminus S,\quad K=\partial S
$$
in relative topology. For an open interval $J$ meeting $K$, let $N_\pm(J,\epsilon)$ count the components of $U_\pm$ of length greater than $\epsilon$ with closure contained in $J$. Almost surely, simultaneously for every such $J$,
$$
 \dim_H(K\cap J)=\underline{\dim}_{B}(K\cap J)=\overline{\dim}_{B}(K\cap J)=1/2,
 \qquad
 \lim_{\epsilon\downarrow0}\frac{\log N_\pm(J,\epsilon)}
                                  {\log(1/\epsilon)}=1/2.                     \tag{1}
$$
In particular the relative boundary is almost surely a nonempty Cantor set. For the ranked lengths of the complementary intervals in Evans–Pitman–Tang [1], Open Problem 3.10(3), and separately for the ranked lengths of the nondegenerate components of $S$,
$$
                             \lambda_j=j^{-2+o(1)}\quad\text{almost surely}.
$$
This is an exponent, not a leading constant or a full joint distribution.

### 1. Global upper bounds

Almost surely some neighborhood of lag zero belongs to $S$. Indeed, on each block of length $2a$ the event that the path stays strictly above its starting value throughout the second half has probability $1/4$ by reflection ($\mathbb P(G>|G'|)$ for independent standard normals). On that event every $h\in(0,a]$ has a positive increment: take consecutive steps of size $h$ up to a multiple in $[a,2a]$. The analogous negative event in another block gives the opposite sign and hence a zero for each such lag by continuity. The failure probability is at most $2(3/4)^{\lfloor 1/(2a)\rfloor}$ by independence across blocks. Let $a\downarrow0$. Also $1\notin S$ almost surely, so $K$ is nonempty and lies inside $(0,1)$.

At a boundary lag at least one of the extreme values of $W_{s+h}-W_s$, $0\le s\le1-h$, is zero. The extrema are continuous in $h$ and their moduli of continuity are bounded by twice the modulus of $W$: for lag $h'$ replace a start $s$ by $\min(s,1-h')$. At fixed $h\ge a>0$ each extremum has density bounded by $1/(a\sqrt{2\pi})$, by splitting $W$ into a Brownian bridge plus the independent linear path $tW_1$.

Fix $0<\alpha<1/2$. At dyadic mesh $\epsilon\downarrow0$ the Brownian modulus at $\epsilon$ is eventually at most $\epsilon^\alpha$ almost surely, by Hölder continuity of every order below $1/2$. Thus each cell touching $K\cap[a,1]$ has a right endpoint where an extremum lies within $2\epsilon^\alpha$ of zero. The expected number of cells passing this endpoint test is $O_a(\epsilon^{\alpha-1})$. Markov's inequality and Borel–Cantelli give an eventual bound $\epsilon^{\alpha-1-\rho}$ for every fixed $\rho>0$. Take countable limits in $a,\alpha,\rho$ and use the neighborhood of zero to obtain $\overline{\dim}_B K\le1/2$. The left endpoints of components of either fixed sign of length greater than $\epsilon$ are more than $\epsilon$ apart and lie in $K$ except possibly at zero. This proves the upper bounds in (1).

### 2. An estimate for a random level of a two-motion maximum

For independent standard Brownian motions $P,Q$ on $[0,0.4]$ write
$$
 H(z)=\max_{u+v=z}(P_u+Q_v),\quad 0\le z\le0.4,\quad u,v\ge0,\qquad
 I=[0.32,0.38].
$$
We establish the following almost sure assertions for Lebesgue-almost every level $q$. There is a finite measure $\mu_q$ carried by $\{z\in I:H(z)=q\}$, with $\int\mu_q(I)dq=|I|$, having finite $\beta$-energy for all $0<\beta<1/2$:
$$
 \iint |z-z'|^{-\beta}\mu_q(dz)\mu_q(dz')<\infty.                           \tag{2}
$$
A deterministic $c_0>0$ can be chosen so that for $\mu_q$-almost every $z$, for each rational $\gamma>0$, either sign $\sigma\in\{-1,1\}$ and every sufficiently large integer $n$, **there exists** an integer $k$ with
$$
 n\le k\le(1+\gamma)n,\qquad
        \sigma(H(z-2^{-k})-q)>c_0\,2^{-k/2}.                                \tag{3}
$$
The measure may be zero for many levels. Positive mass, rather than a level selected in advance, will be enforced below.

We now give the estimates and their strengthening; the supporting proofs are in the appendix. For fixed $z$, set $A_u=Q_{z-u}-Q_z$, $B=(P+A)/\sqrt2$, $D=(P-A)/\sqrt2$ on $[0,z]$. These last two processes are independent Brownian motions. Put $R_u=\max B-B_u$, the maximum over $[0,z]$. For $0<d<z$,
$$
 \sqrt2(H(z-d)-H(z))=\max_{0\le u\le z-d}(D_u-D_{u+d}-R_u-R_{u+d}).
                                                                            \tag{4}
$$
By Appendix, Section 2, applied conditionally on $B$ to this maximum,
$$
 \mathbb P(|H(z)-H(z')|<t)
 \le C t\, |z-z'|^{-1/2}\sqrt{\log(e/|z-z'|)},\quad z\ne z'\in I.              \tag{5}
$$
In brief, for a maximum of finitely many unit-variance affine Gaussian functions, arbitrary intercepts, its probability in an interval is bounded by the interval length times the expected largest absolute centered term. For the smooth log-sum-exp approximation $f$ at inverse temperature tending to infinity, integrate by parts against a Gaussian vector $G$:
$$
 \mathbb E[\psi(f)|\nabla f|^2]=
 \mathbb E[\Phi(f)(G\cdot\nabla f-\Delta f)],\qquad
 \Phi(x)=\int_{-\infty}^x\psi(y)dy,\quad \psi\ge0.
$$
The Laplacian is nonnegative, the gradient is a convex combination of the slopes and has norm tending to one almost surely after duplicate slopes are removed. Smooth test approximation gives the bound. Use dense finite grids in (4), dividing by $\sqrt d$; the expected supremum of the absolute centered terms is $O(\sqrt{\log(e/d)})$ by a reflection bound over $O(1/d)$ intervals of length $2d$. This proves (5).

For $\epsilon>0$ let
$$
 \mu_{q,\epsilon}(dz)=(2\epsilon)^{-1}{\bf1}_{\{|H(z)-q|<\epsilon\}}
                                {\bf1}_I(z)\,dz .
$$
Equation (5) gives a uniform bound on the expectation of the integral over $q$ of the $\beta$-energy of $\mu_{q,\epsilon}$. Indeed the overlap of the two averaging kernels integrated over $q$ is at most $(2\epsilon)^{-1}{\bf1}_{\{|H(z)-H(z')|<2\epsilon\}}$; the resulting singularity is integrable for $\beta<1/2$. This also bounds the expected integrated square of the masses. As in the appendix, Fatou and weak $L^2$ compactness along $\epsilon=1/j$ imply an almost sure $L^2$ density for the image of Lebesgue measure on $I$ under $H$. The image weighted by any bounded continuous test of $z$ is then absolutely continuous too. By Lebesgue differentiation for countably many uniformly dense tests including one, $\mu_{q,1/j}$ converges weakly for almost every $q$ to a finite measure $\mu_q$. It disintegrates Lebesgue measure on $I$: $\int\mu_q(dz)dq={\bf1}_I(z)dz$, and is carried by $H=q$ by continuity. Lower semicontinuity of energy and Fatou yield (2), first for countably many $\beta\uparrow1/2$.

To prove (3), first use a fixed deterministic $z\in I$ with $q=H(z)$. Conditionally on the maximizing time of $B$, the two parts of $R$ read outwards are independent Brownian meanders on their respective lengths by Denisov's theorem. By Imhof's identity each is absolutely continuous with respect to a three-dimensional Bessel process from zero on that interval [2]. The centered $D$ increments read outwards are independent Brownian motions independent of those parts. As in Appendix, Section 3, first work on the full real line with $D$ a two-sided Brownian motion and $R$ the norms of two independent three-dimensional Brownian motions on the two sides, independent of $D$ and based at zero.

For some fixed $c_0>0$, each of the following full-line events has positive probability:
$$
 D_0-D_1-R_0-R_1>\sqrt2 c_0,\qquad
 \sup_{t\in\mathbb R}(D_t-D_{t+1}-R_t-R_{t+1})<-\sqrt2 c_0 .
$$
For the second, $b_j=\min_{t\in[j,j+1]}(R_t+R_{t+1})$ is positive for each integer $j$ and eventually at least $|j|^{1/10}$ in the tails. This follows from non-return to zero, the summable bound $O(|j|^{-3/2+3/10})$ for integer-time norms below $2|j|^{1/10}$ and summable Gaussian tails for unit increments. Given $R$, require the oscillation of $D$ on each $[j,j+1]$ to be below $\min(b_{j-1},b_j)/3$. The independent requirements have positive probabilities with summable failure probabilities. They bound the supremum by $-\inf_j b_j/3<0$. Thus some deterministic margin works; the first event follows directly by independence.

Dyadic scaling $Z(t)\mapsto\sqrt2 Z(t/2)$ on all the underlying Brownian half-lines is mixing: cross-covariances of finite evaluations with their scaled iterates tend to zero, and Gaussian cylinder convergence extends by $L^2$ approximation. By the ergodic theorem occurrences of each event have an asymptotic frequency equal to its positive probability. Hence every sufficiently late integer block $[n,(1+\gamma)n]$ contains an occurrence of each, by subtracting the two prefix counts. Restrict now to the fixed two-sided finite window at the maximum. Under scaling by $d=2^{-k}$ the first test point fits eventually since the maximizing time is interior almost surely; the second test holds throughout the window. By (4) this implies (3), which is a property of the restricted paths, so it transfers by the stated absolute continuity. This uses full frequencies before restriction, not just infinite occurrence. Fubini gives the assertion for almost every $z$ almost surely, and the disintegration gives (3).

For clarity the property of a continuous function $F$ on $[0,0.4]$ needed below is measurable: its measures $(j/2){\bf1}_{\{|F|<1/j\}}{\bf1}_I dz$ must have a weak limit of strictly positive finite mass, satisfying (2) for a sequence of exponents increasing to $1/2$ and (3) with $H-q$ replaced by $F$, almost everywhere for that limiting measure. These are countable tests and integrals of Borel functions. Call this property $\mathcal P$.

### 3. Placing this geometry at first contact

We recall the stable-clock construction from Part I. For independent half-line Brownian motions $X,Y$ and an independent exponential level $c$ of mean one put
$$
 M(h)=\max_{s+t=h}(X_s+Y_t),\quad m(h)=\min_{s+t=h}(X_s+Y_t),\quad
 T=\inf\{h:M(h)\ge c\},\qquad s,t\ge0.
$$
Write $A(u),B(v)$ for the two right-continuous inverse running maxima. By Part I, Sections 1–3 and the start of Section 4, $M(T)=c>m(T)$ and the contact occurs at $s_*,t_*$ with $s_*+t_*=T$ and $X_{s_*}=u_*,Y_{t_*}=v_*$, where $u_*+v_*=c$. Given $c,A,B$ these numbers are fixed. There are infinitely many dyadic scales $r\downarrow0$, selected using just $c,A,B$, satisfying the following facts with $d=r^2$:

* The first possible time $A(u-)+B((c-u)-)$ for split level $u\in[0,c]$ exceeds $T+2d$ if $|u-u_*|\ge2r$. This includes both endpoints for all sufficiently small such scales.
* $A((u_*-2r)-)>s_*-d/8$ and $B((v_*-2r)-)>t_*-d/8$.
* Each of $X,Y$ has a selected excursion below its running maximum. For $X$ the start time, duration and maximum level have the form $s_*+a d,\ \tau d,\ u_*+\kappa r$, respectively, with $0\le a\le1/8,\ 4\le\tau\le5,\ 1\le\kappa\le2$. Use $t_*,v_*$ and possibly different parameters in the same ranges for $Y$. Given the clocks and level, the normalized excursion shapes are independent standard Brownian excursions, also independent across these scales because the duration bands are disjoint.

These are the clock conditions (4)–(5) of Part I with its synchronized large jumps, **before** imposing any test on the shapes. The exponential variable is only for applying that construction; no conditioning on a selected interval of the final sample path has occurred.

Use scaled paths
$$
 x(w)=\frac{X_{s_*+wd}-u_*}{r},\qquad
 y(w)=\frac{Y_{t_*+wd}-v_*}{r},\qquad 0.2\le w\le1.2 .
$$
The whole displayed window lies in the respective selected excursions. We claim that, uniformly in the clock parameters, the following requirements have conditional probability bounded below by a strictly positive constant:

1. Both paths stay in $[-4,0.5]$, and are strictly below $-2$ throughout $[0.6,1.2]$.
2. The function

   $$
    F(z)=\max_{u+v=z}\big(x(0.6-u)+y(0.6-v)\big),\quad
    u,v\ge0,\quad 0\le z\le0.4                                                \tag{6}
   $$
   has property $\mathcal P$ of Section 2.


**Uniform domination on the interior.** For one path the depth $\kappa-x(w)$ is a three-dimensional Bessel bridge from zero to zero of duration $\tau$, observed at times $w-a$. On the strip in requirement 1 its path law dominates a fixed positive multiple of Lebesgue measure at $w=0.2$ followed by standard Brownian motion, restricted to the strip. Indeed let $l=0.2-a$, $b=\tau+a-1.2$, $p=\kappa-x(0.2)$, $q=\kappa-x(1.2)$. Relative to that Lebesgue/Brownian measure on paths staying below $\kappa$, the density is
$$
 \sqrt{2/\pi}\,\tau^{3/2}pq\,(lb)^{-3/2}
                     \exp(-p^2/(2l)-q^2/(2b)).                              \tag{7}
$$
To see this, take the norm of a three-dimensional Brownian bridge. Before pinning the endpoint, the norm at time $l$ has density $\sqrt{2/\pi}p^2 l^{-3/2}\exp(-p^2/(2l))$. The radial transition density from $p$ to $q$ is $q/p$ times the one-dimensional Brownian kernel killed at zero (by integrating the three-dimensional Gaussian on spheres); these ratios telescope. The final bridge weight is $(\tau/b)^{3/2}\exp(-q^2/(2b))$. This gives (7), since reflection in $\kappa$ preserves the Brownian reference measure. All four variables $l,b,p,q$ are bounded above and away from zero uniformly on the strip. The reference measure can equally be read from Lebesgue measure at $0.6$ with independent Brownian motions to the left and right, by symmetry of the Gaussian kernel.

**Positive reference probability.** Restrict the two values at $0.6$ independently to uniforms on $[-2.34,-2.26]$ and require both forward motions from there to have absolute increments below $0.1$ throughout. On the backward side use independent Brownian motions $P_u=x(0.6-u)-x(0.6)$ and $Q_v=y(0.6-v)-y(0.6)$. Require both to be within $0.01$ uniformly of the continuous function rising linearly from zero to $2.3$ by time $0.15$ and constant thereafter. The forward and backward restrictions have positive probability by Brownian support, and give requirement 1. In this backward tube, $4.58\le H(z)\le4.62$ throughout $I$, using $u=v=z/2$ for the lower bound. For almost every pair of backward paths in the tube, the levels with $\mu_q(I)>0$ and (2)–(3) have positive Lebesgue measure in $[4.58,4.62]$, since $\int\mu_q(I)dq=|I|$. The independent level $q=-x(0.6)-y(0.6)$ has a density strictly positive throughout that interval. Thus $F=H-q$ has $\mathcal P$ with positive probability together with the other tests. Equation (7) proves the uniform claim.

Given $c,A,B$ these tests involve independent pairs of marks at distinct selected scales. The uniform lower bound therefore gives infinitely many successes almost surely. On any sufficiently small successful scale, for $z\in I$ and $h=T+(1.2-z)d$,
$$
                   {\rm sign}(M(h)-c)={\rm sign}\,F(z).                     \tag{8}
$$
Indeed, if $s+t=h$ and $X_s+Y_t\ge c$, neither term is negative by the endpoint split bounds. A feasible split satisfying $X_s\ge u,\ Y_t\ge c-u$ must lie within $2r$ of $u_*$. The two scaled values are thus at least $-2$, and the offsets $w_X=(s-s_*)/d,\ w_Y=(t-t_*)/d$ are both greater than $-1/8$. They sum to $1.2-z\in[0.82,0.88]$, so each is less than $1.2$. By requirement 1 neither can be at least $0.6$, and hence neither can be less than $0.2$. The only candidates reaching the level are in the double window $[0.2,0.6]^2$. There the substitution $u=0.6-w_X,\ v=0.6-w_Y$ gives exactly the maximum $F(z)$ after centering and scaling. Compactness handles the case of a strictly negative maximum. This proves (8). By continuity $m(h)<c$ throughout these sufficiently small windows.

### 4. What the level measure forces

Suppose that on a copy of $I$ in the lag axis, by a nonsingular affine map $\phi$, membership of the closed set $S$ is equivalent to $F(z)\ge0$, with $\mathcal P$ and with $F$ Hölder of all orders $\alpha<1/2$. This Hölder property holds in Section 3 because the paths are Brownian on the original time axis and changes of lag move the optimizing pair by at most the lag change in each coordinate. Let the copy lie inside $J$.

Write $\mu$ for the positive limiting measure. By (3), $\mu$-almost every $z$ is mapped into the boundary, since $F(z)=0$ and both strict signs occur arbitrarily close. For fixed $0<\beta<1/2$ the potential $\int|z-z'|^{-\beta}\mu(dz')$ is finite $\mu$-almost everywhere by (2). Fix also rational $\gamma>0$. Select a set $E$ of positive $\mu$-mass on which the potential is bounded by some $C$, (3) holds for both signs for all $n$ beyond a common index, the distance to the ends of $I$ is bounded below, $F=0$ and the image lies in the boundary. This follows by countable exhaustion; finite energy excludes atoms. Hence any interval of length $\rho$ meeting $E$ has $\mu$-mass at most $C\rho^\beta$ by taking the potential at one such point. The mass distribution bound proves $\dim_H(K\cap J)\ge\beta$.

For every sufficiently large $n$ and each $z\in E$, (3) gives a point of each strict sign within $2^{-n}$ to the left of $z$. Fix $0<\alpha<1/2$. By the Hölder bound and the quantitative margin in (3), the component of that sign contains an interval of length strictly greater than
$$
                       c_1\,2^{-(1+\gamma)n/(2\alpha)}
$$
in the $z$ coordinate, with $c_1>0$ independent of $z,n$. Indeed take a sufficiently small constant times $2^{-k/(2\alpha)}$ as radius. The strict positive points map into $U_+$, the negative ones into $U_-$. For either sign, all $z\in E$ served by the same **global** component of $U_\pm$ are within an interval of length $2^{-n}$: the endpoint of that component on the side toward $\phi(z)$ lies between the serving point and $\phi(z)$, since $\phi(z)$ is a boundary point. This uses the same side for all $z$ because the affine orientation is fixed. Consequently at least $(\mu(E)/C)2^{n\beta}$ distinct components of each sign occur, of length greater than the indicated bound times $|\phi'|$. At most two components per sign meeting the interior of $J$ can fail to have closure contained in $J$. Interpolating between consecutive geometric scales by monotonicity gives a lower count exponent at least $2\alpha\beta/(1+\gamma)$. Let $\alpha,\beta\uparrow1/2$ and $\gamma\downarrow0$. In particular (1) holds in any $J$ containing such an affine copy, using Section 1 and the general comparison between Hausdorff and box dimensions.

For the use of Section 3 with dependent levels, note precisely what is local. For any deterministic horizon $H_0>0$, on $T<H_0$ the unique contact pair at $T$ and the conclusions that $m(h)<c$, (8) holds, and the window function $F$ in (6) has $\mathcal P$ on infinitely many dyadic scales with $T+1.2d<H_0$, depend only on $c$ and the two paths up to $H_0$. The contact pair is recovered by optimizing at $T$ (uniqueness from Part I, Section 1); one may take the first maximizer as a measurable choice. All window functions and sign comparisons are then measurable; e.g. equality of the positive and negative open sets for two continuous functions on $I$ can be tested by containment of compact intervals with endpoints from a countable dense set including the endpoints of $I$. No unobserved clock condition enters these conclusions. Since the exponential density is strictly positive, these almost sure statements persist under every joint law absolutely continuous with respect to the two independent Brownian path laws times Lebesgue measure on the positive levels.

### 5. Localizing on both sides of every missing interval

For each rational $a\in(0,1)\setminus S$ consider the largest span below $a$ and, if one exists, the smallest span above $a$. Denote either extremum by $l$. It belongs to $(0,1)$ by Section 1. We first verify uniqueness of the attaining pair. Two distinct attaining pairs of the same positive lag have distinct starts and distinct ends. They could share a start with the other end. Choose the pair with the **later end**, so its end is unshared. Place all distinct times in separate closed rational intervals with positive gaps and using relative interiors in $[0,1]$; a shared time has a single interval. Write $I_1,I_2$ for the intervals of the chosen pair, $I'_1,I'_2$ for the other pair. Let $D$ be the corresponding extremum of equality lags between $I'_1,I'_2$ subject to the same cut ($\le a$ or $\ge a$, respectively), using a sentinel if none. On the tie event $D=l$.

Choose a deterministic piecewise linear $f$ with $f(0)=0$, equal to one on $I_2$ and zero on the remaining intervals. In the decomposition
$$
 W=W^0+\xi f,\qquad
 \xi=\frac{\int_0^1 f'(t)\,dW_t}{\int_0^1 |f'(t)|^2dt}
$$
the normal coordinate $\xi$ has a density and is independent of $W^0$ by covariance. Given $W^0$, $D$ is fixed. On a tie, the continuous difference $W_t-W_s$ has no zero on the convex region of pairs in $I_1\times I_2$ whose lag is strictly between $D$ and $a$. This region is nonempty and approaches the attaining pair because its lag can be increased or decreased as appropriate, using $0<l<1$ and relative interiors. It has one strict sign there. Thus $-\xi$ must be the infimum or supremum of $W^0_t-W^0_s$ on that fixed region, a conditional null event. Countably many interval choices prove uniqueness.

**Largest lag below the cut.** Let $(s_0,t_0)$ attain $l$. Choose rational $p,q$ enclosing the pair in the relative interior of $[p,q]$ with $l<q-p<a$, so close that a rational $H_0$ satisfies $0<q-p-l<H_0<(q-p)/2$. On $[0,H_0]$ use
$$
 X_u=W_{p+u}-W_p,\qquad Y_v=W_q-W_{q-v},\qquad C=W_q-W_p .
$$
These are independent motions with a level $C$ having conditional normal density of variance $q-p-2H_0>0$ given the motions. Here and below use simultaneous negation of $X,Y,C$ if $C<0$ and ignore the null event $C=0$ for the countably many fixed windows. By Section 4 the local conclusions hold simultaneously for every such rational triple. For $0\le h\le H_0$, pairs in $[p,q]$ of lag $q-p-h$ are precisely $(p+u,q-v)$ with $u+v=h$. Equality means $X_u+Y_v=C$. The first contact of $M$ with this positive level occurs at $T=q-p-l$: a hit at a smaller $h$ would give a larger lag below the cut. Equality pairs with lag $\le a$ outside the relative interior of this square form a compact set missing the unique extremizer. Thus sufficiently near $l$ none can fill a missing lag. For small successful scales, $m(h)<C$ and (8) give exactly the equivalence in Section 4 with $\phi(z)=q-p-T-(1.2-z)d$.

**Smallest lag above the cut.** First $s_0>0$ and $t_0<1$ almost surely in this case. Indeed, choose rational $s_0<p<q<t_0$ with $q-p>a$, and write
$$
 X_u=W_{p-u}-W_p,\quad 0\le u\le p,\qquad
 Y_v=W_q-W_{q+v},\quad 0\le v\le1-q,\qquad C=W_q-W_p .
$$
Now the motions and level are mutually independent, with a normal level of positive variance. Use the same sign convention. The pair corresponds to $u_0=p-s_0,\ v_0=t_0-q$. If $u_0=p$, the endpoint of this fixed-length Brownian motion is almost surely not a maximum or minimum, simultaneously for all rational windows. Some $u'<u_0$ has $X_{u'}>X_{u_0}$ after the sign convention. The segment from $(0,0)$ to $(u',v_0)$ then crosses level $C$ at smaller total time, giving a lag strictly between $a$ and $l$, impossible. The argument for $v_0=1-q$ is identical.

Consequently choose $p,q$ still inside the pair, with $q-p>a$, so close to its endpoints that $0<l-(q-p)<H_0<\min(p,1-q)$ for some rational $H_0$. Use the same reversed motions on $[0,H_0]$. For $h\le H_0$, pairs in $[p-H_0,p]\times[q,q+H_0]$ with lag $q-p+h$ correspond precisely to $u+v=h$. The first contact is at $T=l-(q-p)$. This rectangle contains the attaining pair in its interior. Equality pairs of lag $\ge a$ outside its interior are again compact and miss the unique extremizer. The same reasoning now gives the equivalence with $\phi(z)=q-p+T+(1.2-z)d$.

In both directions the copies occur arbitrarily close to $l$, so every neighborhood of each such endpoint satisfies the lower bounds. These endpoints are dense in $K$: every open interval meeting $K$ contains a point of $K$ and a nearby rational point of the complement, with one of the two cut extrema between them, possibly the boundary point itself. This proves (1) on a single probability-one event. The boundary is compact with no isolated points by the local dimension conclusion, and contains no interval by the upper bound, hence is a Cantor set. Taking $J$ containing $[0,1]$ and inverting the monotone counting functions proves the stated rank exponents. Nondegenerate closed components of $S$ and components of its relative interior have the same lengths.

### References

[1] S. N. Evans, J. Pitman and W. Tang, *The spans in Brownian motion*, Ann. Inst. H. Poincaré Probab. Statist. **53** (2017), 1108–1135. [Journal DOI](https://doi.org/10.1214/16-AIHP749). [Preprint, Open Problem 3.10](https://arxiv.org/pdf/1506.02021#page=13).

[2] É. Aïdékon, J. Berestycki, É. Brunet and Z. Shi, *Branching Brownian motion seen from its tip*, Probab. Theory Relat. Fields **157** (2013), 405–451, [Facts 7.1–7.2](https://www.stats.ox.ac.uk/~berestyc/Articles/BBMfromtip.pdf#page=29), for Denisov's and Imhof's identities.

## Part III: A random leading term for ranked Brownian span gaps

For real standard Brownian motion $W$ on $[0,1]$ put
$$
 G_\sigma(h)=\max_{0\le s\le1-h}[-\sigma(W_{s+h}-W_s)],\qquad \sigma=\pm1,
 \qquad S=\{h\in[0,1]:G_+(h)\ge0,\ G_-(h)\ge0\}.
$$
Thus $S$ is the span set. Use relative topology. Let $\lambda_j$ be the ranked lengths of the complementary components, $\theta_j$ those of the nondegenerate components of $S$, in decreasing order. Define
$$
 L=\lim_{\eta\downarrow0}\frac1{2\eta}
     \sum_{\sigma=\pm1}\int_0^1{\bf1}_{\{|G_\sigma(h)|<\eta\}}\,dh .            \tag{1}
$$

**Theorem.** The limit in (1) exists almost surely, $0<L<\infty$ almost surely, and its law is nondegenerate. There are explicit deterministic constants $\kappa_\pm\in(0,\infty)$ given by (2) such that
$$
 \begin{aligned}
 \epsilon^{-1/2}\sum_j\min(\lambda_j,\epsilon)&\longrightarrow\kappa_+L,
 &\qquad \epsilon^{-1/2}\sum_j\min(\theta_j,\epsilon)&\longrightarrow\kappa_-L,\\
 j^2\lambda_j&\longrightarrow(\kappa_+ L/2)^2,
 & j^2\theta_j&\longrightarrow(\kappa_- L/2)^2
 \end{aligned}
$$
in probability. In particular $\lambda_j/\theta_j$ tends in probability to $(\kappa_+/\kappa_-)^2$. No independence between the two ranked sequences is assumed.

### 1. A microscopic maximum

Let $D$ be two-sided standard Brownian motion from zero, and $R$ consist of the norms of two independent three-dimensional Brownian motions from zero on the two half-lines, independent of $D$. Define
$$
 J(v)=2^{-1/2}\sup_{t\in\mathbb R}(D_t-D_{t+v}-R_t-R_{t+v}),\quad 0\le v\le1,
 \qquad Z_\tau=\sup_{0\le v\le1}\tau J(v),\quad
 \kappa_\tau=\mathbb E Z_\tau,\qquad \tau=\pm1.                              \tag{2}
$$
The supremum in $J$ can almost surely be restricted to some finite random compact interval simultaneously for these $v$. Indeed $m_j=\inf_{t\in[j,j+1]}R_t$ is eventually at least $|j|^{1/10}$ by the Gaussian small ball bound at integer times, summable Gaussian tails for unit increments and Borel–Cantelli. The oscillations $V_j$ of $D$ on $[j,j+2]$ are eventually less than $|j|^{1/10}/2$. Thus $J$ is continuous. It satisfies $J(0)=0$. The $Z_\tau$ have all finite moments: for $\tau=-1$ use the candidate $t=0$ to bound by compact-window suprema; for $\tau=+1$ use
$$
 \mathbb P(m_j\le y)\le C(1+y)^3(1+|j|)^{-3/2},\quad y\ge0.
$$
This follows by conditioning on the increments of the underlying three-dimensional motion over that unit interval, starting at the endpoint nearer zero. Independence of $V_j$ and $m_j$ gives $\sum_j\mathbb E[V_j^p{\bf1}_{\{m_j\le V_j\}}]<\infty$ for $p>0$, bounding the positive supremum's moment. Both constants are positive by the strict margin events at $v=1$ in Part II, Section 2.

Let $X,Y$ be independent standard Brownian motions on $[0,Q]$, $Q>0$, and write
$$
 M(h)=\max_{s+t=h}(X_s+Y_t),\qquad
 R^\tau_\epsilon(h)=\sup_{0\le v\le1}
      \tau\big(M(h-\epsilon v)-M(h)\big)/\sqrt\epsilon,\qquad s,t\ge0 .
$$
Work on a deterministic compact interval $I=[a,b]\subset(0,Q)$ with $\epsilon<a/2$. Then for every fixed $h\in I$,
$$
 R^\tau_\epsilon(h)\ \longrightarrow\ Z_\tau\quad\text{in mixing law},\qquad
 \sup_{h\in I,\ 0<\epsilon<a/2}\mathbb E|R^\tau_\epsilon(h)|^p<\infty
 \quad(p>0).                                                               \tag{3}
$$
Mixing law means that the expectation of any bounded continuous test of the displayed variable against any fixed bounded measurable weight on the original paths tends to the product of the limiting expectations.

To see this use Part II, Section 2, formula (4) and its meander decomposition, simultaneously for $d=\epsilon v$. If $u$ is the maximizing time of the rotated Brownian motion there, the centered difference process in the formula is two-sided Brownian motion about $u$. The two deficits from the maximum have the conditional laws of independent meanders of lengths $u,h-u$. By Denisov and Imhof [2], compared with the independent three-dimensional Bessel half-paths of those lengths, the product density has bounded second moment independent of the lengths (on unit time the single density is $\sqrt{\pi/2}/R_1$). Under the Bessel reference law the scaled maximum is given by (2) on the rescaled processes with the restrictions
$$
                   -u/\epsilon\le t,\qquad t+v\le(h-u)/\epsilon.
$$
Use full reference half-lines and then restrict. For each fixed interior $u$ these bounds can be dropped with probability tending to one by the compact restriction above and scaling. Uniform moments on the restricted windows follow by bounding the positive supremum by its full-line version; for the negative one, either $t=0$ or $t=-v$ is available for every $v$ since $h\ge2\epsilon$, and compact-window suprema suffice. Cauchy–Schwarz transfers the bounds to the meanders.

On the full reference model the scaling $B(t)\mapsto B(\epsilon t)/\sqrt\epsilon$ of all Brownian half-lines is mixing as $\epsilon\downarrow0$, by Gaussian cross-covariances and bounded cylinder approximation as in Part II. Thus the restricted statistic has the asserted mixing limit for fixed $u$. Integrable density weights transfer it by truncation; one can include any bounded weight of the original paths by conditioning on the rotated paths and $u$. Finally integrate in $u$, which is almost surely interior. This proves (3).

### 2. Separation at two deterministic times

For $h\ne k$ in $I$, the two variables in (3) converge jointly in mixing law to **independent** copies. We prove the separation needed for this.

The maximizing pairs for $M(h),M(k)$ are unique and have strictly positive coordinates almost surely, by the one-time rotation in Part II. Almost surely they share neither the $X$ nor the $Y$ coordinate. For a common $X$ coordinate, restrict the start parameter $s$ to a rational interval in $(0,\min(h,k))$ of length less than $|h-k|$. After subtracting their respective initial values, the two functions $X_s+Y_{h-s},X_s+Y_{k-s}$ form a Brownian pair with covariance per unit time
$$
 \begin{pmatrix}2&1\\1&2\end{pmatrix}
$$
since the reversed $Y$ intervals are disjoint. Such a pair almost surely has no simultaneous interior maximum. The $Y$ coordinate case follows by exchange.

Here are details of that last planar fact. After whitening the pair, the region of simultaneous nonpositive increments is a wedge of angle $2\pi/3$ (the two unit inward normals have inner product $1/2$). For a fixed positive duration $b_0$ the probability of staying in this wedge from a point within $C r$ of its vertex is $O(r^{(4/3)(19/20)})$ as $r\downarrow0$. Indeed, widen it symmetrically to angle $3\pi/4$. The positive harmonic function $|z|^{4/3}\sin(4\arg(z)/3)$ in that wedge, with angle measured from one edge, is bounded below by a positive constant times $R^{4/3}$ on the original wedge at radius $R=r^{1/20}$. Stopping at exit from the widened wedge or at that radius bounds the probability of reaching this arc while staying in the original wedge by $C'(r/R)^{4/3}$. Staying inside the disk for time $b_0$ has probability at most $C'\exp(-c b_0/R^2)$ by independent increments on subintervals of length $R^2$.

On a mesh of size $\Delta$, almost surely the component oscillations inside every cell are eventually at most $r=\Delta^{9/20}$ by Hölder continuity. A simultaneous maximum at distance at least $2b_0$ from the outer endpoints forces the increments read outwards from the two ends of its cell, for duration $b_0$, each to stay coordinatewise below $r$. These are independent processes on disjoint time intervals. Each is tested in a translated wedge as above, so a union bound over cells costs
$$
             O(\Delta^{-1}r^{2(4/3)(19/20)})=o(1).
$$
This uses the unconditional probabilities of the two tests, without conditioning on the modulus bound. Taking countably many interior buffers and rational intervals proves the claim.

Now localize each maximizing pair strictly inside windows of the following form: for lag $h$ choose nonnegative rational anchors $p,q$ with $l=h-p-q>0$, using $X$ on $[p,p+l]$, $Y$ on $[q,q+l]$. By choosing anchors just below the individual coordinates, the two windows for $h,k$ are disjoint in each of the two underlying motions. By uniqueness and compactness, for all sufficiently small changes of lag downwards, the maximum still lies in the chosen windows. The local maximum at $h-d$ is $X_p+Y_q$ plus the two-increment maximum at $l-d$. Thus the two local statistics are formed from independent restrictions. The argument for (3) applies also at the terminal time $l$ of such a restriction, since it uses no future observations. Independent restrictions give joint mixing against all original weights by conditioning on the restrictions and approximating by sums of product tests. Use a countable partition by the first admissible choice of anchors, include its indicators as weights, and truncate the partition before passing to the limit. The resulting joint limit is the independent product as claimed.

### 3. An averaged local-time limit

On $I$ let $\ell_c(dh)$ be the occupation density measure of $M$ at level $c$, normalized as the weak limit of $(2r)^{-1}{\bf1}_{\{|M(h)-c|<r\}}dh$ as $r\downarrow0$. As shown in Part II, Section 2 (the same proof on any compact $I\subset(0,Q)$), this exists almost surely for Lebesgue-almost all $c$, by the small-ball estimate
$$
 \mathbb P(|M(h)-M(k)|<t)\le C_Q t |h-k|^{-1/2}
                  \sqrt{\log(eQ/|h-k|)},                                   \tag{4}
$$
the $L^2$ occupation argument and Lebesgue differentiation. Differentiation gives the full limit in $r$, not just along the particular sequence used to construct the density. For a random level $C$ having a bounded conditional density given the two motions, we claim the weak convergence of measures in probability
$$
 \frac1{\sqrt\epsilon}{\bf1}_{\{0<\tau(C-M(h))\le
                  \sqrt\epsilon R^\tau_\epsilon(h)\}}\,dh
                  \ \longrightarrow\ \kappa_\tau\ell_C(dh)
 \quad\text{on }I.                                                         \tag{5}
$$
We give the proof because mixing at two fixed distinct times alone would not justify a local-time assertion.

Fix $K>0$ and set $\rho=\sqrt\epsilon$. Use kernels
$$
 a(u,r)={\bf1}_{\{0<\tau u\le r\wedge K\}},\qquad
 b(u,r)=\tfrac12{\bf1}_{\{|u|<1\}}.
$$
For $A=a$ or $b$, abbreviate
$$
 A_h(c)=\rho^{-1}A((c-M(h))/\rho,R^\tau_\epsilon(h)),\qquad
 m_a=\mathbb E[Z_\tau\wedge K],\quad m_b=1 .
$$
For any bounded continuous $f$ on $I$,
$$
 \mathbb E\int_{\mathbb R}
    \left(\int_I f(h)\,[a_h(c)-m_a b_h(c)]\,dh\right)^2dc \ \longrightarrow\ 0.
                                                                            \tag{6}
$$

Indeed the expectation of $\int A_h(c)B_k(c)\,dc$ for any two kernels is bounded by a constant depending on $K$ times
$$
 \rho^{-1}\mathbb P(|M(h)-M(k)|\le 2(K+1)\rho).
$$
By (4) this is dominated by an integrable function on $I^2$, uniformly in $\epsilon$ for fixed $K$. For each $h\ne k$ we show that its actual limit factors as $m_A m_B$ times the same quantity independent of the kernel choices. Split off a common Gaussian slope:
$$
 \xi=(X_Q+Y_Q)/(2Q),\qquad X=X^0+\xi e,\quad Y=Y^0+\xi e,\qquad e(t)=t.
$$
By covariance $\xi$ is independent of the residual pair and has bounded continuous density $g$. Given the residual pair and slope $x$, $M(h)=M^0(h)+hx$, and the statistic $R^\tau_\epsilon(h;x)$ changes from its zero-slope value by at most $\rho |x|$. Make the change of variables
$$
 u=(c-M^0(h)-hx)/\rho,\quad v=(c-M^0(k)-kx)/\rho,\qquad
 x=x_0+\rho(v-u)/(h-k),\quad x_0=(M^0(k)-M^0(h))/(h-k).
$$
The Jacobian cancels the two factors $\rho^{-1}$ leaving, after averaging over residual paths,
$$
 \frac1{|h-k|}\mathbb E\int\!\!\int
   g(x) A(u,R^\tau_\epsilon(h;x))B(v,R^\tau_\epsilon(k;x))\,du\,dv .
$$
Here the integration is over a fixed bounded square. For fixed distinct $h,k$ replace $g(x)$ by $g(x_0)$ and the statistics by their zero-slope versions with an $o(1)$ error. Indeed $\rho\sup |x|\to0$ almost surely over the square; each changing indicator can differ only within a strip of this vanishing width about its zero-slope cutoff. Bounded convergence suffices. The zero-slope statistics have the same joint mixing limit as the original ones by (3), Section 2 and the bound $\rho|\xi|$. Integrating first in $u,v$ gives continuous bounded tests of these statistics, hence the limit is
$$
                      \frac{\mathbb E g(x_0)}{|h-k|}\,m_A m_B .
$$
The prefactor cancels on expansion of (6); the integrable majorant is the one from (4), not a bare $1/|h-k|$. This proves (6).

The bounded conditional density transfers (6) to convergence in probability at $c=C$. The box term converges to the specified local-time integral by differentiation. The expected error in testing the left side of (5) with $f$ instead of its truncated version is at most a constant times $\|f\|_\infty\int_I\mathbb E[(R^\tau_\epsilon(h)-K)_+]dh$, uniformly small as $K\to\infty$ by (3). Since $m_a\to\kappa_\tau$, (5) follows, using a countable dense family of tests including one for weak convergence in probability.

### 4. From local windows to all lags

We first work on compact subintervals of $(0,1)$. For fixed lag $h$ and any pair $(s,s+h)$ take rational $p,q$ with the pair in the relative interior of $[p,q]$ and $0<q-p-h<H_0<(q-p)/2$ for a rational $H_0$. Use a finite cover of the starts at this lag by such windows. It still covers for all lags in a sufficiently small neighborhood, by compactness and relative interiors, with all $z=q-p-h$ bounded inside $(0,H_0)$. Thus a compact lag interval can be partitioned into finitely many deterministic closed subintervals (sharing endpoints) on each of which one list of windows suffices, valid also on a neighborhood. Work on one such subinterval $I'$.

Write $G_{j,\sigma}$ for the maximum defining $G_\sigma$ restricted to pairs in the $j$th window. There it is $M_j(z)-C_j$, with $z=q-p-h$ and
$$
 X_u=\sigma(W_{p+u}-W_p),\quad Y_v=\sigma(W_q-W_{q-v}),\quad
 C_j=\sigma(W_q-W_p),\qquad u,v\le H_0.
$$
The independent motions give $M_j$; the independent middle increment gives the bounded conditional density of $C_j$. We have $G_\sigma=\max_j G_{j,\sigma}$. Each local strip measure $(2\eta)^{-1}{\bf1}_{\{|G_{j,\sigma}(h)|<\eta\}}dh$ converges weakly almost surely to a finite measure $L_{j,\sigma}$ by Section 3. For any real continuous $g$ of the lag let
$$
 T^\tau_\epsilon(g)(dh)=\epsilon^{-1/2}
 {\bf1}_{\{\tau g(h)<0\le\max_{0\le d\le\epsilon}\tau g(h+d)\}}\,dh .
$$
Because increasing lag decreases $z$, (5) says
$$
                 T^\tau_\epsilon(G_{j,\sigma})
                 \ \longrightarrow\ \kappa_\tau L_{j,\sigma}                 \tag{7}
$$
weakly in probability on $I'$.

**Negligible ties.** Almost surely all the $L_{j,\sigma}$ give zero mass to lags at which a global extreme of either sign has multiple maximizing pairs. To prove it, at any fixed $h\in(0,1)$ uniqueness holds almost surely. Two distinct maximizing pairs could be enclosed in small deterministic start intervals with corresponding end intervals translated by $h$, with the later end interval disjoint from the other end interval and both starts. Split off a continuous normal coordinate multiplying a piecewise linear function equal to one on the later end interval and zero on the other three intervals, as in Part II, Section 5. Given the residual path the two maxima would have to agree after adding this coordinate to just one. Countably many choices of start intervals suffice.

Now write $W=B+\zeta e$ with $B$ a Brownian bridge independent of the standard normal $\zeta$. Multiple maximization is a property only of $B$ since the slope adds the same value to all increments at that lag. Thus almost surely the set of tied lags for $B$ has Lebesgue measure zero by Fubini (measurability follows by testing separated maximizers on compact sets). Given $B$, the conditional expectation of the local strip measure is bounded by $dh/(h\sqrt{2\pi})$, since the shift is $-\sigma h\zeta$. Fatou on a countable dense family of nonnegative continuous tests gives the same domination of the conditional expectation of $L_{j,\sigma}$. This proves the claim, and also shows there is no mass at the deterministic partition points.

**Patching.** For each $\sigma$, the global strip measure on $I'$ is bounded above by the sum of the corresponding local strip measures. Any weak subsequential limit is supported on $\{G_\sigma=0\}$, is dominated by $\sum_j L_{j,\sigma}$, and therefore charges no ties. At each zero with unique maximizing pair, some window contains that pair in its relative interior. By compactness, all nearby maximizers remain in this window and $G_\sigma=G_{j,\sigma}$ locally. Thus any subsequential limit agrees there with $L_{j,\sigma}$. These facts determine the limit uniquely (use a countable open subcover), and bounded masses give weak compactness. Denote it by $L_\sigma(dh)$.

For both $\tau$,
$$
       T^\tau_\epsilon(G_\sigma)\le\sum_j T^\tau_\epsilon(G_{j,\sigma}).
$$
For $\tau=+1$ all local functions start negative and some reaches zero; for $\tau=-1$ some starts positive and all become nonpositive together. The same patching argument now gives $T^\tau_\epsilon(G_\sigma)\to\kappa_\tau L_\sigma$ weakly in probability. More explicitly, from any deterministic sequence $\epsilon\downarrow0$ extract a subsequence along which all the local convergences (7) hold almost surely. The domination, vanishing away from the zero set and equality on compactly supported tests inside neighborhoods of unique maximizers identify every subsequential weak limit there. This proves convergence in probability by the subsequence criterion. Deterministic partition points have no limiting mass, so the pieces combine.

**Endpoints and positivity.** There is no singular term at lag zero in (1). On each block of length $2a$ the path stays more than $\sqrt a$ above its starting value throughout the second half with a fixed positive probability by scaling and Brownian support. For every $h\in[a/2,a]$, a multiple $mh\in[a,2a]$ with $m\le2$ then gives some increment greater than $\sqrt a/2$. Use disjoint blocks, separately for both signs, and sum the exponentially small failure probabilities over dyadic $a\downarrow0$. Almost surely $G_\sigma(h)\ge\sqrt h/2$ for both signs at all sufficiently small positive lags. Thus the contribution near zero to a strip integral in (1) is at most $4\eta^2/(2\eta)$ per sign for a sufficiently small fixed neighborhood. Near 1 both functions are bounded away from zero since $W_1\ne0$. The crossing measures have no endpoint contribution either, taking forward windows truncated at 1; eventually there are no crossings on smaller such neighborhoods. Exhaust by countably many deterministic compact intervals inside $(0,1)$. The strip measures therefore have almost sure finite total limits as in (1), and the crossing convergences extend in probability to the full interval (for every desired probability choose a deterministic compact interval containing all positive-lag zeros with that probability, with some room on each side).

To see $L>0$, use the successful windows of Part II, Sections 3 and 5, at the longest span $l=\max S$. Recall the precise facts used. One takes $q-p>l$ close to $l$ and two inward Brownian motions from $p,q$, with level $C=|W_q-W_p|$, signing them by $\sigma={\rm sign}(W_q-W_p)$. With $T=q-p-l$, on infinitely many scales $d=r^2\downarrow0$ and $z\in[0.32,0.38]$ the function $F$ from the double excursion window has property $\mathcal P$ in Part II. In particular $(n/2){\bf1}_{\{|F(z)|<1/n\}}dz$ has a weak limit of positive mass. Put $h=l-(1.2-z)d$. At the longest span the attaining pair is unique, and all increments of lag $l$ have weak sign $\sigma$: at larger lags there is no zero, and the region of pairs with lag greater than $l$ is connected. Hence outside the chosen window the signed increments remain strictly positive, bounded away from zero for all sufficiently nearby lags, by compactness. The global $G_\sigma$ therefore coincides with the window maximum minus $C$ for all these $h$ sufficiently close to $l$ from below.

The double window maximum after subtracting $C$ is $rF(z)$, and every candidate outside that double window within the chosen two-motion model is strictly below $C$ by the exclusion proving (8) in Part II, Section 3. In particular the two-motion maximum minus $C$ has absolute value at most $r|F(z)|$, with equality if $F(z)\ge0$. This extra inequality, like the sign test (8), concerns only the finite-window paths and level, is measurable by continuity, and transfers by exactly the same absolute continuity as in Part II, Section 4. Thus if $F\ge0$, $G_\sigma(h)=rF(z)$, and if $F<0$, $rF(z)\le G_\sigma(h)<0$. Fix one sufficiently small successful scale. In (1) with $\eta=r/n$ the contribution of this interval is at least $d/r$ times the mass of the displayed approximating measure of $F$. Let $n\to\infty$. This proves strict positivity.

For nondegeneracy, condition on almost every bridge $B$. For Lebesgue-almost every real $x$, (1) exists and is positive on $B+xe$, since the independent normal slope has a strictly positive density. Moreover, on the bridge alone both extrema $G_\sigma(h;B)$ are at least $\sqrt h/4$ at sufficiently small positive lags: subtracting a finite linear slope from the motion changes each extremum by only $O(h)$. For $|x|\le R$, $R\ge1$, there is therefore a cutoff $a_R=\min(a_B,1/(64R^2))$ with $a_B>0$, such that below $a_R$ the shifted extrema are at least $\sqrt h/8$, uniformly. This part has vanishing contribution to (1) even after integration over $|x|\le R$ with $R$ fixed. Above $a_R$, integration of each strip density in $x$ costs at most $1/h$. Fatou gives
$$
     \int_{-R}^R L(B+xe)\,dx\le2\log(1/a_R)=O_B(1+\log R).
$$
This excludes any fixed strictly positive almost sure lower bound, hence excludes a deterministic value.

### 5. From crossings to ranked lengths

For positive lags,
$$
 [0,1]\setminus S=\bigcup_\sigma\{G_\sigma<0\},\qquad
 {\rm int}(S)\cap(0,1]=\bigcap_\sigma\{G_\sigma>0\}\cap(0,1]
$$
almost surely. For the second identity a zero inside the span set would be a local minimum at zero of $G_\sigma(h)/h$. Conditional on the Brownian bridge, this function differs from a fixed continuous function by the independent shift $-\sigma\zeta$. The set of local minimum values is countable by rational closed intervals, excluding this event. Also almost surely there is no $h>0$ where both $G_\sigma$ vanish: this would force all increments at that lag to vanish. To justify simultaneous exclusion, almost surely the bridge cannot have all increments constant at any positive lag $h<1$. On each sufficiently small deterministic lag interval around a fixed $h_0\in(0,1)$ choose four distinct starts in $(0,\min(h_0,1-h_0)/2)$ and take the interval narrow enough that their increments are defined. The three differences from the first increment at a fixed lag have a uniformly bounded joint density there: the four starts lie within a range shorter than the lag, so differences of successive lag increments have independent Gaussian contributions on disjoint intervals between successive starts and between successive ends. This calculation is unchanged for the bridge because common slopes cancel. At dyadic mesh $\Delta$ a simultaneous equality forces a grid test within $O(\Delta^{2/5})$ of zero by Brownian Hölder continuity (eventually the modulus at $\Delta$ is at most $\Delta^{2/5}$). A union bound gives $O(\Delta^{-1+6/5})=o(1)$. A countable cover proves the assertion, and $W_1\ne0$ takes care of lag 1.

For any relatively open set $U$ consider the length of the set of $h\in U$ whose forward window $[h,\min(1,h+\epsilon)]$ meets the complement of $U$. It equals $\sum_J\min(|J|,\epsilon)$ over the components $J$ of $U$, up to an error at most $\epsilon$ for the component containing 1. For the open complement of $S$ the normalized length is the sum over the two signs of the masses $T^+_\epsilon(G_\sigma)$: leaving one strict sign requires passing through a span. For the interior of $S$ the normalized length equals the sum of the masses $T^-_\epsilon(G_\sigma)$ for sufficiently small $\epsilon$. Indeed the two zero sets are disjoint on compact intervals away from zero, both functions are strictly positive at small positive lags, and at a zero of one function the other is strictly positive. Consequently near each zero of one sign the other remains positive and no window can meet zeros of both signs for small $\epsilon$ (the isolated lag zero is immaterial). This proves both first-line limits of the theorem.

Finally write $A(t)=\sum_j\min(l_j,t)$ for either ranked sequence, $N(t)=\#\{j:l_j>t\}$ and $B$ for the corresponding limit of $A(t)/\sqrt t$. For $0<\delta<1$,
$$
 \frac{A((1+\delta)t)-A(t)}{\delta\sqrt t}
 \le\sqrt t\,N(t)\le
 \frac{A(t)-A((1-\delta)t)}{\delta\sqrt t}.
$$
The outer terms converge in probability to $B(\sqrt{1+\delta}-1)/\delta$ and $B(1-\sqrt{1-\delta})/\delta$. Since $B$ is finite almost surely, taking $\delta\downarrow0$ yields $\sqrt t N(t)\to B/2$ in probability. Hence for every positive rational $x$, $N(x/j^2)/j\to B/(2\sqrt x)$ in probability. From any subsequence extract a further one with simultaneous almost sure convergence for all those $x$. On that subsequence the equivalence $j^2l_j>x\iff N(x/j^2)\ge j$ squeezes $j^2l_j$ between arbitrary rational bounds strictly around $(B/2)^2$, without testing equality at a random threshold. This proves the claimed convergence in probability.

### References

[1] S. N. Evans, J. Pitman and W. Tang, *The spans in Brownian motion*, Ann. Inst. H. Poincaré Probab. Statist. **53** (2017), 1108–1135. [Journal DOI](https://doi.org/10.1214/16-AIHP749). [Preprint, Open Problem 3.10](https://arxiv.org/pdf/1506.02021#page=13).

[2] É. Aïdékon, J. Berestycki, É. Brunet and Z. Shi, *Branching Brownian motion seen from its tip*, Probab. Theory Relat. Fields **157** (2013), 405–451, [Facts 7.1–7.2](https://www.stats.ox.ac.uk/~berestyc/Articles/BBMfromtip.pdf#page=29), for Denisov's and Imhof's identities.

## Appendix: Infinitely many components of a one-dimensional Brownian span set with positive probability

**Theorem.** Let $W$ be standard real Brownian motion on $[0,1]$ and
$$
 S=\{t-s:0\le s\le t\le1,\ W_s=W_t\}.
$$
With **positive probability**, both $S$ and $[0,1]\setminus S$ have infinitely many components with nonempty interior. This answers Open Problem 3.8(2) of Evans–Pitman–Tang [1] negatively. In 3.10(1) it excludes almost sure finiteness, not by itself proving almost sure infinitude. The distinction from positive probability of at least $k$ components for each fixed $k$ separately [1, preceding 3.8] is essential.

### 1. An independent level for all long lags

Fix $0<a<b<1/2$. On $[0,b]$ put $X_s=W_s$, $Y_s=W_1-W_{1-s}$, independent standard Brownian motions. For $0<h\le b$ put
$$
 M(h)=\max_{0\le s\le h}(X_s+Y_{h-s}),\qquad
 m(h)=\min_{0\le s\le h}(X_s+Y_{h-s}).
$$
These are continuous by rescaling to a fixed compact interval. Writing $C=W_1$, we have
$$
                 1-h\in S\quad\Longleftrightarrow\quad m(h)\le C\le M(h).       \tag{1}
$$
Indeed the range runs over **every** pair at that lag. Conditionally on $(X,Y)$ the law of $C$ is normal with mean $X_b+Y_b$ and variance $1-2b>0$, by the independent middle increment.

### 2. The occupation measure of $M$ on $[a,b]$ has an $L^2$ density

Fix deterministic $h$ and write $U_s=Y_{h-s}-Y_h$ for $0\le s\le h$. Then $B=(X+U)/\sqrt2$, $D=(X-U)/\sqrt2$ are independent standard Brownian motions on this interval. With $R_s=\max_{[0,h]}B-B_s$, for $0<d<h$ we have the exact identity
$$
 \sqrt2\,[M(h-d)-M(h)]
    =\max_{0\le s\le h-d}(D_s-D_{s+d}-R_s-R_{s+d}).                          \tag{2}
$$
The term $Y_h$ cancels before conditioning.

For clarity we give the Gaussian estimate. For a finite family of unit vectors $v_i$, arbitrary real $b_i$, and a standard Gaussian vector $G$ of the appropriate dimension, let $F=\max_i(v_i\cdot G+b_i)$. For any interval $J$,
$$
        \mathbb P(F\in J)\le |J|\,\mathbb E\max_i|v_i\cdot G|.
$$
Indeed let $f_\lambda=\lambda^{-1}\log\sum_i \exp(\lambda(v_i\cdot G+b_i))$. If $\psi$ is smooth nonnegative of compact support, $\phi(x)=\int_{-\infty}^x\psi(y)\,dy$, Gaussian integration by parts gives
$$
 \mathbb E[\psi(f_\lambda)|\nabla f_\lambda|^2]
  =\mathbb E[\phi(f_\lambda)(G\cdot\nabla f_\lambda-\Delta f_\lambda)]
  \le \|\psi\|_1\,\mathbb E\max_i|v_i\cdot G|.
$$
Here the Hessian is nonnegative and the gradient is a convex combination. After deleting duplicate slopes except for the largest intercept there is a unique maximizer almost surely. The gradient norm tends to one and is bounded by one. Passing to the limit and approximating intervals proves the claim. No drift bound occurs.

Apply this conditionally on $B$ to (2) divided by $\sqrt d$, first on finite grids increasing to a dense set. The centered Gaussian variables all have variance one. The bound passes to the continuous maximum by continuity, first for open intervals. For $h\le b$,
$$
 \mathbb E\sup_{0\le s\le h-d}|D_s-D_{s+d}|/\sqrt d
       \le K\sqrt{\log(e b/d)}.
$$
In fact on each interval $[jd,(j+1)d]$ the numerator is bounded by twice the maximum absolute increment from $jd$ over the next $2d$ (truncated at $h$); use the reflection bound and a union bound over at most $1+b/d$ intervals, then integrate the Gaussian tail. Thus for $a\le k<h\le b$,
$$
 \mathbb P(|M(h)-M(k)|<\epsilon)
     \le K'\epsilon\,\sqrt{\log(e b/(h-k))}/\sqrt{h-k}.                        \tag{3}
$$
Let $\mu$ be the image of Lebesgue measure on $[a,b]$ under $M$. Smoothing by the uniform density on $(-\epsilon,\epsilon)$ gives densities whose expected squared $L^2$ norms are bounded uniformly: the convolution overlap is bounded by $(2\epsilon)^{-1}\mathbf 1_{\{|M(h)-M(k)|<2\epsilon\}}$, and (3) is integrable after removing the factor $\epsilon$. Fatou along $\epsilon=1/n$ gives almost surely a subsequence bounded in $L^2$. A weak $L^2$ limit along a further subsequence represents $\mu$, by testing against continuous compactly supported functions.

### 3. Oscillation at a typical time

For each fixed $h\in(a,b)$, almost surely $m(h)<M(h)$ and $M(h-d)-M(h)$ takes both strict signs along $d=2^{-n}$ infinitely often. The first claim follows from nonconstancy of $B$. For the second, let $\theta$ be its unique maximizing time, almost surely interior. Conditionally on $\theta$, the two pieces of $R$ read outwards from $\theta$ are independent Brownian meanders of lengths $\theta,h-\theta$ by Denisov's decomposition. By Imhof's identity each law is absolutely continuous with respect to that of a three-dimensional Bessel process from zero on its prescribed interval; on unit time the density is $\sqrt{\pi/2}/R^{\rm Bes}_1$. See [2, Facts 7.1–7.2], and rescale. Since $D$ is independent, its increments read outwards from $\theta$ relative to $D_\theta$ give two independent Brownian pieces, independently of the meanders.

It therefore suffices to prove the asserted signs on every fixed window $[-l,r]$, $l,r>0$, for a two-sided Brownian motion $D$ based at zero and an independent two-sided process $R$ made of the norms of two independent three-dimensional Brownian motions from zero. We prove it on this full-path model and then **restrict** before using absolute continuity. No continuation of any finite meander as a Bessel path is postulated.

On the full line each of the following events has positive probability:
$$
 \begin{aligned}
 E_+ &: D_0-D_1>R_0+R_1,\\
 E_- &: D_t-D_{t+1}<R_t+R_{t+1}\quad\text{for every real }t .
 \end{aligned}
$$
The first follows by independence. For the second, put $c_j=\min_{j\le t\le j+1}(R_t+R_{t+1})$ for integers $j$. Almost surely all $c_j>0$ because three-dimensional Brownian motion does not revisit the origin. Also $c_j\ge |j|^{1/10}$ eventually in both tails: at integer times the probability of norm below $2|j|^{1/10}$ is $O(|j|^{-3/2+3/10})$, and unit-interval increments exceeding $|j|^{1/10}$ have summable Gaussian tails. Apply Borel–Cantelli on each half-line, or the same bounds on intervals based at negative integers. Given such an $R$, require the oscillation of $D$ on every $[j,j+1]$ to be less than $\min(c_{j-1},c_j)/3$. These independent requirements each have positive probability and their failure probabilities are summable, so the infinite product is positive. They imply $E_-$ by splitting at the intermediate integer.

The map on the underlying independent one- and three-dimensional Brownian half-lines sending every path $Z(t)$ to $\sqrt2\,Z(t/2)$ is measure preserving and mixing. Indeed the cross-covariances of fixed finite evaluations with evaluations after $n$ iterations tend to zero by the Brownian covariance formula. Joint Gaussian convergence proves mixing for bounded continuous cylinder functions, and $L^2$ approximation proves it for all events. Thus by ergodicity each event occurs at infinitely many iterates almost surely. With $d=2^{-n}$ the first gives strict positivity of the expression inside (2) at the shifted time $0$ and the second gives strict negativity throughout the line. On restriction to $[-l,r-d]$, for all sufficiently large $n$ the former test time is available and strict negativity gives a strictly negative maximum by compactness. Translating back to $\theta$ and applying the conditional absolute continuity just described proves the claim.

### 4. One level, infinitely many gaps

By Fubini, for almost every endpoint path pair, almost every $h\in(a,b)$ satisfies the claims of Section 3. Call a level $c$ good if for every integer $N$ there are $N$ increasing rational times in $(a,b)$ alternating between the two strict conditions
$$
                     m(h)<c<M(h),\qquad M(h)<c,
$$
starting with the first. This defines a jointly measurable event using only countably many tests. At each of the above typical times $h$ the level $M(h)$ is good: $m$ stays below that level nearby, and one can select arbitrarily many alternating signs approaching $h$ from the left and then perturb to rational times by continuity. Thus almost surely $\mu$ gives the good levels mass $b-a$. Section 2 implies they have positive Lebesgue measure. The conditional law in Section 1 therefore assigns them positive probability. For the single realized level $C$ on this event, (1) and continuity give arbitrarily long alternating lists of interior points of the span and its complement. Intervening opposite points separate their components on the real line. This proves the theorem.

[1] S. N. Evans, J. Pitman and W. Tang, *The spans in Brownian motion*, Ann. Inst. H. Poincaré Probab. Statist. **53** (2017), 1108–1135. [Journal DOI](https://doi.org/10.1214/16-AIHP749). [Preprint, pp. 12–13](https://arxiv.org/pdf/1506.02021#page=12).

[2] É. Aïdékon, J. Berestycki, É. Brunet and Z. Shi, *Branching Brownian motion seen from its tip*, Probab. Theory Relat. Fields **157** (2013), 405–451. [Facts 7.1–7.2, p. 29 of the PDF](https://www.stats.ox.ac.uk/~berestyc/Articles/BBMfromtip.pdf#page=29). The decomposition and absolute continuity are classical, due to Denisov and Imhof, respectively.
