# BRAVO for Critical Finite-Buffer Renewal Queues

Felix Dongting Fei · December 17, 2026

[Proof](proof.md) · [PDF](proof.pdf) · [LaTeX](proof.tex) · [Cite](citation.bib)

## 1. Statement and model

Let interarrival intervals and service durations be two independent sequences, each i.i.d., strictly positive, of common mean $\mu_0\in(0,\infty)$, with each law having some positive exponential moment. Capacity $K$ includes the job in service. Arrivals seeing a full queue leave forever. The server never idles while work is available; it serves one job to completion at a time. Fresh service durations are independent in service-start order, as in FCFS or any nonpreemptive discipline blind to unused durations. This is the standard renewal-service-clock model. At a simultaneous arrival and completion use either fixed priority, processing both before starting another service. No nonlattice or density assumption is made.

Write $D(t)$ for completed services through time $t$. For an initially empty or equilibrium system, the two long-run rates exist, and
$$
\gamma_K=\lim_{t\to\infty}\frac{\operatorname{Var}D(t)}{E D(t)}
=\frac{c_A^2+c_S^2}{3}+O_{A,S}(K^{-1}),\qquad K\to\infty.
$$
Here $c_A^2,c_S^2$ are the squared coefficients of variation of the primitives. The limits are in the stated order, not a joint diffusion limit.

This is Conjecture 1 in [Nazarathy (2011), p. 388](https://people.smp.uq.edu.au/YoniNazarathy/pub/questa2011.pdf#page=4) under the standard interpretation above. The paper says work conserving and does not specify simultaneous-event priority; its §5, equation (6), uses a renewal service process on the busy clock. The claim here does not silently extend the model to processor sharing, preemption or sorting jobs by known future service requirements. No assertion about the existence of a limiting coefficient multiplying $1/K$ is needed.

Rescale time so the common mean is one. Denote the normalized primitives by $A,S$, their variances by $\alpha,\beta$, and put $\nu=\alpha+\beta$. If $\nu=0$, then for $K\ge2$ the system, once started, stays busy: every service interval has an arrival by its end, or a loss while full leaves a job waiting. Thus $D(t)=t+O(1)$ including the possible equilibrium phase. For $K=1$ the deterministic ties under a fixed priority give regular departures, possibly every other unit. Henceforth $\nu>0$. In all estimates $C,c>0$ may change and depend on the two fixed laws but not on $K$, unless explicitly indicated.

## 2. Regeneration and moment bounds

Begin just before an arrival to an empty system. End immediately before the next arrival preceded by a strictly positive idle interval. A zero idle gap does not end a cycle. Let $T$ be cycle duration, $N$ the number of arrival epochs in it (first included, endpoint excluded), $L$ the number rejected, $D=N-L$ the number of services started and completed, $B$ busy time, $I$ the terminal idle interval. Draw the next gap at each arrival (even a rejection), and the next service duration at each service start. Thus
$$
T=\sum_{i=1}^N A_i,\qquad B=\sum_{j=1}^D S_j,\qquad T=B+I.
$$
At each draw, whether that draw belongs to the cycle and its type are known before its value is revealed. Unused inputs are fresh at the cycle endpoint, so the cycles are i.i.d. Subsequent references to conditioning at a mark mean before this draw, retaining any residual clocks already known. Counts of marks can be handled by zero padding after the cycle. Centered fresh-mark increments with predictable weights are orthogonal in chronological order, including at ties; all associated isometries follow by first truncating the number of draws and then using the indicated finite second-moment sums.

**Service blocks.** Choose $n=O(K^2)$, $n>K+1$, so for fresh independent arrays
$$
P\left\{\sum_{i=1}^{n-K-1}A'_i>\sum_{i=1}^n S'_i\right\}\ge p>0.
$$
Indeed $n=K^2+K+2$ works for all sufficiently large $K$ by the CLT: the difference has mean $-K-1$ and variance asymptotic to $\nu K^2$. For each exceptional fixed $K$, increasing $n$ gives a probability tending to $1/2$. Take a common positive lower bound. From any service start, even if the next arrival were immediate, the displayed event would allow at most $n-K-1$ arrivals by the prospective end of $n$ consecutive services. The first future arrival uses the current residual gap, and subsequent gaps are the fresh $A'_i$. With at most $K$ jobs initially, completion of all $n$ without a positive idle gap is impossible. The event uses only fresh arrays independent of the history at that start.

Iterating, conditionally on any service being reached, the remaining service count including that service has a geometric block tail and conditional mean $\le n/p$. Summing the bound over service starts and using $D(D+1)/2=\sum_{j\le D}(D-j+1)$ gives
$$
E D^2\le C K^2 E D. \tag{1}
$$
For fixed $K$, $D$ has an exponential tail. Also $B$ has moments of every order $s\ge1$ by
$\|B\|_s\le\|S\|_s\sum_{j\ge1}P(D\ge j)^{1/s}$, using predictability. Since $P(N>l)\le P(B>l/2)+P(\sum_{i=1}^l A_i\le l/2)$ and the latter term is exponentially small (Chernoff with a negative argument), $N$ has all moments for fixed $K$. Finally $I^s\le\sum_{i\le N}A_i^s$. Thus the cycles are proper and integrable to every order needed.

Set $m=ET=EN$, so $EB=ED=m-EI$, $EL=EI$ by the fresh-draw identities. Let
$$
\delta_A=1-A,\quad\delta_S=S-1,\quad
M_A=\sum_A\delta_A=N-T,\quad M_S=\sum_S\delta_S=B-D,
$$
where the sums run over the respective marks in one cycle. We have
$$
E M_A^2=\alpha m,\quad E M_S^2=\beta ED,\quad L=I+M_A+M_S.
$$
Since $EI^j\le m EA^j$ for $j=2,4$, (1) and $T=D+M_S+I$ give
$$
ET^2\le CK^2m,\qquad EL^2+EI^2+EI^4\le Cm. \tag{2}
$$

## 3. The corrected coordinate and its two boundaries

Let $Q$ be the job count, $a$ the residual time to the next arrival, $r$ the current residual service (zero when there is none), and $J$ the indicator of a job in service. At event substeps regard a completing job as still in service with $r=0$ until its completion substep. Put
$$
X=Q-a+r-J.
$$
It is zero at both cycle endpoints, constant during busy stretches between events, and unchanged by a completion substep. During the final idle interval it goes from $-I$ to zero. At a service start, just before revealing $S$, the mark argument is $x_S=q-a$ with $q$ jobs present, and the change is $\delta_S$. At an arrival with $q$ jobs and rejection indicator $\ell$, first split off a downward step of size $\ell$, then apply the fresh jump $\delta_A$ at argument $x_A=q-\ell-J+r$. This algebraic split gives exactly the true net increment $1-\ell-A$. For an actual loss the pre-step coordinate is $K-1+r$: the server was busy, possibly with $r=0$ in an arrival-first tie.

We record elementary clock bounds. For a renewal count $N_Y(u)$ built from fresh positive gaps $Y$ of mean one, $E(1+N_Y(u))^j\le C_j(1+u)^j$ for fixed positive integer $j$. For $l>2u$ the bound $P(N_Y(u)\ge l)\le P(\sum_{i\le l}Y_i\le l/2)\le e^{-cl}$ proves this by summing tails. During a service of duration $s$ the number of arrivals processed while it is in service is dominated by $1+N_A(s)$, since only the first can use the residual gap. Likewise during an interarrival interval of length $u$ there are at most $1+N_S(u)$ completions (allowing the current residual or a tie) and at most $2+N_S(u)$ service starts. These use unused arrays conditionally independent of the revealed interval; for a bound one may continue them hypothetically after emptying. Endpoint bookkeeping only decreases these bounds with our tie rules. Charging arrivals to their active service and service starts to their current gap therefore gives
$$
E\sum_A r^2+E\sum_S a^2\le Cm, \tag{3}
$$
by summing conditional bounds $Cs^2(1+s)$ and $Cu^2(1+u)$ over predictable starts. In particular the squared mark arguments have finite expected sums for fixed $K$.

Telescoping $X^2$, the fresh-mark linear terms have expectation zero, the final idle change is $-I^2$, and each downward step contributes $-2(K-1+r)+1$. Hence
$$
E\left[I^2+(2K-3)L+2\sum_{\rm loss}r\right]
=\alpha m+\beta ED.
$$
Consequently, for $K\ge2$,
$$
EI=EL\le Cm/K. \tag{4}
$$
For the variance calculation we need the sharper weighted estimates
$$
G=\sum_{\rm loss}(1+r),\qquad
E(I^2+G)\le Cm/K,\qquad E(I^2+G)^2\le Cm. \tag{5}
$$
A bound on the residual conditional on a rare loss is neither assumed nor required.

**Convex occupation budget.** For $b\in\mathbb R$ use $g_b(x)=\sqrt{1+(x-b)^2}$. At every mark of type $j=A,S$ put
$$
u_b(x,j)=E[g_b(x+\delta_j)-g_b(x)]\ge0,\qquad U_b=\sum_{\rm marks}u_b(x,j).
$$
If the mark variance is nonzero, then
$$
u_b(x,j)\ge c_j(1+|x-b|)^{-3}.
$$
Indeed subtract the mean-zero tangent, and in the nonnegative Taylor integral restrict to $|\delta_j|\le R$ with positive truncated second moment. There $g_b''(x+t\delta_j)\ge c_R(1+|x-b|)^{-3}$ for $0\le t\le1$. The centered sum $M_b$ of the actual $g_b$ mark increments minus their predictable means satisfies $EM_b=0$ and $EM_b^2\le Cm$ by the Lipschitz constant one. Telescoping, the non-mark changes have total absolute magnitude at most $I+L$, so $|U_b+M_b|\le I+L$. Thus
$$
EU_b\le Cm/K,\qquad EU_b^2\le Cm \tag{6}
$$
by (2) and (4), uniformly in $b$.

**Idle side.** If $\alpha=0$, $I^2\le I$ suffices. Otherwise at an arrival mark let $d=q+1-\ell-J\ge0$. Before the next arrival the idle duration equals
$$
\left(A-r-\sum_{i=1}^d S'_i\right)_+,
$$
using potential future services, since the current residual plus these $d$ services is exactly what must clear without another arrival. Its conditional squared mean (expectation of its square) is at most
$$
E[A^2 e^{\theta A}]\,e^{-\theta r}(E e^{-\theta S})^d
\le C e^{-c(x_A+1)}
$$
for small $\theta>0$, because $d+r=x_A+1$. For $K\ge2$, $x_A\ge0$. The bound is dominated by $C u_0(x_A,A)$ (here the second argument denotes mark type). Only the terminal gap has positive idle duration. Summing and using (6) yields $EI^2\le Cm/K$.

**Loss side.** If $\beta=0$, $G\le2L$ suffices. Otherwise at service start $j$ with $q$ jobs and next arrival residual $a$ put $W_j=\sum(1+r)$ over losses during that service, including any arrival-first loss at its completion. Write $E_j$ for expectation given the history immediately before that service draw. For $W_j>0$ one must have
$$
S_j\ge a+\sum_{i=1}^{K-q} A'_i,
$$
since at least $K-q+1$ arrivals are needed. The conditional probability is at most $C e^{-c(a+K-q)}$ by the positive exponential moment of $S$ and the negative Laplace transform of $A$. Also $W_j\le(1+S_j)(1+N_A(S_j))$, whence $E_j W_j^2\le C$ by the clock bound. By Cauchy–Schwarz,
$$
E_j W_j\le C e^{-c(K-x_S)}\le C u_K(x_S,S).
$$
The sum $P=\sum_{j\le D}E_j W_j$ is thus at most $C U_K$ pathwise. The differences $W_j-E_j W_j$, zero padded when the service is not reached, are orthogonal: a service's losses are known before the next service is drawn, and reaching each service is predictable at its draw. Hence $E(G-P)^2\le C ED$ and $EG=EP$. With (2) and (6) this proves all of (5).

## 4. The two sampling clocks

For bounded Lipschitz $h$ on $\mathbb R$ write $\bar h=\int_0^1 h(y)\,dy$ and $V_h=E\int_0^T h(Q(t)/K)\,dt$. Constants in this section may also depend on $h$. Both clocks satisfy
$$
E\sum_A h(x_A/K)=V_h+O(m/K),\qquad
E\sum_S h(x_S/K)=V_h+O(m/K). \tag{7}
$$
To see this, first replace the arguments $x_A,x_S$ by the respective actual counts $q$ just before the event (before the artificial loss substep), at cost $O(m/K)$ by (3), since the differences are at most $2+r$ and $a$. Inside each expected sum we can then multiply the summand by the freshly drawn interval length without changing the sum in expectation, as its conditional mean is one. On an arrival gap of length $u$, $Q$ differs from this initial count by at most one plus the number of completions, with expected integrated absolute difference at most $Cu(1+u)$ conditional on the gap and its prehistory. On a service of length $s$ the same estimate $Cs(1+s)$ follows from the arrival count bound. Summing, dividing by $K$ and using the Lipschitz constant gives the claimed errors. Arrival gaps cover the cycle, services omit only idle time, of expected length $O(m/K)$ by (4).

Choose $F$ on all of $\mathbb R$ with $F''=h-\bar h$, $F'(0)=0$ and $F(0)=0$. Then $F'(1)=0$. Telescope $F(X/K)$. At each fresh mark the conditional expected change is
$$
\frac{\operatorname{Var}(\delta_j)}{2K^2}(h(x_j/K)-\bar h)
+O\big(E|\delta_j|^3/K^3\big),
$$
by the Lipschitz second derivative. For fixed $K$ the first-order terms are integrable by (3). At idle the absolute difference is at most $C I^2/K^2$ since $F'(0)=0$. At a loss the step runs from $(K-1+r)/K$ to $(K-2+r)/K$, costing at most $C(1+r)/K^2$ since $F'(1)=0$. Thus the combined non-mark error is $O(m/K^3)$ in expectation by (5). Multiplication by $2K^2$ gives
$$
\alpha E\sum_A(h(x_A/K)-\bar h)+
\beta E\sum_S(h(x_S/K)-\bar h)=O(m/K).
$$
Applying (7) to $h-\bar h$ and using $\nu>0$ proves $V_h=m\bar h+O(m/K)$ and the same for both expected mark sums of $h$.

Apply this result to the two functions $y^2$ and $(1-y)^2$ after clamping $y$ to $[0,1]$. Removing the clamp changes each value by at most $2d+d^2$ where $d$ is the distance of $x_j/K$ from $[0,1]$, at most $|x_j-q|/K$. The expected sum of these costs is $O(m/K)$ by (3). Hence
$$
E\sum_A(1-x_A/K)^2=m/3+O(m/K),\qquad
E\sum_S(x_S/K)^2=m/3+O(m/K). \tag{8}
$$

## 5. Centering at the exact throughput

Telescope $f(X)=X-X^2/(2K)$, and define
$$
Z=\sum_A(1-x_A/K)\delta_A-\sum_S(x_S/K)\delta_S,
\quad H=I^2/2+\sum_{\rm loss}(r-3/2),
\quad V=\sum_A\delta_A^2+\sum_S\delta_S^2.
$$
The final idle increase of $f$ is $I+I^2/(2K)$, and a loss step at $K-1+r$ contributes $(r-3/2)/K$. The linear service-mark part is $M_S-\sum_S(x_S/K)\delta_S$. Using $D-T=-I-M_S$, we obtain the exact identity
$$
D-T=Z+H/K-V/(2K).
$$
Write $M_V=V-\alpha N-\beta D$. Its variance is at most $Cm$ by the fourth moments and fresh-mark isometry, and $EM_V=0$. Since $N=T+M_A$ and $D=T-I-M_S$,
$$
D-T=Z-\frac{\nu}{2K}T+\frac{U}{K},\qquad
U=H-\tfrac12\big(M_V+\alpha M_A-\beta(I+M_S)\big).
$$
Equations (2), (4), (5) imply $|EU|\le Cm/K$ and $EU^2\le Cm$. Also $EZ=0$ and by (8)
$$
EZ^2=\alpha E\sum_A(1-x_A/K)^2+\beta E\sum_S(x_S/K)^2
=\nu m/3+O(m/K).
$$
Let $\rho=ED/m$. Taking expectations gives $\rho=1-\nu/(2K)+O(K^{-2})$. More importantly,
$$
D-\rho T=Z+\frac1K\left(U-\frac{EU}{m}T\right).
$$
The expression in parentheses has second moment $O(m)$ because $ET^2\le CK^2m$ and $|EU|/m\le C/K$. By Cauchy–Schwarz,
$$
E(D-\rho T)^2=\nu m/3+O(m/K). \tag{9}
$$
This centering step controls cycle-length fluctuations rather than replacing the exact throughput by an uncentered approximation.

## 6. The fixed-capacity variance rate

For completeness, take independent copies $(T_i,D_i)$ of the cycle pair. Put $Y_i=D_i-\rho T_i$ and $\tau(t)=\min\{l\ge1:\sum_{i=1}^l T_i>t\}$. Then $E\tau(t)/t\to1/m$ by the elementary renewal theorem, also immediate from the strong law and the uniform exponential lower-tail estimate for $\sum_{i=1}^l T_i$ when $l>2t/m$ (fixed $K$). By predictability of $\{\tau(t)\ge i\}$,
$$
E\sum_{i\le\tau(t)}Y_i=0,\qquad
E\left(\sum_{i\le\tau(t)}Y_i\right)^2=E\tau(t)\,E Y_1^2.
$$
The difference between $D(t)-\rho t$ and this sum is bounded in magnitude by $D_{\tau(t)}+\rho T_{\tau(t)}$. For $W_i=(D_i+\rho T_i)^2$ and $b>0$,
$$
E W_{\tau(t)}\le b+E\tau(t)\,E[W_1\mathbf 1_{\{W_1>b\}}],
$$
by summing the truncated tail bound over reached cycles. Divide by $t$, then take $b\to\infty$, to see that the error has second moment $o(t)$. Consequently $ED(t)=\rho t+o(\sqrt{t})$ and $\operatorname{Var}D(t)/t\to E Y_1^2/m$.

An initial delay to the first regeneration with finite second moments of its duration and departure count does not change these rates. Indeed, conditional on that initial segment, run the proof above with remaining horizon $(t-\mathrm{delay})_+$ and fresh cycles. The expected number of reached fresh cycles divided by $t$ has the same limit by dominated convergence using $E\tau(u)\le C_K(1+u)$. The initial error is bounded by its count plus $\rho$ times its duration. This covers an initially empty system waiting for its first renewal and an equilibrium start: the latter uses a length-biased cycle observed at a uniform location, whose duration and count have finite second moments by the fixed-$K$ moment estimates in §2.

Thus $\gamma_K=E(D-\rho T)^2/ED$. Insert (9) and $ED/m=1+O(1/K)$ to obtain $\nu/3+O(1/K)$. Undoing the time normalization leaves the dispersion ratio unchanged. $\square$

## Sources and scope

- Y. Nazarathy, [The variance of departure processes: puzzling behavior and open problems](https://people.smp.uq.edu.au/YoniNazarathy/pub/questa2011.pdf), Queueing Systems 68 (2011), 385–394. Model on p. 386, Conjecture 1 on p. 388, and renewal service clock in §5. [Earlier 2009 report](https://www.eurandom.tue.nl/reports/2009/045-report.pdf).
- D. J. Daley, Y. Nazarathy and J. Wang, [Second order properties of thinned counts in finite birth–death processes](https://link.springer.com/article/10.1007/s11134-026-09974-5), Queueing Systems 110, 17 (2026), §1, discusses the conjectured finite-buffer factor. The proof here uses no finite-state representation.

This note treats fixed primitive laws and the stated renewal-service convention. It is not a uniform estimate over changing laws or over time horizons, and makes no priority claim.
