# Uniform Fixed-Shape Fisher–Hartwig Fusion and Negative-Power Gaussian Multiplicative Chaos for the Spherical Ensemble

Felix Dongting Fei · 17 December 2026; clarification December 24, 2026

**Abstract.** For a fixed finite shape of individually integrable attractive singularities in the spherical ensemble, we prove an absolutely normalized determinant description that is uniform from arbitrarily fast fusion through microscopic separation to mesoscopic separation. Collapsing clusters have exact power and logarithmic factors governed by finitely many polynomial jets. A separate finite-$N$ estimate for close pairs gives normalized negative-power Gaussian multiplicative chaos in the missing parameter range $1\le\gamma<2$ of Keleş–Lambert.

## Results and prior scope
Use the unit sphere and its uniform probability measure $\sigma$. For points $u,v$ on it let $G(u,v)=-\log(|u-v|/2)-1/2$, where distance is the Euclidean chord. In the $N$-point spherical ensemble let $X_N(u)=\sum_{j=1}^N G(u,u_j)$, and write $m_N(\gamma)=\mathbb E e^{\gamma X_N(u)}$, independent of $u$. We denote the one-charge limit of Keleş–Lambert [2], Lemma 6.2 by $C^{\rm one}(\gamma)=\lim_N N^{-\gamma^2/8}m_N(\gamma)$ for the parameters used here, including $C^{\rm one}(0)=1$. Their [2], Theorem 1.2 gives the separated Fisher–Hartwig formula with explicit uniform error; we use it for matching, not as a new separated result. Positive even-power Ginibre calculations of Deaño–Simm [1] and circular negative-power chaos of Lambert–Najnudel [3] treat different signs or geometries. [Chafaï–García-Zelada–Xu, §§1.8–1.9](https://arxiv.org/html/2606.00330v1) give the spherical fixed-point context; their positive-exponent chaos problem uses the opposite repulsive Green sign. The attractive missing interval is Keleş–Lambert Remark 1.5.

Fix distinct $\xi_1,\ldots,\xi_k\in\mathbb C$ and $0<\gamma_i<2$ with $\sum_i\gamma_i\xi_i=0$. Put
$
 \Gamma=\sum_i\gamma_i,\quad a=\Gamma/2,\quad
 m=\lfloor a\rfloor,\quad \beta=a-m,\quad
 K=\sum_{i<j}\gamma_i\gamma_j/2.
$
The spherical insertions have chart coordinates $b_N\xi_i/\sqrt N$. Use planar area $dA/\pi$ and the radial weight
$
 w(\zeta)=e^{-|\zeta|^2}\max(1,|\zeta|^2)^{-a}.
$
Let $\mu_j$ be its squared monomial norms and $p_j(\zeta)=\zeta^j/\sqrt{\mu_j}$. The operator $T_b$ on the closed analytic span in $L^2(w\,dA/\pi)$ is defined on polynomials by the integrated sesquilinear form $\int(q_b-1)f\overline g\,w\,dA/\pi$, where
$
 q_b(\zeta)=\frac{\max(1,|\zeta|^2)^a}{\prod_i|\zeta-b\xi_i|^{\gamma_i}}.
$
The multiplier product need not be in $L^2$ at the individual poles. The local form is trace class by the evaluation estimate and local integrability; the bounded tail is Hilbert–Schmidt. Its radial signed trace $\tau_b$ is the limit of the traces with integrand restricted to disks. The determinant $D(T_b)=e^{\tau_b}\det_2(I+T_b)$ is well defined by the estimates below.

**Theorem 1.**
There is an explicit $C_a>0$, given in (6), such that with
$
 F(b)=C_a\exp\!\left(\tfrac12 b^2\sum_i\gamma_i|\xi_i|^2\right)D(T_b),
$
for every sequence $0<b_N=o(\sqrt N)$ one has
$
\mathbb E\exp\Bigl(\sum_i\gamma_iX_N(u_i)\Bigr)
      =N^{\Gamma^2/8}F(b_N)(1+o(1)).\tag{1}
$
The positive function $F$ obeys the small-$b$ law
$
F(b)\sim C(\xi)b^{-\sum_{j=0}^{m-1}(\Gamma-2j-2)}
                 [\log(1/b)]^{\mathbf1_{\{\Gamma=2m,\ m\ge1\}}},\tag{2}
$
where $C(\xi)>0$ is the explicit Gram constant of (8). As $b\to\infty$,
$
F(b)\sim b^{-K}\prod_i C^{\rm one}(\gamma_i)
       \prod_{i<j}
       \left(\frac{e^{-1/2}}{|\xi_i-\xi_j|}\right)^{\gamma_i\gamma_j/2}.\tag{3}
$


**Theorem 2.**
For every fixed $1\le\gamma<2$, the random measure
$\nu_{\gamma,N}(du)=e^{\gamma X_N(u)}m_N(\gamma)^{-1}\sigma(du)$
converges in distribution for the weak measure topology to the spherical Gaussian multiplicative chaos of parameter $\gamma/\sqrt2$, with base field covariance $G$. Together with [2], Theorem 1.4, this gives the full fixed-parameter range $-2\sqrt2<\gamma<2$ for that normalization.


The second theorem answers the close-pair obstruction identified in [2], Remark 1.5; it uses an independent finite-$N$ cap estimate rather than inferring it from a sequential limit. At $\gamma\ge2$ this negative-power normalization is not finite. Neither theorem addresses varying shapes with collapsing subclusters, individual critical charges, or other ensembles.

## Gram quotient and the absolute cap reference
In stereographic coordinates the unconditioned weight is $(1+|z|^2)^{-N-1}$ times the squared Vandermonde. Cap a single total charge of exponent $\Gamma$ at chord $2/\sqrt N$. Write $R_{N}^{\rm cap}$ for its moment. The Gram quotient in monomial coordinates gives
$
R_N^{\rm cap}=e^{-aN}\prod_{j=0}^{N-1}
                  \mathbb E[\max(B_{N,j},N^{-1})^{-a}],
 \qquad B_{N,j}\sim{\rm Beta}(j+1,N-j).\tag{4}
$
Indeed $d^2/4=|z|^2/(1+|z|^2)$ for the central chord, and the $j$-th radial law after this substitution is the indicated beta law. There is no independence assertion about individual labelled radii.

In microscopic coordinates $\zeta=\sqrt N z$, with $r=|\zeta|$, put
$
 \begin{aligned}
 w_N&=(1+r^2/N)^{-N-1+a}\max(r^2,1+r^2/N)^{-a},\\
 q_{N,b}&=\frac{\max(r^2,1+r^2/N)^a}{\prod_i|\zeta-b\xi_i|^{\gamma_i}} .
 \end{aligned}
$
The ordinary Gram determinant compressed to the first $N$ monomials for $w_N$ is $I+T_{N,b}$ for multiplication by $q_{N,b}$. The exact identity is
$
\frac{\mathbb E e^{\sum_i\gamma_iX_N(u_i)}}{R_N^{\rm cap}}
 =\prod_i(1+b^2|\xi_i|^2/N)^{N\gamma_i/2}
             \det(I+T_{N,b}).\tag{5}
$
Indeed the chord between chart positions $z,c$ is $2|z-c|/[(1+|z|^2)(1+|c|^2)]^{1/2}$. Substitution into all mean-zero $G$ factors gives the insertion prefactor, $w_N q_{N,b}$ for the common variable and the cap-normalized radial weight $w_N$; the common Vandermonde Jacobian cancels.

To evaluate (4), let $S_j\sim{\rm Gamma}(j+1,1)$, put $A_j=\mathbb E[\max(1,S_j)^{-a}]$, and for $j\ge m$ put $R_j=A_j/\mathbb E S_j^{-a}$. Then $N^{-a^2/2}R_N^{\rm cap}\to C_a$, where
$
\begin{gathered}
C_a=(2\pi)^{-m/2}e^{-\beta m-m(m-1)/2}
       C^{\rm one}(2\beta)
       \left(\prod_{i=1}^{m}\Gamma_{\!E}(i)\right)\\
 {}\times\left(\prod_{j=0}^{m-1}A_j\right)\left(\prod_{j\ge m}R_j\right).
\end{gathered}\tag{6}
$
Here $\Gamma_{\!E}$ is the Euler gamma function. For the first $m$ factors, gamma scaling gives $N^aA_j(1+o(1))$. For $j\ge m$ the uncapped beta moments are finite, and division by the reindexed uncapped moments for size $N-m$ and exponent $\beta$ gives $(N)_m(j-m)!/j!$, with $(N)_m=N(N-1)\cdots(N-m+1)$. Multiply also by the capped-to-uncapped ratio $R_{N,j}$. It tends to $R_j$ for fixed $j$, and
$
 1-R_{N,j}\le
 \mathbb P\bigl({\rm Beta}(j+1-a,N-j)<N^{-1}\bigr)
       \le \frac{C_a'}{\Gamma_{\!E}(j+2-a)} .
$
The second bound follows by integrating the beta density below $N^{-1}$, using $\Gamma_{\!E}(N+1-a)/\Gamma_{\!E}(N-j)\le C_a'N^{j+1-a}$. This ratio bound follows by extracting the integer factors and the standard fractional gamma ratio inequality, and the tail is summable. Thus the products of ratios converge. The reindexed raw one-charge moment contributes $C^{\rm one}(2\beta)N^{\beta^2/2}$; the remaining finite-size factor is
$
 e^{-mN-\beta m}(N)_m^{N-m}
                     \prod_{i=1}^m\frac{\Gamma_{\!E}(i)}{\Gamma_{\!E}(N-m+i)}.
$
Stirling's formula gives $N^{-m^2/2}(2\pi)^{-m/2}e^{-\beta m-m(m-1)/2}\prod_i\Gamma_{\!E}(i)$. Combining with $N^{am}$ yields $N^{a^2/2}$ and (6), also at integer $a=m$ with $\beta=0$; no divergent uncapped moment was used.

## Microscopic determinant and jet asymptotics
Identify the finite monomial coefficient spaces with initial coordinates of $\ell^2$, extending $T_{N,b}$ by zero. At fixed $j$ the norms for $w_N$ converge to those for $w$ by the Gaussian envelope at $r^2\le N$ and the negligible exterior tail. Lower bounds obtained by integration on larger fixed disks give locally uniform $\ell^2$ convergence of weighted evaluation vectors. Also the finite and limiting planar projection intensities $K_N,K_w$ in the $\zeta$ coordinates are bounded uniformly by $C_a$. For the finite intensity, use the stereographic chart centered at the evaluation point. On a disk of spherical radius $O(N^{-1/2})$ the base weight and the radial capped-charge multiplier each have bounded relative oscillation, the latter by the Lipschitz bound of the capped log. The holomorphic submean estimate bounds the value squared of a unit vector by $CN$ times the reciprocal weight there. The intensity is the squared evaluation norm, with no extra dimension factor. The chart Jacobian in $\zeta$ is $O(N^{-1})$ relative to the sphere. The locally uniform evaluation limit gives the bound for $K_w$.

On compacts $q_{N,b}-1$ converges locally in $L^1$ to $q_b-1$ and the corresponding rank-one kernel integrals converge in trace norm. Individual poles are integrable and are separated when $b$ stays in a compact subinterval of $(0,\infty)$. For large $r$, $q_{N,b}=q_b$; the log expansion
$
 \log q_b=-\sum_i\gamma_i\log|1-b\xi_i/\zeta|
$
has zero angular mean and no dipole because of centering. Thus $|q_b-1|=O(r^{-2})$ and its angular mean is $O(r^{-4})$ for bounded $b$, with uniform constants on compact parameter sets. For a tail disk complement the squared Hilbert–Schmidt norm of the compression is bounded by $\int |q_b-1|^2 K_N\,dA/\pi$ (drop one projection). For the signed trace integrate the angular mean against the radial intensity. The two tail errors at radius $L$ are $O(L^{-1})$ in Hilbert–Schmidt norm and $O(L^{-2})$ in trace. This proves Hilbert–Schmidt convergence plus radial trace convergence. The multiplier has a strictly positive lower bound for each $b$, by $|\zeta-b\xi_i|\le r+b\max|\xi_i|$, so the limiting regularized determinant is positive. Combining with (5) proves the fixed microscopic formula, locally uniformly away from $b=0$.

For small $b$ split the first $m$ monomials from degrees at least $m$. In the high-degree subspace the weighted intensity near zero is $O(r^{2m})$, uniformly also for $w_N$ by the larger fixed disk norm bounds. If $b\max|\xi_i|\le\eta/4$ then
$
\int_{r\le\eta} r^{2m}\prod_i|\zeta-b\xi_i|^{-\gamma_i}\,\frac{dA}{\pi}
      \le C\eta^{2m+2-\Gamma}.\tag{7}
$
Split first at $2b\max(1,\max|\xi_i|)$, rescale the inner disk using individual integrability, and compare all distances to $r$ outside it. Since $2m+2-\Gamma>0$, the small disk removes uniformly little trace in the high block. Away from zero use the earlier compact convergence and tail estimates, jointly for $N\to\infty,b_N\to0$. The high determinant tends to $Q_0=\det A_{\ge,0}>0$, where $A_{\ge,0}$ compresses $q_0=\max(1,r^2)^a/r^\Gamma$ on degrees at least $m$. There the perturbation is positive, trace class and supported on the unit disk; $q_{N,b}$ also has a common positive lower bound for bounded $b$.

For each low degree $j<m$ let $\delta_j=\Gamma-2j-2$. For the strict indices $\delta_j>0$, normalize the rows and columns by $b^{\delta_j/2}$. The limiting strict Gram matrix is
$
 L_{jk}=\frac{1}{\sqrt{\mu_j\mu_k}}
  \int_{\mathbb C}\zeta^j\overline{\zeta}^{\,k}
    \prod_i|\zeta-\xi_i|^{-\gamma_i}\,\frac{dA}{\pi}.
$
It is finite since $j+k+2<\Gamma$, and positive definite. To see the convergence jointly, rescale $\zeta=b_N w$; the factor $(1+b_N^2|w|^2/N)^{-N-1+a}\le1$ for large $N$, and the complex moment is absolutely integrable. In the exceptional last marginal index when $\Gamma=2m>0$, normalize by $(\log(1/b))^{-1/2}$ instead. The marginal diagonal has leading term $2\log(1/b)/\mu_{m-1}$: on the annulus $2b\max(1,\max|\xi_i|)<r<1$ the restoring weights contribute $r^{-2}$ with relative error $O(b/r)+O(r^2)$. Outside the annulus the integral is bounded, uniformly for finite $N$ since the exterior radial weight is at most $(1+r^2/N_0)^{-N_0/2}$ for $N\ge N_0\ge2a$. The strict–marginal entries tend to zero after normalization; their rescaled mixed moment without the logarithmic factor is integrable. Denote by $L_*$ the strict Gram matrix with the decoupled marginal entry $2/\mu_{m-1}$ appended when present.

Each normalized low vector has bounded norm under the restored weight and vanishing mass outside every fixed small disk. High unit vectors have uniformly bounded total restored norm and uniformly little mass inside such a disk by (7). Cauchy–Schwarz separately inside and outside the disk shows the normalized low–high block tends to zero in norm. The positive high inverse is uniformly bounded, so the normalized low Schur complement tends to $L_*$. Finite Gram factorization into the high determinant and the low Schur determinant passes to the limiting regularized determinant by the local trace-norm and tail convergence already proved, and by bounded positive high inverses. Undoing the low row and column factors gives (2) with
$
C(\xi)=C_a Q_0\det L_* .\tag{8}
$
For $m=0$ there is no low factor. The argument with $w_N$ proves the same equivalent for every actual $b_N\to0$, not just the sequential limit.

## Uniform comparison through growing microscopic separations
It remains to pass from fixed $b$ to $b_N\to\infty$. The needed quantitative comparison is
$
\log\!\left(
   \frac{N^{-a^2/2}\mathbb E e^{\sum_i\gamma_i X_N(u_i)}}{F(b)}
 \right)=o(1)
 \quad\text{uniformly for }1\le b\le(\log N)^{12}.\tag{9}
$
Here $u_i$ uses spacing $b$ at size $N$. Fix $L\ge10$, $L\ge2b\max_i|\xi_i|$, and $L^4=o(N)$. The centered harmonic expansion above now gives $|q_b-1|\le Cb^2/r^2$ and angular average $O(b^4/r^4)$ on $r\ge L$. The projection intensities give tail Hilbert–Schmidt and signed trace bounds $Cb^2/L$ and $Cb^4/L^2$, respectively. The full Hilbert–Schmidt norms are $O(1+b^2)$: on $r\le Cb$, local trace norm is bounded by the integral of $|q-1|$ against bounded intensity, and under $\zeta=bw$ the latter is $O(1+b^2)$ by individual integrability of the poles on a fixed disk about the $\xi_i$. Outside use the tail bound at $L=Cb$. The pointwise cap bound gives $I+T_{N,b},I+T_b\ge cb^{-\Gamma}I$, also after identity extension on unused coordinates.

We provide the uniform local comparison in coefficient space. Choose $J=\lceil C_1L^2\rceil$, $M=C_2(J+a+1)$, for large fixed $C_1,C_2$. Uniformly for $r^2\le M$, $w_N/w=1+O_a(M^2/N)$, by Taylor expansion and the cap ratio (which differs from one by $O(1/N)$ everywhere). For $j\le J$ the contribution of $r^2>M$ is exponentially small relative to its full moment. On $M\le r^2\le N$, the bound $w_N\le C_a e^{-r^2/2}(r^2)^{-a}$ suffices: integrate $t^{j-a}e^{-t/2}$ and use $e^{-t/2}\le e^{-M/4}e^{-t/4}$. The lower comparison, except for finitely many small $j$ with fixed positive lower bounds, is $c_a\Gamma_{\!E}(j+1-a)$, by truncating that gamma integral through $M$ and using the local relative weight comparison. Choosing $C_2$ large absorbs the factor $4^{j+1-a}$ in the exterior integral. For $r^2\ge N$ put $r^2=Nx$; the uncapped bound uses
$(1+x)^{-N-1+a}\le2^{-N/2}(1+x)^{-N/2-1+a}$. With $j\le J=o(\sqrt N)$, the remainder is at most $C_a 2^{-N/2}N^{j+1}$, negligible uniformly. Thus the relative moment error for $j\le J$ is $O_a(M^2/N+e^{-cJ})$.

For higher indices bound the norms below by integrating inside radius $2L$, on which both weights are at least $c_a(1+4L^2)^{-a}e^{-CL^2}$. The resulting geometric powers $(r/(2L))^{2j}$ bound the weighted evaluation tails for $r\le L$ by $O(e^{-cL^2})$ in squared norm when $C_1$ is large. The weighted evaluation vectors therefore differ in norm there by $O(M^2/N+e^{-c'L^2})$. Replace one vector at a time in each rank-one kernel. Since $q_{N,b}/q_b=1+O(1/N)$ and $\int_{r\le L}(1+q_{N,b}+q_b)\,dA/\pi\le CL^2$, the local trace-norm and trace errors are at most
$
 O(L^6/N+L^2e^{-c'L^2}).
$

For self-adjoint Hilbert–Schmidt operators $A,B$ with $I+A,I+B\ge hI>0$, differentiating $\log\det_2(I+A_t)$ along $A_t=(1-t)A+tB$ gives $-\operatorname{Tr}(A_t(I+A_t)^{-1}(B-A))$. The absolute derivative is bounded by $h^{-1}\max(\|A\|_2,\|B\|_2)\|B-A\|_2$; prove it first in finite rank, then by Hilbert–Schmidt continuity. Apply this with $h=cb^{-\Gamma}$, and add the signed trace errors. The resulting logarithmic error is bounded by a constant times
$
 b^{\Gamma+2}(b^2/L+L^6/N+L^2e^{-c'L^2})
      + b^4/L^2+L^6/N+L^2e^{-c'L^2}.
$
The spherical prefactor of (5) differs from the microscopic one in logarithm by $O(b^4/N)$; the normalized cap reference converges independently of $b$. Taking $L=\max(b^A,\log\log(N+e^e))$ with $A>\Gamma+6$ gives (9); the estimate is uniform by considering bounded and divergent $b$ subsequences separately.

To identify $F(b)$ as $b\to\infty$, take $N=\lceil e^{b^{1/12}}\rceil$ so (9) applies. The actual chords are $2b|\xi_i-\xi_j|/\sqrt N$ up to $1+O(b^2/N)$. Choose the separation and smoothness scales in [2], Theorem 1.2 as a sufficiently small common fixed multiple of $b/\sqrt N$, with smooth tilt zero. Its error is $O((\log N)^6/b^{2/3})=O(b^{-1/6})$; the one-charge limits apply, and $\sum_i\gamma_i^2/8+\sum_{i<j}\gamma_i\gamma_j/4=\Gamma^2/8$. This proves precisely (3). For an arbitrary $b_N\ge(\log N)^{12}$ still satisfying $b_N=o(\sqrt N)$, the same separated formula has error $O((\log N)^{-2})$ and now matches the already identified $F(b_N)$. Equations (9), the compact microscopic limit and the joint collapse proof cover the remaining sequences by subsequences. The single-insertion case follows directly from the one-charge formula (centering fixes its chart position at zero). This finishes Theorem 1.

## Independent close-pair estimate for chaos
Fix $1\le\gamma<2$. Cap $G(u,\cdot)$ at $(\log N-1)/2$, equivalently cap the chord below by $r_N=2/\sqrt N$; write $G^{\rm cap}_u$. The capped double charge at one point has moment at most $C_\gamma N^{\gamma^2/2}$. This follows directly from (4) with $a=\gamma$ (or from (6)); explicitly the $j=0$ factor is at most $N^\gamma$ and the $j\ge1$ untruncated moments reindex to the $N-1$ one-charge moment with exponent $2\gamma-2$, with ratios $N/(j)$. Thus the prefactor is $e^{-N-(\gamma-1)}N^\gamma N^{N-1}/(N-1)!$; Stirling and Lemma 6.2 give $N^{\gamma-1/2+(\gamma-1)^2/2}=N^{\gamma^2/2}$. Cauchy–Schwarz gives the same bound for two capped distinct charges. The caps are not re-centered.

Tilt by those two capped insertions and let $P$ be its orthogonal projection onto the weighted polynomials of degree at most $N-1$. All such statements are invariant under change of stereographic chart by the polynomial line-bundle transition. Restoring the raw factors multiplies the moment by $\det(I+T_f)$, where $T_f=P f P\ge0$ and
$
 1+f=\prod_{v'=u,v}\max(r_N/|v'-\cdot|,1)^\gamma .
$
The support of $f$ is the union of the two caps. The tilted one-point intensity is at most $C_\gamma N$ relative to $\sigma$: on a microscopic chart disk at each evaluation point both cap factors and the base weight have bounded relative oscillation, so the same submean norm argument as above applies. Put $s=|u-v|/r_N$. If $s\ge1$, the scaled integral of the multiplier on the caps is bounded, since in a small disk around either singularity only that one is unbounded; the remaining region is bounded. Hence $\operatorname{Tr} T_f\le C_\gamma$.

For $s<1$, in the chart at $u$ let $\mathcal M$ be the codimension-one space of polynomials vanishing at its center. On a disk of radius $C/\sqrt N$ about $u$ containing the union with a fixed rescaled margin, the weight has bounded ratios. Holomorphic expansion $p(z)=\sum_{j\ge1}a_jz^j$ and the disk $L^2$ norm imply
$
 |p(z)|^2\le C |z|^2 N^2 W(0)^{-1}\|p\|^2
$
there, using a larger comparison disk. Thus the weighted intensity of this subspace is at most $CN(|u-\cdot|/r_N)^2$ on the cap union. On the disk of scaled radius $2s$ around $u$, rescale by $s$ to keep the two individual singularities separated; elsewhere both distances are comparable. The product integral without the extra factor is at most $C_\gamma(1+s^{2-2\gamma})$ if $\gamma>1$, or $C(1+|\log s|)$ for $\gamma=1$, by integrating $r^{1-2\gamma}$. With the extra squared-distance factor it is uniformly bounded, since $3-2\gamma>-1$. Hence $\operatorname{Tr}(T_f|_{\mathcal M})\le C_\gamma$, where restriction means compression, not invariance. The positive block Schur formula bounds
$
 \det(I+T_f)\le (1+\operatorname{Tr} T_f)\det(I+T_f|_{\mathcal M})
            \le (1+\operatorname{Tr} T_f)e^{C_\gamma}.
$
Define $B_\gamma(s)=1$ for $s\ge1$, and for $s<1$ set it to $1+s^{2-2\gamma}$ when $\gamma>1$ and $1+|\log s|$ when $\gamma=1$. Dividing by $m_N(\gamma)^2\asymp N^{\gamma^2/4}$, we have proved the uniform bound
$
\frac{\mathbb E e^{\gamma X_N(u)+\gamma X_N(v)}}{m_N(\gamma)^2}
 \le C_\gamma N^{\gamma^2/4}B_\gamma(\sqrt N\,|u-v|/2).\tag{10}
$
At fixed $u$ the chord-squared divided by four is uniform under $\sigma(dv)$. Because $\gamma<2$, $B_\gamma(s)s$ is integrable at zero. The contribution of distances $\le N^{-1/2+c}$ is then $O(N^{-1+\gamma^2/4+2c})=o(1)$ for $0<c<(1-\gamma^2/4)/2$.

## The direct second-moment comparison
Let $\rho_{\epsilon,u}$ be smooth rotation-covariant probability caps of radius $\epsilon$ with smooth densities bounded by $C\epsilon^{-2}$. Put $X_{N,\epsilon}(u)=\int X_N(v)\rho_{\epsilon,u}(dv)$. For a bounded continuous real test $\phi$, let $M_N(\phi)$ and $M_{N,\epsilon}(\phi)$ be its integrals against the raw and mollified normalized exponential measures; each mollified exponential is divided by its own expectation. For raw/raw second moments, use [2], Theorem 1.2 at separation at least $N^{-1/2+c}$, with zero smooth tilt, and (10) below it. The limiting cross factor off the diagonal is $\exp(\gamma^2G(u,v)/2)$, integrable on the sphere since $\gamma<2$.

For fixed $\epsilon$, use the same separated result with one singularity for raw/smooth and with none for smooth/smooth. The families of smooth tests here have uniformly bounded derivatives at fixed scale, so the error tends uniformly to zero. Integration by parts in the sphere normalization of [2], Section 1.2 gives the covariance $G/2$, so these other limiting cross factors are $\exp(\gamma^2\bar G(u,v)/2)$ with one or both arguments averaged by the mollifiers. Thus all three second moments of the integrals converge. Finite collections of $X_{N,\epsilon}$ converge to their centered smooth Gaussian limits by the multivariate smooth moment-generating formula, with the same normalizers. The convergence of the positive integral against $\phi$ at fixed $\epsilon$ follows by Riemann quadrature: the limiting $L^2$ error of quadrature is controlled by the quadrature error of the continuous limiting two-point function; the Gaussian limit satisfies the same criterion.

As $\epsilon\downarrow0$ all cross factors converge off the diagonal to $\exp(\gamma^2G/2)$. They are dominated by $C|u-v|^{-\gamma^2/2}$: beyond $4\epsilon$ use the triangle inequality, and within $4\epsilon$ at least one averaging bounds the log by $\log(1/\epsilon)+O(1)$ using the integrable two-dimensional logarithmic singularity and the cap density bound, which implies the displayed domination there as well. Dominated convergence of the three integrals gives
$
 \lim_{\epsilon\downarrow0}\lim_{N\to\infty}
              \mathbb E|M_N(\phi)-M_{N,\epsilon}(\phi)|^2=0 .
$
The same Gaussian second-moment calculation gives $L^2$ convergence of its smooth chaos to the indicated Gaussian multiplicative chaos, with parameter $\gamma/\sqrt2$ for covariance $G$. Transfer by approximation proves joint convergence for finitely many tests by linear combinations. Total masses of the positive measures have mean one, so they are tight on the compact sphere. Jointly tested convergence identifies the weak random-measure limit, proving Theorem 2.

## References

1. [Deaño and Simm, Characteristic polynomials of complex random matrices and Painlevé transcendents](https://arxiv.org/abs/1909.06334).
2. [Keleş and Lambert, Fisher–Hartwig asymptotics for the spherical ensemble](https://arxiv.org/abs/2612.26791v1).
3. [Lambert and Najnudel, Subcritical multiplicative chaos and the characteristic polynomial of the circular beta ensemble](https://arxiv.org/abs/2407.19817).
