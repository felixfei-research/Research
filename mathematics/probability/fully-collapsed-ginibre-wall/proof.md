# Free Energy and Marked Microscopic Limits at a Fully Collapsed Ginibre Wall

Felix Dongting Fei · 17 December 2026; revised 24 December 2026

**Abstract.** We condition the complex Ginibre ensemble on all its eigenvalues lying to the right of a fixed vertical wall at $a\ge\sqrt2$, including the threshold of full collapse. An exact Hermite Gram representation gives the $N\log N$ and $N$ terms of the log probability, an explicit two-coordinate bulk wall kernel, and the marked Airy limit at the upper tangential endpoint. In particular, the largest tangential coordinate has the Tracy–Widom GUE limit and its rescaled distance from the wall has an independent exponential limit. We prove tightness on the whole right tangential strip at the critical wall.

## Results
The complex Ginibre density is proportional to $\lvert\Delta(z)\rvert^2e^{-N\sum_j |z_j|^2}$ with respect to planar Lebesgue measure. Write $\mathcal W_a=\{\min_j\Re z_j\ge a\}$. The wall is fully collapsed at the equilibrium scale for every fixed $a\ge\sqrt2$; the wall law is the semicircle of radius $\sqrt2$ in the tangential coordinate. Armstrong, Serfaty and Zeitouni [2] established the equilibrium collapse; Byun [3], Eq. (1.5) records the leading rate and studies the mixed regime, and [3], Remark 5 raises microscopic questions there. Neither the equilibrium collapse nor the leading order of the probability is new here. The usual GUE Hermite Airy asymptotics and its extreme eigenvalue law are standard inputs [4,5]; the statements below concern the marked two-coordinate law and whole-strip control for the conditioned ensemble, as well as the next log-probability orders. These are not the mixed-regime scales. Results for normal-matrix hard walls adjoining a planar equilibrium component, for instance [1], do not supply the estimates below at full collapse.

**Theorem.**
For every fixed $a\ge\sqrt2$,
$
\begin{gathered}
\log\mathbb P(\mathcal W_a)
 =-N^2\left(a^2+\frac{\log2}{2}\right)-\frac N2\log N\\
 +N\left(\frac{\log(2/\pi)}2
       -\int_0^1\log\!\left(a+\sqrt{a^2-2t}\right)\,dt\right)+o(N).
\end{gathered}\tag{1}
$
Under $\mathcal W_a$, fix $\lvert y_0\rvert<\sqrt2$, put $b=\sqrt{2-y_0^2}$, and use $u=N(\Re z-a)$, $v=N(\Im z-y_0)$. On compact sets the point process converges to a determinantal point process against $du\,dv$ with kernel, up to a phase,
$
\begin{gathered}
K((u,v),(u',v'))=\frac{1}{2\pi}\int_{-b}^{b}2(a-p)\\
 {}\times e^{-(a-p)(u+u')}e^{ip(v-v')}\,dp .
\end{gathered}\tag{2}
$
At the upper tangential endpoint use instead $v=N^{2/3}(\Im z-\sqrt2)$ and the same $u$. In coordinate $\sqrt2v$, the limit is the Airy point process, with independent exponential marks $u$ of rate $2a$. For every $s\in\mathbb R$ the convergence also holds on the whole strip $u\ge0,\ v\ge s$, with no escape of points to infinity in that strip. In particular, $\sqrt2N^{2/3}(\max_j\Im z_j-\sqrt2)$ has the GUE Tracy–Widom limit, independent of the limiting mark of the maximizing particle.


We do not address moving walls, mixed equilibrium, the joint law of the two tangential extremes, or an expansion past order $N$. Reflection gives the separately taken lower tangential edge.

## The exact Gram representation and the probability
Let $p_k$ be monic Hermite polynomials for $e^{-Ny^2}\,dy$, with squared norms $h_k=\sqrt\pi\,k!/(2^kN^{k+1/2})$. Let $g_k=p_k e^{-Ny^2/2}/\sqrt{h_k}$, and write $\Pi_N$ for the first $N$ Hermite levels on $L^2(dy)$. The backward shift $D_N$ with weights $\sqrt{2k/N}$ is $N^{-1}\partial_y+y$ on $\Pi_N$, extended by zero on the orthogonal complement, and $\|D_N\|\le\sqrt2$. The analytic basis uses $p_k(-i(z-a))$. Thus with $T_N(u)=\exp(-iuD_N)$, its Gaussian-conjugated values at distance $u/N$ from the wall come from applying $T_N(u)$ to the Hermite basis. After removal of $e^{-Na^2}$ and the normal Jacobian $1/N$, the matrix is
$
G_N(a)=\int_0^\infty e^{-2au-u^2/N}T_N(u)^*T_N(u)\,du
 \quad\text{on }\Pi_N. \tag{3}
$
The monic complex-plane squared norms are $\pi k!/N^{k+1}$; the Vandermonde Gram determinant cancels the common $N!$. Consequently
$
\mathbb P(\mathcal W_a)=
 e^{-N^2(a^2+(\log2)/2)}N^{-N/2}(2/\pi)^{N/2}\det G_N(a). \tag{4}
$
We use $\operatorname{tr}_N A=N^{-1}\operatorname{Tr} A$. Normalized traces of each fixed word in $D_N,D_N^*$ converge to the corresponding scalar moment of $d=\sqrt{2t}e^{i\theta}$, with $t$ uniform on $[0,1]$ and $\theta$ independently uniform on $[0,2\pi]$. An unbalanced word has vanishing diagonal; for a balanced word of length $\ell$, the product along the diagonal away from the $\ell$ boundary indices is a Riemann sum of $(2t)^{\ell/2}$. For the Gram integral truncated at $L\ge1$, first approximate the exponentials uniformly by polynomials, and then approximate $\log$ uniformly on the common spectral interval. The upper endpoint is bounded for fixed $L$, and the lower endpoint is uniformly positive from integration over $0\le u\le1$, using the least singular value $e^{-\sqrt2 u}$ as a lower bound. The resulting limit is the disk average of the log of the corresponding truncated scalar integral.

At the critical wall the norm bound alone does not permit $L\to\infty$. Orthogonality of the shift diagonals and the finite falling-factorial sum give
$
\operatorname{tr}_N(T_N(u)^*T_N(u))=
 \sum_{m=0}^{N-1}
 \frac{(2u^2)^m}{m!(m+1)!}\prod_{\ell=0}^{m}(1-\ell/N)
 \ \le\ \mathbb E_d e^{2u\Im d}. \tag{5}
$
Diagonal $m$ contributes the average of $(2/N)^m k(k-1)\cdots(k-m+1)$ times $u^{2m}/(m!)^2$. Dropping the product produces exactly the exponential moment of the uniform disk of radius $\sqrt2$. Its upper endpoint marginal density vanishes as a square root; hence $e^{-2\sqrt2u}\mathbb E_d e^{2u\Im d}\le C(1+u)^{-3/2}$. The normalized trace of the Gram tail tends to zero uniformly in $N$. For $X\ge cI$ and $H\ge0$, integrate $\operatorname{Tr}((X+tH)^{-1}H)$ in $t$ to get
$
 0\le\operatorname{Tr}\log(X+H)-\operatorname{Tr}\log X\le c^{-1}\operatorname{Tr} H .
$ The same scalar estimate passes the limiting truncated logs to the full integral. Therefore
$
 \operatorname{tr}_N\log G_N(a)\ \longrightarrow\
 -\mathbb E_d\log(2(a-\Im d))
 =-\int_0^1\log\!\left(a+\sqrt{a^2-2t}\right)dt .
$
The last equality is the circular mean of $\log(2(a-r\sin\theta))$ at $r=\sqrt{2t}$, extended to the endpoint by integration. This proves (1).

## The wall bulk
After the unitary rescaling $y=y_0+v/N$, the Hermite projection is $\Pi_N=\mathbf1_{(-\infty,2)}(H_N)$ with $H_N=-\partial_v^2+(y_0+v/N)^2$. Convergence on the compact smooth core gives strong resolvent convergence to $H=-\partial_v^2+y_0^2$. There is no spectral atom at $2$, so $\Pi_N$ converges strongly to $\Pi=\mathbf1_{[-b,b]}(P)$, where $P=-i\partial_v$. On these rescaled subspaces $D_N=(\partial_v+y_0+v/N)\Pi_N$. Weak testing against compactly supported smooth functions yields the weak limit $D=(\partial_v+y_0)\Pi$. The norm identity
$
 \|D_N f\|^2=\langle f,(H_N-1/N)\Pi_N f\rangle
     \longrightarrow \|Df\|^2
$
upgrades this to strong convergence. For the adjoint differential expression the norm identity has $+1/N$; applying the projection on the left afterwards proves strong convergence of $D_N^*$ too. The same argument works at any fixed smaller cutoff $2(1-\eta)>y_0^2$, with the first $\lfloor (1-\eta)N\rfloor$ levels and a norm bound $\sqrt{2(1-\eta)}$.

Let $B_N(a)$ be $G_N(a)^{-1}$ on $\Pi_N$, zero on its complement. These inverses are uniformly bounded by the contribution over $0\le u\le1$. If $a>\sqrt2$, the norm majorant $e^{-2(a-\sqrt2)u}$ and strong convergence for $D_N,D_N^*$ give strong convergence of the augmented Gram $G_N(a)+I-\Pi_N$. Its inverse converges strongly, hence $B_N(a)\to 2(a-P)\Pi$; on the band $T_N(u)\Pi_N$ tends to the multiplier $e^{up-iy_0u}$.

For $a_0=\sqrt2$, monotonicity gives $B_N(a_0)\le B_N(a_0+\epsilon)$. For the reverse limit of quadratic forms, in
$
\langle f,B_N(a_0)f\rangle=
 \sup_{g_N\in\Pi_N L^2}
 \bigl(2\Re\langle f,g_N\rangle-\langle g_N,G_N(a_0)g_N\rangle\bigr) \tag{6}
$
take $g_N$ to be the smaller-cutoff projections of any $g$ in the limiting smaller band. The smaller subspaces are invariant under $T_N(u)$; their reduced shift norm gives an integrable majorant at $a_0$. The limiting quadratic cost on the smaller band is the multiplier $[2(a_0-p)]^{-1}$. Exhausting the band in the variational formula proves the required lower form bound. This exhaustion removes no positive mass, also at $y_0=0$ where $p=a_0$ is a band endpoint. For strong convergence, the positive bounded difference $C_{N,\epsilon}=B_N(a_0+\epsilon)-B_N(a_0)$ obeys
$
 \limsup_N\|C_{N,\epsilon}f\|^2
 \le C\langle f,(2(a_0+\epsilon-P)\Pi-2(a_0-P)\Pi)f\rangle.
$
Letting $\epsilon\downarrow0$ after the supercritical strong limit proves the assertion.

Under either tangential rescaling in the theorem, the conditioned projection kernel is $J_N B_N(a)J_N^*$, where
$
(J_N f)(u,v)=e^{-au-u^2/(2N)}(T_N(u)\Pi_N f)(v). \tag{7}
$
Indeed in the rescaled $L^2(du\,dv)$ space the columns $J_N g_k$, with the correspondingly rescaled $g_k$, generate the conditioned density and have Gram $G_N$. For the bulk, the evaluation representers of $T_N(u)\Pi_N$ have bounded norms and are equicontinuous on compact $(u,v)$ sets. The oscillator form gives $\|\partial_v\Pi_N\|\le\sqrt2$, and $D_N$ preserves the subspace, so both the $u$ derivative and the original map have uniform $H^1_v$ bounds there. A smooth approximate delta at $v$ approximates these representers in norm uniformly, since $|h(v)-h(w)|\le\|h'\|_2\sqrt{|v-w|}$. Strong adjoint convergence for the mollified evaluations and equicontinuity give locally uniform norm convergence of the representers. Combining with the strong $B_N$ limit gives the locally uniform kernel (2) with gauge $e^{-iy_0(u-u')}$. On compact sets the diagonal bounds and Hadamard's inequality give convergence of the Fredholm series for compactly supported Laplace functionals.

## The marked tangential edge
Set $y_*=\sqrt2$, $Y_N=y_*+N^{-2/3}v$, and
$
 H_{e,N}=-\partial_v^2+2y_*v+N^{-2/3}v^2,\qquad
 \Pi_N=\mathbf1_{(-\infty,0)}(H_{e,N}).
$
The underlying oscillator is $2+N^{-2/3}H_{e,N}=-N^{-2/3}\partial_v^2+Y_N^2$; its first $N$ eigenvalues are exactly the ones below $2$. On the compact smooth core $H_{e,N}$ tends to $H_e=-\partial_v^2+2y_*v$ in the strong resolvent sense. The limit has no atom at zero, and $\Pi_N\to\Pi=\mathbf1_{(-\infty,0)}(H_e)$ strongly. Its kernel is $\sqrt2 K_{\mathrm{Ai}}(\sqrt2v,\sqrt2v')$, since $(2y_*)^{1/3}=\sqrt2$. We use the classical GUE Hermite edge asymptotics [5, 4]: the kernels of $\Pi_N$ converge locally uniformly to this kernel, and their diagonal traces on each $[s,\infty)$ are bounded, with the traces on $[V,\infty)$ tending to zero uniformly in the limit $N\to\infty$ as $V\to\infty$.

Here $D_N=(N^{-1/3}\partial_v+Y_N)\Pi_N$ and the shift norm is still at most $\sqrt2$. Testing against compact smooth functions gives the weak limit $y_*\Pi$. By the oscillator identity,
$
 \|D_N f\|^2=\langle f,(2+N^{-2/3}H_{e,N}-1/N)\Pi_N f\rangle
           \longrightarrow 2\|\Pi f\|^2.
$
Indeed the spectral measures of a fixed $f$ for $H_{e,N}$ are tight by strong resolvent convergence; the unscaled energy on $\Pi_N$ is in $[0,2]$, and on each bounded energy band the $N^{-2/3}$ term tends uniformly to zero. The $+1/N$ identity for the formal adjoint and left projection give strong convergence of $D_N^*$ by the same argument. Thus $T_N(u)\Pi_N$ tends strongly to $e^{-iy_*u}\Pi$, also for adjoints. For $a>\sqrt2$ the norm majorant used in the bulk gives $B_N(a)\to 2a\Pi$ strongly.

At $a_0=y_*$, the bulk argument using smaller cutoffs is not appropriate at the tangential edge. Instead in the inverse variational formula use $g_N=F(H_{e,N})\phi$, where $F\in C_c^\infty((-\infty,0))$, $\phi\in C_c^\infty(\mathbb R)$; the limits $g=F(H_e)\phi$ exhaust a dense subset of the negative spectral band. We claim $\|vg_N\|\le C_{F,\phi}$. Write $\omega=N^{-1/3}$. Under Heisenberg evolution for $P^2+2y_*v+\omega^2 v^2$, the position is, up to reversal of $t$,
$
 v\cos(2\omega t)+\frac P\omega\sin(2\omega t)
     +\frac{y_*}{\omega^2}(\cos(2\omega t)-1).
$
On $\phi$ this is bounded in norm by $\|v\phi\|+2|t|\|P\phi\|+2|y_*|t^2\|\phi\|$, integrable against the Schwartz Fourier transform of $F$. This proves the claim. The identity
$
\begin{gathered}
\|(D_N-y_*)g_N\|^2\\
 =N^{-2/3}\langle g_N,(H_{e,N}-2y_*v)g_N\rangle
       -N^{-1}\|g_N\|^2=O(N^{-2/3})
\end{gathered}
$
uses the bounded spectral band and the position estimate. Duhamel's formula and the shift norm yield, for $u\ge0$,
$
e^{-a_0u}\|T_N(u)g_N-e^{-iy_*u}g_N\|
       \le a_0^{-1}\|(D_N-y_*)g_N\|. \tag{8}
$
Multiplying by the Gaussian factor and taking the $L^2(du)$ norm costs $O(N^{1/4})$, so the defect tends to zero at rate $O(N^{-1/12})$ and the Gram form converges:
$
 \langle g_N,G_N(a_0)g_N\rangle\longrightarrow \|g\|^2/(2a_0).
$
Formula (6), by density, gives the lower inverse form bound, and monotonic comparison with $a_0+\epsilon$ gives the upper. The bounded positive difference argument proves $B_N(a_0)\to2a_0\Pi$ strongly.

For compact $v$ intervals let $r_N(v)$ be the evaluation vector on $\Pi_N$. The kernel asymptotics give locally uniform bounds and allow these vectors to be mollified uniformly in norm: the squared norm of the evaluation minus its mollification is the sum of the diagonal kernel, minus twice the integrated off-diagonal term, plus the twice-integrated kernel. Strong convergence of $\Pi_N$ for mollified evaluations and local kernel continuity imply locally uniform norm convergence to the Airy evaluation vectors. Applying $T_N(u)^*$ and $B_N$ in (7) gives the locally uniform limit
$
 2a e^{-a(u+u')}e^{-iy_*(u-u')}
          \sqrt2 K_{\mathrm{Ai}}(\sqrt2v,\sqrt2v').
$
The phase is removable. Correlation determinants factor the product of the mark densities $2a e^{-2a u}$, proving independent marking of the Airy process on compacts.

### Tightness on the entire right strip
For $a>\sqrt2$ the conditioned diagonal is at most
$C e^{-2(a-\sqrt2)u}\Pi_N(v,v)$, giving both tails. At $a_0=\sqrt2$, dualizing the differential action at $v$ gives
$
 \|(D_N^*-y_*)r_N(v)\|
 \le N^{-1/3}\|r_N'(v)\|+N^{-2/3}|v|\|r_N(v)\|.
$
For fixed $s$, multiply the real eigenfunction equation $H_{e,N}\varphi=\lambda\varphi$, $\lambda<0$, by $\chi^2\varphi$, where $\chi=0$ left of $s-1$ and $\chi=1$ on $[s,\infty)$. Integration by parts and absorption of $2\chi\chi'\varphi\varphi'$ bound
$
 \int \chi^2\bigl(|\varphi'|^2+N^{-2/3}v^2|\varphi|^2\bigr)\,dv
     \le C_s\int_{s-1}^\infty|\varphi|^2\,dv,
$
because $2y_*v-\lambda$ is bounded below on the cutoff support. Summing the first $N$ levels and using the Hermite trace bound controls the integral of the squared evaluation-vector defect over $v\ge s$ by $C_sN^{-2/3}$. Apply the adjoint version of the Duhamel estimate to each $r_N(v)$, with scalar phase $e^{iy_*u}$, and then integrate with the Gaussian cutoff over $u\ge0$. Its weighted squared defect is $O(N^{1/2}N^{-2/3})=O(N^{-1/6})$. As $B_N$ is uniformly bounded, the integrated diagonal on the normal or tangential tails in the strip is bounded by this vanishing error plus the corresponding integral of $C e^{-2a_0u}\Pi_N(v,v)$. The latter tails tend to zero by the Hermite trace estimate and the exponential integral. The expected number of particles outside compact boxes in the strip therefore tends to zero as the boxes increase. Together with compact Fredholm convergence this proves the strip limit. Let $s$ decrease to $-\infty$, using uniqueness of the Airy largest point and its known distribution [5], to obtain the stated joint convergence of maximum and mark.

## References

1. [Ameur, Charlier and Cronvall, Random normal matrices: eigenvalue correlations near a hard wall](https://doi.org/10.1007/s10955-024-03314-8).
2. [Armstrong, Serfaty and Zeitouni, Remarks on a constrained optimization problem for the Ginibre ensemble](https://courant.nyu.edu/~serfaty/obstacle12.pdf).
3. [Byun, What is the probability that all eigenvalues of a Ginibre matrix lie in a half-plane, and how are they distributed?](https://arxiv.org/abs/2612.26139v1)
4. [Tracy and Widom, Matrix kernels for the Gaussian orthogonal and symplectic ensembles](https://doi.org/10.5802/aif.2158).
5. [Tracy and Widom, Level-spacing distributions and the Airy kernel](https://arxiv.org/abs/hep-th/9211141).
