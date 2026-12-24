# The Exact Gauge-Invariant Poincaré Exponent for Two-Dimensional Wilson U(1)

Felix Dongting Fei · 17 December 2026; clarification December 24, 2026

**Abstract.** For the two-dimensional periodic Wilson $U(1)$ measure, the optimal gauge-invariant Poincaré constant has logarithmic growth $2\beta+o(\beta)$ as the inverse coupling $\beta$ tends to infinity with $L^2/\beta$ tending to a finite positive limit. The upper bound uses a gauge quotient with a single bounded cosine perturbation, and the lower bound uses the cut between two plaquette winding sectors. Neither bound is claimed to give a sharp polynomial prefactor.

## Statement and prior scope
On the oriented positive edges of the square periodic lattice of side $L$, take angles $a_e\in\mathbb R/(2\pi\mathbb Z)$. Denote the oriented curl around each plaquette by $\theta_p$. The probability $\mu_{\beta,L}$ has density proportional to $\exp(\beta\sum_p\cos\theta_p)$ with respect to product edge Haar. Gauge transformations add vertex gradients. Let $C^{\rm inv}_{\rm P}(\beta,L)$ be the least constant for
$
 \operatorname{Var}_{\mu_{\beta,L}} f\le
 C^{\rm inv}_{\rm P}(\beta,L)
   \int\sum_e|\partial_{a_e}f|^2\,d\mu_{\beta,L}
$
over smooth real gauge-invariant $f$. Each independent positively oriented edge coordinate has unit-speed angle gradient.
**Theorem.**
If $\beta\to\infty$ and $L=L(\beta)$ satisfies $L^2/\beta\to A\in(0,\infty)$, then
$
 \lim_{\beta\to\infty}\beta^{-1}\log C^{\rm inv}_{\rm P}(\beta,L)=2 .
$

Eriksson [1], Corollary 1.4 already proves the lower exponent $2$ at $L=\lceil6\sqrt\beta\rceil$ by a winding-parity method (Eq. 36 already gives the parity-times-cutoff observable) and a volume-uniform log-Sobolev upper bound with coefficient $35$ in the exponent. His separate [2], Theorem 1.5(i), Eq. (16) of the deposited v1 PDF yields the same lower exponent for every $L\ge\lceil6\sqrt\beta\rceil$, including much larger volume. Rothkopf [§III.2](https://arxiv.org/html/2608.16451v1#S3.SS2) identifies the leading 2β action cost. Our matching upper bound closes the leading Poincaré exponent at all stated fixed-area scales, and the lower estimate also covers the smaller positive areas outside the prior size cutoff. The cut-band parity mechanism is not new; this is not a discovery of topological freezing or a volume-uniform improvement of the log-Sobolev bound. The distinct $\mathrm{SU}(N)$ log-Sobolev result of Piazza and Shen [3] is for fixed inverse coupling and uniform volume. We make no continuum mass-gap claim.

## Quotient coordinates and the upper bound
Put $M=L^2$. Choose a plaquette $p_0$, and use the other $M-1$ plaquette angles and two fixed straight noncontractible cycle angles as coordinates on the gauge quotient. Their group map is onto and its kernel is exactly the group of gradients. Indeed, a configuration with all plaquette curls and both fundamental periods zero has zero holonomy on every loop by the cellular cycle relations, so path integration constructs its vertex potential. To produce a unit vector at a chosen plaquette $p\ne p_0$, take a simple dual path from $p$ to $p_0$, insert plus or minus one into each crossed edge with the oriented sign, and zero elsewhere. Its discrete curl is plus one at $p$, minus one at $p_0$, and zero elsewhere. Correct its two periods by integral multiples of two flat cut seams: all positively oriented horizontal edges crossing a fixed perpendicular cut, and the corresponding vertical cut. Each seam has zero curl, unit integral along precisely its own chosen cycle, and zero along the other. The same construction yields unit lifts of the two period coordinates. These integral lifts also show surjectivity on the angle tori, with no extra finite quotient. Product Haar therefore pushes forward to product Haar in these coordinates. The omitted angle is $-\sum_{i=1}^{M-1}\theta_i$ modulo $2\pi$.

Writing $\nabla_{\rm q} f$ for the coordinate gradient of the descended function, we claim
$
 |\nabla_{\rm q} f|^2\le CM^4 |\nabla_{\rm edge} f|^2.
$
A unit-coordinate derivative is its edge directional derivative along the corresponding lift. A simple dual path uses at most $M$ edges, each period coefficient is at most $M$ in modulus, and each seam uses at most $M$ edges. Thus each squared lift norm is $O(M^3)$. Sum the squared directional Cauchy–Schwarz inequalities.

Let $\nu_\beta$ be the single von Mises law proportional to $e^{\beta\cos x}$ on the circle. Its Poincaré constant is bounded uniformly in $\beta\ge0$. For example, use the anchor $f(0)$ and the fundamental theorem of calculus on $[0,\pi]$. The square of the difference at $x$ is at most $x\int_0^x |f'(t)|^2dt$. After reversing integration, the coefficient of $|f'(t)|^2$ is bounded by $(\pi^2/2)$ times the density at $t$, by monotonicity of the density. Reflect for the negative half-arc. This gives the variance bound, and Haar also has a uniform constant. The base product of $M-1$ such laws and two Haar coordinates therefore has a uniform Poincaré constant by tensorization. It differs from the quotient Wilson law by just the weight $\exp(\beta\cos\sum_i\theta_i)$. Multiplying a probability by a positive weight and renormalizing enlarges a Poincaré constant by at most the ratio of its maximum to its minimum; apply the upper weight bound to variance expressed as an infimum over constants and the lower weight bound to the energy. This ratio is $e^{2\beta}$. Hence

$$
C^{\rm inv}_{\rm P}(\beta,L)\le CM^4 e^{2\beta}.\tag{1}
$$


## Parity and the lower bound
Use the principal representatives $x_i\in[-\pi,\pi]$ for the independent plaquettes under the product law, and reweight by
$R=\exp(\beta[\cos(\sum_i x_i)-1])$, with $R\le1$.
For large $\beta$, on this interval $\nu_\beta$'s Lebesgue density is bounded below by $1-C/\beta$ times the density of $N(0,\beta^{-1})$. Indeed $\cos x-1\ge-x^2/2$, while the normalizer of $e^{\beta(\cos x-1)}$ is $\sqrt{2\pi/\beta}(1+O(\beta^{-1}))$. For the latter estimate split at $|x|=\beta^{-2/5}$, use the fourth-order Taylor remainder and the fourth Gaussian moment inside, and the exponentially small $e^{-c\beta^{1/5}}$ tail outside. Since $M/\beta\to A$, the product domination factor is bounded below by $c_A>0$.

Take $q=0,1$. Under the comparison Gaussian law the sum has variance $(M-1)/\beta$, so the probability of lying within $\beta^{-1/2}$ of $2\pi q$ is at least $c_A\beta^{-1/2}$. Discard the event that any coordinate exceeds $\pi-2\beta^{-1/2}$ in absolute value, at exponentially small union cost. On the retained events $R\ge e^{-1/2}$. Moreover the principal missing angle is $-\sum_i x_i+2\pi q$, also away from the cut, and the full principal plaquette sum equals $2\pi q$. Thus $\mathbb E R\ge c_A\beta^{-1/2}$, and under the normalized Wilson law each of the two retained events has probability at least $c_A\beta^{-1/2}$ (use also $\mathbb E R\le1$).

Use a smooth $0\le\chi\le1$ equal to one for $|x|\le\pi-2\beta^{-1/2}$, zero for $|x|\ge\pi-\beta^{-1/2}$, and with $|\chi'|\le C\sqrt\beta$. The function
$
 f=\Re\prod_p\bigl[\chi(\theta_p)e^{i\theta_p/2}\bigr]
$
is a smooth gauge-invariant function because each factor is identically zero near its branch cut. It equals $1$ and $-1$ on the above two events; independent-copy variance gives $\operatorname{Var}f\ge c_A/\beta$. Away from cuts the derivative of the total half-angle phase vanishes along each edge, because the two incident plaquettes have opposite incidence. Near a cut the corresponding factor is zero, so the same estimate extends over the whole torus. Thus
$
 \sum_e|\partial_{a_e}f|^2
   \le C\beta\sum_p
      {\boldsymbol 1}_{\{|\theta_p|\ge\pi-2\beta^{-1/2}\}}.
$
For a plaquette included among the independent coordinates, the Wilson probability of this band is at most $(\mathbb E R)^{-1}\nu_\beta(\mathrm{band})\le C_A\sqrt\beta e^{-2\beta}$, since its width is $O(\beta^{-1/2})$ and $\cos x-1\le-2+C/\beta$ on it. The omitted plaquette has the same bound by choosing a different omission; the conditional plaquette law obtained by elimination is the same for any omitted coordinate. Therefore the Dirichlet energy is at most $C_A M\beta^{3/2}e^{-2\beta}$. Together with (1),
$
 c_A M^{-1}\beta^{-5/2}e^{2\beta}
 \le C^{\rm inv}_{\rm P}(\beta,L)\le CM^4 e^{2\beta}.
$
As $\log M=o(\beta)$ at the prescribed scales, the theorem follows.

## References

1. [Eriksson, Universal linear-exponent log-Sobolev inequalities on periodic two-dimensional tori for every compact Lie group and exact theta-beta Wilson topological-freezing laws](https://airr.science/papers/ARR-2026-2N1M46ZTAB8CP9D1/versions/v1/).
2. [Eriksson, Exponential slowing down without topology: exact harmonic-potential Fisher-harmonic-mean lower bounds, all-rank U(N) open-box barriers, and thermodynamic-limit freezing in 2D lattice Yang–Mills theory](https://airr.science/papers/ARR-2026-7YF9V9MV4A87E8ZH/versions/v1/).
3. [Piazza and Shen, Log-Sobolev inequality for 2D SU(N) lattice gauge theory at all couplings](https://arxiv.org/abs/2610.35286v1).
