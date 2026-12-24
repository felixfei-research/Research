# A Minkowski-measurable Jordan drum with no second Weyl coefficient

Felix Dongting Fei · December 17, 2026


For each $1<D<2$ we construct a planar Jordan domain with equal, positive finite interior and full $D$-dimensional Minkowski contents and boundary of Hausdorff dimension one. The normalized Dirichlet counting remainder nonetheless has distinct finite subsequential limits.


Endo [2, Theorem 1.1] disproved the universal modified Weyl–Berry formula for Jordan drums by giving two drums with identical geometric data but different, individually convergent second coefficients. We show that on one Jordan drum, the coefficient need not exist at all. The new step is to find pairs of rectangular generators with exactly the same inner tube profile at every radius but different spectral corrections. One can then switch pair types in long epochs without introducing geometric oscillation.

The comparison of rectangular sprays comes from Lapidus–Pomerance [4, §§2–4] and Pollack–Pomerance [5, §4]. Oscillation of a spectral remainder is not itself new: Fleckinger-Pellé–Vassiliev [3] give an oscillating planar example without Minkowski measurability (see [4, p. 169]), and Sleeman–Chen [6] give oscillatory disconnected examples. Caetano [1, §3] constructs connected planar examples with non-power second terms but with degenerate upper interior content at the relevant dimension, as discussed in [2, §1]. We make no assertion about the weaker absolute remainder lower bound in [2, Remark 3.9].

**Theorem.**
For every $D\in(1,2)$ there is a bounded Jordan domain $\Omega\subset\mathbb R^2$ with $\dim_{\rm H}\partial\Omega=1$, whose interior and full boundary tube areas, each multiplied by $\varepsilon^{D-2}$, have the same positive finite limit as $\varepsilon\downarrow0$. In particular both Minkowski dimensions are $D$. The normalized remainder of the Dirichlet count $N_{\mathrm D}$, including multiplicities,
$$
 \lambda^{-D/2}\bigl(N_{\mathrm D}(\lambda;\Omega)-|\Omega|\lambda/(4\pi)\bigr)
$$
has at least two different finite subsequential limits as $\lambda\to\infty$.


## Matched generators
Fix $1\le a\le b_1<b_2$, put $b=(b_1+b_2)/2$, and write $G_w=(0,w)\times(0,a)$. Type $A$ is the pair $G_{b_1},G_{b_2}$ and type $B$ is two copies of $G_b$. Since the core area at distance at least $t$ is $(a-2t)_+(w-2t)_+$, the pair areas and full inner tube functions agree. Write $\zeta_w(z)$ for the Dirichlet spectral zeta function of $G_w$ and set $s=D/2$. Then
$$
\tag{1}
 \zeta_{b_1}(s)+\zeta_{b_2}(s)-2\zeta_b(s)>0.
$$
For fixed transverse index $k$ and $q^2=(\pi k/a)^2+u$, $u\ge0$, the partial fractions for $\coth$ give
$$
 \sum_{j\ge1}\frac1{q^2+(\pi j/w)^2}
 =\frac w{2q}-\frac1{2q^2}+\frac{w}{q(e^{2wq}-1)}.
$$
The last term is strictly convex in $w$: the sign of the second derivative of $x/(e^x-1)$ is the sign of $(x-2)e^x+x+2$, which vanishes with its first derivative at zero and has second derivative $xe^x>0$. The formula $v^{-s}=(\sin\pi s/\pi)\int_0^\infty u^{-s}(u+v)^{-1}\,du$ gives a strictly positive centered difference of the row sums, which converge since $s>1/2$.

For summing these differences, the Poisson identity
$$
 \sum_{j\ge1}e^{-t(\pi j/w)^2}
  =\frac{w}{2\sqrt{\pi t}}-\frac12+
    \frac{w}{\sqrt{\pi t}}\sum_{m\ge1}e^{-w^2m^2/t}
$$
cancels the first two terms from the width difference. The resulting difference times $\sum_k e^{-t(\pi k/a)^2}$ decays exponentially up to polynomial factors at both ends (at infinity use the original sums). Hence the sum of the absolute weighted row heat differences is integrable. Mellin integration divided by $\Gamma(z)$ agrees with the zeta difference for $\Re z>1$, continues to $s$, and equals the sum of the positive row differences there. This proves (1).

## Spray and placement
At pair index $j$ choose scale $\ell_j\sim j^{-1/D}$ and type $\tau_j$. Let $R$ be the disjoint room spray. Its normalized remainder at $\lambda$ equals
$$
\tag{2}
 \int_0^\infty f_{\tau_{\lceil Jt\rceil}}
     (\lambda\ell_{\lceil Jt\rceil}^2)\,dt,\qquad
 J=\lambda^{D/2},\quad f_\tau(v)=\sum_{G\in\tau}
    \bigl(N_{\mathrm D}(v;G)-|G|v/(4\pi)\bigr).
$$
This is the direct-sum count integrated as a step function. The quadrant ellipse lattice estimate gives $|f_\tau(v)|\le C\sqrt v$ (sum vertical slices and compare with area); below the minimum of the first eigenvalues of the generator rectangles it gives $|f_\tau(v)|\le Cv$ by exact vanishing of the counts. The integrand is bounded by $Ct^{-1/D}$ on bounded intervals and $Ct^{-2/D}$ for large $t$. If the type at $\lceil Jt\rceil$ is eventually $\tau$ for each fixed $t>0$ along a sequence, the limit of (2) is $\int_0^\infty f_\tau(t^{-2/D})\,dt=\sum_{G\in\tau}\zeta_G(s)$. Indeed pointwise convergence holds outside the countable eigenvalue thresholds, and the integral is the area-subtracted Mellin representation, obtained by splitting $s\int_0^\infty f_\tau(v)v^{-s-1}\,dv$ at $1$ and continuing the area term [2, Lemma 2.5].

Fix an integer $q>(D-1)/(2-D)$. Block $n$ has $M_n=n^q$ rows of $M_n$ consecutive pairs, all at scale $r_n=J_n^{-1/D}$ where $J_n=\sum_{k\le n}M_k^2$. Thus $\ell_j=r_n$ on $J_{n-1}<j\le J_n$ and the required scale asymptotic holds since $J_{n-1}/J_n\to1$. Both generators in each matched pair use the same scale, including at epoch transitions. Use alternating types on successive epochs ending at block $N_k=2^{2^k}$, so a type change is at a block boundary, never inside a matched pair. Along $\lambda_k=(J_{N_{k-1}}J_{N_k})^{1/D}$, $\lceil\lambda_k^{D/2}t\rceil$ lies in epoch $k$ eventually for every fixed $t>0$, since successive end-index ratios tend to infinity. The subsequential limits of (2) are distinct by (1).

Use horizontal and vertical gaps $d_n=r_ne^{-n^2}$ within block $n$. Its bounding box has width $A_n=M_n(b_1+b_2)r_n+(2M_n-1)d_n$ and height $B_n=M_nar_n+(M_n-1)d_n$. The sum of both side lengths over blocks is finite because $q-(2q+1)/D<-1$. Place successive blocks on a common baseline with gap $e_n=r_{n+1}e^{-n^2}$ after block $n$. Join successive rooms in each row and successive rows in the first column by centered square passages of side $d_n$. Join bottom right of block $n$ to bottom left of block $n+1$ by a square of side $e_n$, centered at mid-height of the smaller bottom room. Passages meet rooms only in the full end windows, strictly inside room edges. Passage perimeters sum finitely, and total window lengths on a room divided by its scale tend uniformly to zero in late blocks.

Include the room and passage interiors and open windows to obtain $\Omega$. Each finite initial union of blocks with its connecting passages is a polygonal Jordan region, by attaching along one boundary segment at a time on a tree. Remove the open onward window from each finite boundary. These compact simple arcs extend each other at their endpoints, and all subsequent additions lie in a tail rectangle shrinking to $p=(\sum_n(A_n+e_n),0)$. Parametrize the arcs by nested intervals exhausting the line and add $p$ at infinity. The resulting continuous bijection from a circle is onto $\partial\Omega$: off $p$, boundaries stabilize locally. This gives a Jordan curve by the argument of [2, Proposition 3.7]. Its countably many straight segments and $p$ have Hausdorff dimension one.

## Spectral and geometric transfer
Cut at the windows with Dirichlet conditions for a lower count and add Neumann windows for an upper count. Form bracketing follows from extension of cut Dirichlet functions and restriction of uncut functions, with unchanged energy. Passage counts differ from their area terms by $O(d\sqrt\lambda)$ for side $d$, by separation on a square and the lattice estimate. For $d\sqrt\lambda<1$ both counts vanish because the two lateral edges stay Dirichlet. Summing gives $O(\sqrt\lambda)$ passage error.

For each fixed eigenvalue index the normalized mixed room eigenvalues tend to the all-Dirichlet values as total window length tends to zero. The Dirichlet form gives the upper eigenvalue bound. Bounded-energy mixed eigenvectors converge along subsequences strongly in $L^2$ and in boundary trace $L^2$, and weakly in $H^1$. The limiting trace is zero because the supports of the traces have lengths tending to zero. The limit vectors remain orthonormal, and lower semicontinuity on their finite spans gives the reverse min–max bound. This works for the finite list of shapes, so the normalized mixed ground energies have a uniform positive bound outside finitely many rooms. The mixed-minus-Dirichlet count at normalized argument $v$ is at most $C(1+\sqrt v)$ by comparison to the fully Neumann rectangle. In the step integral (2) for these nonnegative excess counts, after omitting the finitely many initial rooms, the integrand vanishes at large $t$ and is bounded by $C(1+t^{-1/D})$ on bounded intervals. It tends to zero wherever $t^{-2/D}$ avoids the finite list of countable room spectra. The omitted rooms contribute $O(\sqrt\lambda)$; dominated convergence gives total excess $o(\lambda^{D/2})$. Thus both limits transfer with the area replaced by $|\Omega|$, in the finite-type version of [2, Theorem 2.1].

An inner room tube point lost after gluing must have a nearest room boundary point in a window, hence belongs to its perpendicular inward strip. The total area cost is $O(\varepsilon)$ by summable window lengths; added passage strips cost $O(\varepsilon)$ by summable perimeters. The spray's tube function is exactly the pure type $B$ tube function. Writing $d_G(x)=\operatorname{dist}(x,\partial G)$, its limit after normalization is
$$
 \frac{D}{2-D}\sum_{G\in B}\int_G d_G(x)^{D-2}\,dx .
$$
Indeed its unnormalized area integrates $\sum_{\ell_jd_G(x)<\varepsilon}\ell_j^2$ over the two generators. The scale tail is asymptotic to $\frac D{2-D}u^{2-D}$ as $u\downarrow0$ and bounded by $Cu^{2-D}$ for all $u>0$. The resulting dominating function is integrable since $D>1$, and the limit is positive and finite.

The block perimeters, interblock passage edges and baseline, together with $p$, lie in a rectifiable curve of finite length: traverse the baseline with return excursions around each box and passage, of summable lengths. Its $\varepsilon$-neighborhood has area $O(\varepsilon)$ by a length-parametrized cover. An exterior tube point outside that neighborhood lies inside a block, since otherwise a segment to a boundary point in a block crosses its perimeter. In block $n$ the gaps have area $O(M_n^2r_nd_n)$, while for $\varepsilon<d_n$ edge strips and corner disks bound the tube there by $O(M_n^2r_n\varepsilon)$. Boundary from outside the block cannot contribute away from its perimeter neighborhood. Hence the exterior tube area is at most
$$
 C\varepsilon+C\sum_n M_n^2r_n\min(d_n,\varepsilon)
   =O(\varepsilon^\rho),\qquad 2-D<\rho<1,
$$
by $\min(d,\varepsilon)\le d^{1-\rho}\varepsilon^\rho$ and the exponential gaps. This is negligible at order $\varepsilon^{2-D}$ and proves the theorem.

## References
1.  A. M. Caetano, Some domains where the eigenvalues of the Dirichlet Laplacian have non-power second term asymptotic estimates, J. London Math. Soc. **43** (1991), 431–450. [DOI](https://doi.org/10.1112/jlms/s2-43.3.431).
2.  Y. Endo, Counterexamples to the modified Weyl–Berry conjecture on simply connected fractal drums, [arXiv:2612.17027v2](https://arxiv.org/abs/2612.17027v2) (2026).
3.  J. Fleckinger-Pellé and D. G. Vassiliev, An example of a two-term asymptotics for the counting function of a fractal drum, Trans. Amer. Math. Soc. **337** (1993), 99–116. [DOI](https://doi.org/10.1090/S0002-9947-1993-1176086-7).
4.  M. L. Lapidus and C. Pomerance, Counterexamples to the modified Weyl–Berry conjecture on fractal drums, Math. Proc. Cambridge Philos. Soc. **119** (1996), 167–178. [DOI](https://doi.org/10.1017/S0305004100074053).
5.  P. Pollack and C. Pomerance, Eigenvalues of the Laplacian on domains with fractal boundary, Contemp. Math. **731**, AMS (2019), 267–277. [DOI](https://doi.org/10.1090/conm/731/14678).
6.  B. D. Sleeman and H. Chen, On a pair of non-isometric isospectral domains with fractal boundaries and the Weyl–Berry conjecture, Chinese Ann. Math. Ser. B **19** (1998), 9–20. [Journal](https://camath.fudan.edu.cn/cambcn/ch/reader/view_abstract.aspx?file_no=19B102&flag=1).
