# Two thresholds for fractional Sobolev distance on the Virasoro–Bott circle group

Felix Dongting Fei · December 17, 2026


For the real-centered Virasoro–Bott extension of smooth circle diffeomorphisms, the right-invariant inhomogeneous $H^s\oplus\mathbb R$ length pseudometric vanishes identically for $0\le s\le 1/2$, agrees with base distance and collapses exactly the center fibers for $1/2<s<3/2$, and separates points for $s\ge 3/2$. Exact high-frequency holonomy loops give the central collapse, and a critical Fourier transport bound gives separation at the endpoint.



Let $x\in\mathbb R/(2\pi\mathbb Z)$, and let $G=\mathrm{Diff}_+^\infty(S^1)$. Write $\mathrm{Vir}=G\times\mathbb R$ with product
$$
 (\phi,A)(\psi,B)=(\phi\circ\psi,A+B+c(\phi,\psi)),\qquad
 c(\phi,\psi)=\tfrac12\int_{S^1}
       \log(\phi'\circ\psi)\,\partial_x\log\psi'\,dx .
$$
At the identity use the squared norm $\|u\|_{H^s}^2+a^2$, with the Fourier inhomogeneous Sobolev norm, and extend by right translation. Let $d_s$ be the length pseudometric, using piecewise smooth paths; let $d_s^G$ be its ordinary $H^s$ counterpart on $G$.

The $s=0$ Virasoro–Bott result and short central holonomy constructions are due to Bauer, Bruveris, Harms and Michor [1]. Their fractional-base paper [2, §6] proposed extending the fractional result to the central extension; the point-separation question also appears in [3, Remark 7.11 and p. 23]. The base circle threshold at $1/2$ is known [2, 4, 5]. Here the issue is the additional central threshold, not the base distance or a result on geodesic completeness.

**Theorem.**
For $s\ge0$, the following hold.

- If $0\le s\le1/2$, $d_s$ vanishes identically.
- If $1/2<s<3/2$, then
$d_s((\phi,A),(\psi,B))=d_s^G(\phi,\psi)$.
The zero-distance classes are precisely the fibers over $G$.
- If $s\ge3/2$, then $d_s$ is point-separating.



## Exact central increments below the critical index
Put $u=\phi_t\circ\phi^{-1}$ and $\ell=\log\phi'$. Differentiating right multiplication by the frozen inverse in the displayed product yields the central right velocity
$$
\tag{1}
 a=A'-\tfrac12\int_{S^1}\ell_t\ell_x\,dx .
$$
Indeed $\log((\phi^{-1})')=-\ell\circ\phi^{-1}$, so changing variables back by $\phi$ yields the stated minus sign. Thus projection is length-contracting and every base path admits a horizontal lift, with $a=0$ and with unchanged length.

For integer $n\ge1$, set $\phi_{r,\theta}(x)=x+r\cos(nx-\theta)$ in lifts to the line, with $nr<1/2$. Starting at $\mathrm{id}$, ramp $r$ from zero to $r_n$, hold $r_n$ while $\theta$ increases from zero to $2\pi$, and undo the ramp. The radial legs have canceling increments in (1). With $\delta=nr_n$ and $f_\delta(z)=\log(1-\delta\sin z)$, the angular leg has $\ell=f_\delta(nx-\theta)$, so its central increment for the horizontal lift is
$$
 -\pi n\int_0^{2\pi}(f_\delta'(z))^2\,dz .
$$
The integral is continuous from zero and is at least $c\delta^2$ for $0\le\delta\le1/2$ since $f_\delta'=-\delta\cos z/(1-\delta\sin z)$. Given a fixed prescribed nonzero center displacement, the intermediate value theorem supplies an exact choice $\delta_n=O(n^{-1/2})$ for large $n$, and reversal of the angular leg supplies the desired sign. The zero displacement needs no loop.

For $v=\phi_t$ on these legs, $\|\partial_x^jv\|_\infty\le C n^j(|r'|+r|\theta'|)$ for $j\le2$. The derivative of $\phi$ is bounded above and away from zero, and $\|\phi''\|_\infty\le C n$. The chain rule for $u=v\circ\phi^{-1}$ therefore gives the same bounds in $L^2$ for $j=0,1,2$ with new constants. Fourier interpolation gives $\|u\|_{H^s}\le C_sn^s(|r'|+r|\theta'|)$ for $0\le s\le2$. The horizontal length is consequently $O(n^sr_n)=O(n^{s-3/2})$. The concatenation may equivalently be smoothly reparametrized with zero speed at the joints.

For $s<3/2$, any central displacement thus has zero distance. Lift a nearly optimal base path and append a right-translated loop correcting its central endpoint. Together with length contraction this proves $d_s=d_s^G$ after projection. The known base result gives the first two assertions; for $s>1/2$ the base distance separates points by the Sobolev embedding $H^s\hookrightarrow L^\infty$ and the resulting bound on pointwise displacement.

## A critical estimate for the center
Take a path from $(\mathrm{id},0)$ and set $b=\ell\circ\phi^{-1}$. Differentiating the identities $b\circ\phi=\ell$ and $\phi_t=u\circ\phi$ gives
$$
\tag{2}
 b_t+ub_x=u_x,\qquad b(0)=0,\qquad
 \int_{S^1}\ell_t\ell_x\,dx=\int_{S^1}u_xb_x\,dx.
$$
On the circle, put $\Lambda=|D|$. For any real smooth $u,b$,
$$
\tag{3}
 |\operatorname{Re}\langle\Lambda b,u b_x\rangle|
 \le C\|u\|_{\dot H^{3/2}}\|b\|_{\dot H^{1/2}}^2 .
$$
To prove this, write the Fourier sum with coefficient $i|k|l$ multiplying $\overline{b_k}u_{k-l}b_l$. Average with its conjugate, interchanging $k,l$, to get $i(|k|l-|l|k)/2$. Same-sign and zero indices vanish. For $k>0,l=-j<0$, inserting the $\dot H^{1/2}$ weights leaves a matrix proportional to $\sqrt{kj}\,u_{k+j}$; the other quadrant uses negative modes. Its squared Hilbert–Schmidt norm is bounded by
$$
 \sum_{N\ge2}|u_N|^2\sum_{k=1}^{N-1}k(N-k)
   \le C\sum_{N\ge2}N^3 |u_N|^2 .
$$
Cauchy–Schwarz establishes (3), with the negative modes included.

Since $\|u_x\|_{\dot H^{1/2}}=\|u\|_{\dot H^{3/2}}$, the energy estimate for (2), applied to a regularized square root at zero and then passed to the limit, gives
$$
 \|b(t)\|_{\dot H^{1/2}}\le C U(t)e^{CU(t)},\qquad
 U(t)=\int_0^t\|u\|_{\dot H^{3/2}}\,dt .
$$
Also $|\int u_x b_x|\le C\|u\|_{\dot H^{3/2}}\|b\|_{\dot H^{1/2}}$ by Fourier Cauchy–Schwarz. If $L$ is the path length at $s=3/2$, then $U(T)\le L$ and $\int|a|\le L$, so (1) yields
$$
 |A(T)|\le L+C L^2 e^{CL}.
$$
A nonzero pure central element cannot be reached by paths of arbitrarily small length. Nontrivial projections are already separated by the base distance, and right invariance handles general pairs. Norm monotonicity proves the assertion for $s>3/2$ as well. No differentiability of a Sobolev manifold at the critical exponent is used.

## References
1.  M. Bauer, M. Bruveris, P. Harms and P. W. Michor, Vanishing geodesic distance for the Riemannian metric with geodesic equation the KdV-equation, Ann. Global Anal. Geom. **41** (2012), 461–472. [arXiv:1102.0236v3](https://arxiv.org/abs/1102.0236v3).
2.  M. Bauer, M. Bruveris, P. Harms and P. W. Michor, Geodesic distance for right invariant Sobolev metrics of fractional order on the diffeomorphism group, Ann. Global Anal. Geom. **44** (2013), 5–21. [arXiv:1105.0327v3](https://arxiv.org/abs/1105.0327v3).
3.  M. Bauer, M. Bruveris and P. W. Michor, Overview of the geometries of shape spaces and diffeomorphism groups, J. Math. Imaging Vis. **50** (2014), 60–97. [arXiv:1305.1150v3](https://arxiv.org/abs/1305.1150v3).
4.  M. Bauer, P. Harms and S. C. Preston, Vanishing distance phenomena and the geometric approach to SQG, [arXiv:1805.04401](https://arxiv.org/abs/1805.04401).
5.  R. L. Jerrard and C. Maor, Geodesic distance for right-invariant metrics on diffeomorphism groups: critical Sobolev exponents, Ann. Global Anal. Geom. **56** (2019), 351–360. [arXiv:1901.04121v2](https://arxiv.org/abs/1901.04121v2).

6. S. Nag, On the tangent space to the universal Teichmüller space, Ann. Acad. Sci. Fenn. Ser. A I Math. 18 (1993), 377–393, [Eq. (52)](https://www.acadsci.fi/mathematica/Vol18/nag.pdf#page=16), related off-diagonal Fourier matrix.
7. Y. Shen and S. Tang, Weil–Petersson Teichmüller space II: smoothness of flow curves of $H^{3/2}$-vector fields, [Theorems 1.2–1.3](https://arxiv.org/html/1801.10361v3), critical log-derivative flow framework.

The December 24 clarification credits these prior structures; the new result is the quantitative displacement of the Bott center and exact sharp central threshold.
