# The averaged Mott–Berezinskii law for the one-dimensional Anderson model

Felix Dongting Fei · 17 December 2026

**Concurrent work.** [Sayed Barez, Hexagon 2612.05872v1](https://hexagonmath.org/2612.05872v1), Theorem 1, independently obtains matching orders up to constants under broader full-spectrum localization and stated density hypotheses, including positive temperature. The exact coefficient and joint energy measure in the stated one-dimensional setting are the additional focus of this paper. Our original PDF was publicly available by December 18, 2026, 00:39:57 UTC ([fixed version](https://github.com/felixfei-research/Research/blob/735eca52d3fca7bf2aca922e17e0525fa29aa1f5/physics/mathematical-physics/one-dimensional-anderson-averaged-mott-law/proof.pdf)). We do not claim absolute priority for the overlapping order or the original physics prediction.

## Abstract

For the one-dimensional nearest-neighbor Anderson operator, we prove matching bounds of order
$\nu^2\log^2(1/\nu)$ for the frequency-averaged zero-temperature conductivity at the symmetry center of the disorder law. The disorder density is bounded, compactly supported, symmetric, and bounded below near its center. The upper bound combines two-site spectral averaging with a transfer-matrix estimate for the distance at which two eigenstates can contribute appreciably to a dipole matrix element. The lower bound constructs resonant pairs in boxes and transfers their current matrix elements to the infinite-volume velocity correlation measure. For densities continuous except at finitely many points we obtain the exact averaged coefficient $\pi n_0^2/(6\gamma_0^3)$, where $n_0$ is the density of states and $\gamma_0$ the transfer Lyapunov exponent at the Fermi energy. No pointwise conductivity is asserted.



## Statement and conductivity normalization
Let $(H\psi)(j)=\psi(j-1)+\psi(j+1)+V_j\psi(j)$ on $\ell^2(\mathbb Z)$, where the $V_j$ are independent with a common even density $\rho$. Write $X\delta_j=j\delta_j$, and $J=i[H,X]$, a bounded operator. Throughout, the Fermi energy is zero. Shifting both it and the center of $\rho$ by a common constant gives the identical assertion.

**Theorem 1.**
Suppose $\rho$ is bounded and compactly supported, and $\rho\ge c_0>0$ almost everywhere on $[-r,r]$ for some $r>0$. Let $\Sigma_0$ be the zero-temperature conductivity measure in the normalization of Klein, Lenoble, and Müller. There are $c,C,\nu_0>0$ such that
$$
 c\nu^2\log^2(1/\nu)
 \ \le\ \nu^{-1}\Sigma_0((0,\nu])
 \ \le\ C\nu^2\log^2(1/\nu),
 \qquad 0<\nu<\nu_0.
$$


Let $\Phi$ denote the velocity correlation measure. For real bounded Borel functions $f_\pm$, its product test is $\mathbb E\|f_+(H)Jf_-(H)\delta_0\|^2$ when the test is $f_+^2\otimes f_-^2$. For $0<a<b$, the positive-frequency Kubo identity is
$$
 \Sigma_0((a,b])=\pi\int_{\lambda_+>0>\lambda_-}
 \frac{\mathbf 1_{\{a<\lambda_+-\lambda_-\le b\}}}{\lambda_+-\lambda_-}
 \,\mathrm d\Phi(\lambda_+,\lambda_-).
$$
The identity extends to $a=0$ by monotone convergence. The energy endpoint at zero has zero spectral weight by spectral averaging. We use the localization framework of Klein, Lenoble, and Müller, whose upper bound has three logarithms in dimension one; their Remark~4.10 [4] identifies the extra logarithm and the obstacle to removing it by the finite-volume Minami bound alone. The predicted power and logarithm come from Mott and Berezinskii [1, 2]; Kirsch, Lenoble, and Pastur [3, Sections 3.2 and 4.1] give the resonant-pair conductivity and near-energy correlator formulas in Eqs.~(3.29), (3.31), and (4.4). On converting their normalization and integrating in frequency, the one-dimensional coefficient is the same as in our second theorem. We prove it for the operator and measure of [4] under the stated additional piecewise continuity assumption, not as an independent-pair approximation. We do not assert the existence of a pointwise conductivity density.

## Shared finite-volume inputs
### Localization and removal of two sites
All restrictions below are Dirichlet. We use the finite-interval fractional-moment estimate $\mathbb E|G_I(x,y;z)|^s\le C e^{-c|x-y|}$, for some $0<s<1$, uniformly for $z$ near zero (and almost surely at the real endpoint); see [5, Theorem 4.1 and Section 5]. We also use the Wegner bound $C|I|\,|A|$ for the probability that a finite interval has spectrum in an energy interval $A$.
For a finite interval containing $i<j$, remove these sites, let $D$ denote the depleted Hamiltonian, and let $B$ be the hopping from the two marked sites to the background. Put
$$
 R(z)=(D-z)^{-1},\quad g_k(z)=R(z)B\delta_k,\quad
 S(z)=B^*R(z)B,\quad K(z)=\operatorname{diag}(V_i,V_j)-zI-S(z).
$$
When $z$ avoids the depleted spectrum, the original eigenvectors at $z$ are exactly the lifts of the null vectors of $K(z)$, by the columns $\delta_k-g_k(z)$. Also $K'(z)=-I-B^*R(z)^2B$ for real $z$. For $j-i\ge2$, the cofactor formula gives
$$
 \lvert S_{ij}(z)\rvert=\lvert \det(H_{[i+1,j-1]}-z)\rvert^{-1}.
$$
If the depleted spectrum is separated from zero by $w^{1/2}$, and the box has length $O(\log(1/w))$, the logarithmic derivative of this absolute value for $|z|\le2w$ is $O(w^{-1/2}\log(1/w))$. Thus the absolute value varies by a factor $1+o(1)$ in that window.

### Stubs and transfer coefficients
For a boundary source of a depleted interval, retain its first $m$ sites as a stub, or the whole interval if shorter. Cutting the single remaining bond changes its response column by the product of a full resolvent column at the exterior bond endpoint and a scalar stub resolvent entry connecting the source to the interior endpoint. Hölder's inequality and the fractional-moment estimate give an $s/2$-moment of the change in $\ell^2$ bounded by $Ce^{-cm}$. The same estimate with a polynomial weight of degree one costs at most a factor of the box length. The stub responses themselves have bounded $s$-moments with that translated weight, by summing the exponential fractional moments.

With middle stub length $m$ on each side, the determinant of the middle interval at zero is the coefficient $f^{\mathsf T}T_N\cdots T_1 v$, where $N=j-i-1-2m$, $T_k=\left(\begin{smallmatrix}-V_k&-1\\1&0\end{smallmatrix}\right)$ are the independent unexposed factors, and the vectors absorb the exposed stubs. Both matrices and their inverses have bounded norm, so normalizing $f,v$ adds a deterministic shift $O(m)$ to the logarithm, uniformly given the stub data. The support generates a strongly irreducible semigroup: if a finite nonempty projective set were invariant, the shear $T_aT_b^{-1}$ for distinct $a,b$ would preserve it, forcing the set to consist of the shear fixed point, which $T_a$ does not preserve. Proximality follows since $T_aT_b$ has trace $ab-2<-2$ for support points $a,b$ of opposite signs. There is an exponential moment, and we denote the positive top Lyapunov exponent by $\gamma$. The coefficient local limit theorem of Dinh, Kaufmann, and Wu [7, Theorem B] gives a lower bound $cN^{-1/2}$ for any interval of fixed positive length within $O(\sqrt N)$ of $N\gamma$, uniformly in the unit directions. For upper bounds we use the coefficient moderate local limit and moderate tail theorems of Xiao, Grama, and Liu [8, Theorems 2.1 and 2.2], with the same uniformity.

### Local comparison of smooth spectral functions
For a fixed smooth compactly supported function rescaled to energy width $w$, the expectation of the norm of the error on $\delta_x$ between its full and split functional calculi is $Cw^{-C}e^{-cL}$ when $x$ is at least $L$ sites from the split. Indeed the split-resolvent identity and $\|G(z)\|\le|\operatorname{Im}z|^{-1}$ bound the expected column error by $Ce^{-cL}|\operatorname{Im}z|^{s-2}$. An almost-analytic extension of fixed order at least three can be integrated against this bound; the derivatives of the rescaled function cost only fixed powers of $w^{-1}$. Direct application of the same integration to fractional moments gives $Cw^{-C}e^{-c|x-y|}$ for expected absolute matrix entries in a Dirichlet interval. These comparisons apply to real bounded cutoff functions of $H$ and, by taking the first term on the input and the other term on the output, to matrix elements of two cutoffs with $J$ between them. The discrepancy of the full and split $J$ is supported on cut bonds.

## Lower bound
Put $\Gamma=\log(1/\nu)$, choose $j$ with $|j-\Gamma/\gamma|\le\sqrt\Gamma$, and use $[-L,j+L]$ with $L=\lceil D_0\Gamma\rceil$ for a large fixed $D_0$. Remove $0,j$. We first construct an event of depleted variables, of probability at least $c\Gamma^{-1/2}$, on which
$$
 |S_{kk}(0)|\le r/2,\quad
 \|(1+|X-k|)g_k(0)\|\le M,\quad
 0.30\nu\le |S_{0j}(0)|\le0.32\nu,\quad
 \operatorname{dist}(0,\sigma(D))>\nu^{1/2}.
$$
Take $m=\lceil K_0\log\Gamma\rceil$ for a large fixed $K_0$. The four stubs are disjoint, and their response laws viewed from their boundary are identical. A stub diagonal response and its weighted response norm have jointly the symmetry that negates the diagonal and fixes the norm: alternate the signs on the sites after replacing all potentials by their negatives. On an event of stub probability at least $1/2$, the weighted norm is bounded by a fixed $M_0$, hence so is the diagonal. Partition the allowed diagonal range into a fixed symmetric family of bins of width at most $r/4$. If $p_b$ is the probability of a weighted-good response in bin $b$, the probability of opposite good bins for a pair of independent stubs is $\sum_b p_b^2$, bounded below independently of $m$. Pair the two stubs adjacent to each marked site. The diagonal sums then have magnitude at most $r/4$, and the norm of each combined column is bounded.

Conditional on these stubs, the connector interval prescribes a fixed-length log-determinant interval at $\Gamma+O(1)$, within $O(\sqrt\Gamma)$ of the normalized product mean even accounting for the $O(m)$ shift. The local limit lower bound applies uniformly. The unconditional probability of violating the stub approximation at either marked site, in weighted norm by a fixed tolerance, is $o(\Gamma^{-1/2})$ by taking $K_0$ large. The probability of violating the depleted spectral gap is $O(\Gamma\nu^{1/2})$ by Wegner. Subtracting these two unconditional probabilities gives the stated good event with a fixed $M$; no conditional independence of these errors is needed.

Given this background, independently tune the two potentials to within $0.01\nu$ of $S_{kk}(0)$, at conditional probability at least $c\nu^2$. For $|z|\le\nu$, the resolvent identity gives $g_k(z)-g_k(0)=zR(z)g_k(0)=O(\nu^{1/2})$ in norm and $O(\Gamma\nu^{1/2})$ in translated weighted norm. Consequently $-C_M I\le K'(z)\le-I$, and the connector remains within $[0.29\nu,0.33\nu]$ in absolute value. The Schur matrix is positive definite at $-0.4\nu$ and negative definite at $0.4\nu$; both diagonals have magnitude at most $0.11\nu$ if $|z|\le a\nu$, $a=0.1/C_M$, so its determinant is negative there. Its eigenvalues decrease strictly, giving exactly two roots in $[-\nu,\nu]$, one in each of $\pm[a\nu,0.4\nu]$. At both roots each component of the normalized two-site null vector has magnitude bounded below, because the connector is bounded below by $0.29\nu$ and both diagonals are $O(\nu)$. Lifting to normalized physical eigenvectors changes these site amplitudes by at most a fixed factor.

To estimate the dipole between the eigenvectors, write $u_k(z)=\delta_k-g_k(z)$. For distinct $k,l\in\{0,j\}$, split space at the midpoint to get $|\langle u_k(E_-),u_l(E_+)\rangle|\le C/j$, from the bounded translated weighted norms. Also $\langle u_k(E_-),Xu_l(E_+)\rangle=l\langle u_k(E_-),u_l(E_+)\rangle+O(1)$. Thus only the term $k=l=j$ grows with $j$; its overlap is at least $1-o(1)$ by energy continuity and $\|u_j\|\ge1$. The two site coefficients at $j$ are bounded below in absolute value, so the absolute dipole is at least $cj$. The finite-volume commutator yields a current matrix element at least $c\nu j$.

Use cutoffs $f_\pm$ equal to one on the two root windows and supported in $\pm[a\nu/2,0.45\nu]$. Exactly one eigenpair contributes to $\langle\delta_j,f_+(H_\Lambda)J_\Lambda f_-(H_\Lambda)\delta_0\rangle$ on the constructed event; the modulus is at least $c\nu j$, including the two endpoint amplitudes. Its probability is at least $c\nu^2/\sqrt\Gamma$. By the smooth comparison and Markov's inequality, the probability that the corresponding infinite-volume matrix element differs by $c\nu j/2$ is $o(\nu^2/\sqrt\Gamma)$ for large fixed $D_0$. Summing the squares in the infinite-volume velocity correlation over the $\asymp\sqrt\Gamma$ choices of $j$ gives at least $c\nu^4\Gamma^2$. The supports cross zero and have frequency below $\nu$, so the Kubo weight is at least $\pi/\nu$. Dividing once more by $\nu$ proves the lower bound.

## Upper bound
Let $w=\nu2^{-l}$, $l\in\mathbb Z_{\ge0}$, and put $\Gamma=\log(1/w)$. The part of the shell $w/2<\lambda_+-\lambda_-\le w$ crossing zero is covered by two pairs of smooth cutoffs in $[-2w,2w]$ with separated supports of distance at least $w/16$: either $\lambda_+\ge w/4$ or $-\lambda_-\ge w/4$. Each cutoff is one on its rectangle and takes values in $[0,1]$. For each pair use $\Lambda=[-L,L]$, $L=\lceil D_0\Gamma\rceil$, and $F_\Lambda=f_+(H_\Lambda)J_\Lambda f_-(H_\Lambda)$. For $|x|\le L/4$, the squared norm $\mathbb E\|F_\Lambda\delta_x\|^2$ differs from its infinite-volume value by $O(w^5)$ with $D_0$ sufficiently large. For the output cutoff, expand $J_\Lambda f_-(H_\Lambda)\delta_x$ into sites: sites in the inner half have the column comparison, and all others have exponentially small expected coefficients by the direct entry bound. For the input cutoff use the column comparison at $x$, and the cut-bond current error uses the direct entry bound. Covariance allows averaging over the inner quarter and bounding by the full positive trace. The commutator bounds the trace by $Cw^2 T$, where $T$ is the sum of squared dipoles over separated panel eigenpairs. It remains to show $\mathbb E T\le C|\Lambda|w^2\Gamma^2$.

### Two-site conditional estimate
Choose real orthonormal eigenvectors and, for a pair of distinct eigenvalues, set $a=\psi_\alpha(i)\psi_\beta(j)$, $b=\psi_\alpha(j)\psi_\beta(i)$. Orthogonality gives the identity
$$
 |\langle\psi_\alpha,X\psi_\beta\rangle|^2
 =-\sum_{i<j}(j-i)^2ab .
$$
For $J_0=[-2w,2w]$, Cauchy–Binet identifies the sum of $(a-b)^2$ over unordered pairs in $J_0$ with the determinant of the two-site compression of the spectral projection. The compressed projection is bounded in positive order by $Cw$ times the compression of $\operatorname{Im}(H_\Lambda-iw)^{-1}$; the determinant is increasing under this order. Minami's two-site determinant integration [6, Lemma 2] therefore bounds the conditional expectation of the pair sum by $Cw^2$ with all variables except $V_i,V_j$ fixed. In particular the conditional estimate may be multiplied by any nonnegative function of the depleted background. Always $(-ab)_+\le(a-b)^2/4$.

Write $d=j-i$. For $d\le2m+2$ with $m=\lceil K_0\log\Gamma\rceil$, the trivial determinant bound costs $Cw^2\sum_{d\le2m+2} d^2=O(w^2\Gamma^2)$ for each $i$. Otherwise let $Z$ be one plus the sum of squared norms of the four stub responses, so $\mathbb E Z^p\le C$ for some $p>0$. The depleted spectral gap or the stub approximation fails with probability $O(\Gamma^{-A})$ for arbitrary fixed $A$ by choosing $K_0$ large. On the complement, with $g=|S_{ij}(0)|$, the shared Schur estimates give $-CZ I\le K'(z)\le-I$ and $g/2\le |S_{ij}(z)|\le2g$ in $J_0$. If two separated roots occur, the lower Schur eigenvalue vanishes first and the upper vanishes later. When the first vanishes, the other eigenvalue has magnitude at least $2|S_{ij}|\ge g$. Since their energy separation is $O(w)$, necessarily $g\le Cw Z$.

In addition, if $g/w$ is sufficiently small, each site diagonal has magnitude $\ge c w$ at at least one of the two roots by its monotone decrease and the separation. The two large diagonals cannot occur at the same root: the two null-vector equations would force each component to be a strict fraction of the other. They therefore occur at opposite roots. Applying the two equations gives either $|a|\le C(g/w)^2 |b|$, or the reverse inequality with $a,b$ exchanged. Using the trivial bound when $g/w$ is not small, this yields
$$
 (-ab)_+\le C\min\{1,(g/w)^2\}(a-b)^2.
$$
The combination with the conditional determinant bound yields, before multiplying by $d^2$, the bound
$$
 Cw^2\left(\Gamma^{-A}+
 \mathbb E\left[\min\{1,(g/w)^2\}\mathbf 1_{\{g\le C w Z\}}\right]\right).
$$

### Summing over distance rather than volume
Let $k=\lfloor\log(g/w)\rfloor$. Negative bins have weight at most $Ce^{2k}$; positive bins force $Z\ge c e^k$, with probability at most $Ce^{-pk}$. Bins $|k|>K_1\log\Gamma$ altogether cost $O(\Gamma^2)$ after the sum over distances with weights $d^2$, by choosing $K_1$ large. A bounded factor norm excludes $d\le c_1\Gamma$ from the retained bins if $c_1$ is sufficiently small. For $c_1\Gamma<d\le 2L$, condition on the stubs. The normalized independent product has length $d-1-2m$, and the log-determinant interval corresponding to $k$ has length one and center $\Gamma+O(\log\Gamma)$, including the stub renormalization. The coefficient moderate local limit for $|\Gamma-\gamma d|\le\Gamma^{2/3}$ bounds its conditional probability by
$$
 b_d=C\Gamma^{-1/2}\exp[-c(\Gamma-\gamma d)^2/\Gamma].
$$
Here the $O(\log\Gamma)$ shift is absorbed in the Gaussian envelope and the Cramér correction is absorbed by reducing the Gaussian exponent. Otherwise the bin forces a deviation of at least $\Gamma^{2/3}/2$; the two moderate tail bounds at that threshold give $b_d=Ce^{-c\Gamma^{1/3}}$. Thus $\sum_d b_d=O(1)$ uniformly. Crucially the event $Z\ge c e^k$ is measured by the same exposed stubs, so the positive-bin estimate is $Cb_d e^{-pk}$, rather than the minimum of two unrelated bounds; negative bins cost $C b_d e^{2k}$. Summing gives $O(\Gamma^2)$ with the factor $d^2$, proving the trace bound. The Kubo weight on the shell is at most $2\pi/w$; hence its mass is $O(w^3\Gamma^2)$. Summing the shells and dividing by $\nu$ proves the upper bound.

## The exact averaged coefficient

**Theorem 2.**
Assume in addition that $\rho$ is continuous away from finitely many discontinuities. Let $\gamma_0$ be the top transfer Lyapunov exponent at zero and $n_0$ the continuous density of states at zero. Then $n_0>0$ and
$$
 \lim_{\nu\downarrow0}
 \frac{\Sigma_0((0,\nu])}{\nu^3\log^2(1/\nu)}
 =\frac{\pi n_0^2}{6\gamma_0^3}.
$$
On the open half-plane $x>y$ the rescaled velocity correlation measures converge vaguely:
$$
 \frac{\Phi(\nu\,\mathrm d x,\nu\,\mathrm d y)}{\nu^4\log^2(1/\nu)}
 \ \longrightarrow\ \frac{n_0^2}{2\gamma_0^3}(x-y)^2\,\mathrm d x\,\mathrm d y .
$$


### Exact trace comparison and retained site pairs
Test with smooth cutoffs $f_\pm(z/\nu)$ with fixed compact supports, the plus support strictly above the minus support. We do not require that they cross zero. Write $\Gamma=\log(1/\nu)$, and now take $\Lambda=[-L,L]$ with $L=\lceil\Gamma^q\rceil$, $q>3$. The infinite correlation equals the expected finite squared Hilbert–Schmidt trace per site, up to $o(\nu^4\Gamma^2)$. Indeed the column comparison applies uniformly outside a boundary strip of width $O(\Gamma)$. For each boundary site compare instead to the intersection of $\Lambda$ with an interval of radius $D_0\Gamma$ around that site. Original boundaries remain untouched; newly cut edges are far away. In that small box the expected squared Hilbert–Schmidt norm is $O(\nu^4\Gamma^4)$: the factor $\nu^2$ is from the commutator, the square of a dipole is bounded by $C\Gamma^2$, and Minami gives $O(\nu^2\Gamma^2)$ for the ordered pair count. After the factor $O(\Gamma/L)$, the strip is negligible. The infinite trace per site is already $O(\nu^4\Gamma^2)$ by the preceding separated-panel argument, which does not use opposite signs.

In the spatial identity retain pairs $i<j$ with $|j-i-\Gamma/\gamma_0|\le R\sqrt\Gamma$, $|\log(|S_{ij}(0)|/\nu)|\le M$, and translated response norms with weight $(1+|X-k|)^2$ bounded by $M$. We use compact cutoff factors between zero and one for the log connector and stub norms, tending to one as $M\to\infty$. Require the depleted spectral gap at least $\nu^{1/2}$ and stub approximation to any fixed inverse-polynomial accuracy. All probabilities for a failed gap or comparison are $O(\Gamma^{-A})$ for arbitrary prescribed $A$, with $m=\lceil K_0\log\Gamma\rceil$ sufficiently large, even in this polynomial-sized box. This uses the weighted stub estimate with the weight bounded by $O(\Gamma^{2q})$ and the Wegner bound on the full box. Such bad events can be discarded in the conditional determinant estimates.

With the squared current energy factor included, the total omitted *positive* part is bounded by $|\Lambda|\nu^4\Gamma^2$ times a quantity tending to zero in the successive limits $\nu\downarrow0$, $M,R\to\infty$. To see this, the retained connector bins and $d$ between fixed multiples of $\Gamma$ have the same Gaussian envelope $b_d$. Outside the distance window its summed mass tends to zero as $R\to\infty$. For $d\ge C\Gamma$ and $C$ sufficiently large, the normalized mean differs from the connector bin by at least $c d$; use the moderate tail at deviation $d^{2/3}$, bounded by $C e^{-c d^{1/3}}$. Short distances $d\le2m+2$ cost $O((\log\Gamma)^3)=o(\Gamma^2)$ and the rest of $d\le c\Gamma$ cannot occur in retained bins. For the remote bins $|k|>K_1\log\Gamma$, increase $K_1$ to absorb the polynomial box size. At fixed large $M$, the remaining large log bins are then summable through $e^{2k}$ and $e^{-pk}$ times $b_d$, as before. To exclude large weighted stub norms, first truncate the log bins and then use the uniform positive moment of the weighted norms, with the $b_d$ bound conditional on the stubs. These arguments involve only the positive part, not a bound on $|ab|$ by a determinant.

### Recovering the signed trace
Call a spectral pair activated if some retained site pair contributes with nonzero cutoff. On such a site pair write $u_k=\delta_k-g_k(0)$, $k=i,j$. The two Schur roots are separated by at least $c\nu$, the connector is $\asymp_M\nu$, and all Schur entries at either root are $O_M(\nu)$. The last fact follows since both branches cross zero within a window of size $O(\nu)$ and have bounded speed on the retained event. Thus all four normalized physical site coefficients have absolute values bounded below. Their signed products at the two sites have opposite signs: the null eigenvectors belong to the lower and upper branches of real symmetric two-by-two matrices with a connector of fixed nonzero sign. The site wedge $(a-b)^2$ is then bounded below by a positive constant depending on the compact controls.

Set $h_x=\psi_-(x)\psi_+(x)$. Using the two Schur lifts gives $h=A_i u_i^2+A_j u_j^2+e$, $A_i A_j<0$, with
$$
 \sum_x |e_x|=O_M(d^{-2})+\operatorname{poly}(\Gamma)\nu^{1/2},
 \qquad
 \sum_x |x-i|^2 |e_x|=O_M(1)+\operatorname{poly}(\Gamma)\nu^{1/2}.
$$
Indeed $\sum|u_i u_j|\le C_M d^{-2}$ by splitting at the midpoint; its second moment about $i$ is bounded by weighted Cauchy–Schwarz. The use of $z=0$ rather than the root costs only the stated exponentially small term times a polynomial, by the gap and the resolvent identity. The positive and negative parts of the two-square term are bounded by the respective single lumps, each with bounded second moment about its own center, so their within-sign pair distance squares have bounded sum. Including $e$ preserves this conclusion: the total absolute second moment around $i$ of the two lumps is $O_M(d^2)$, and it is multiplied by the $O_M(d^{-2})$ mass error in the mixed term. Consequently the total contribution of same-sign products $(h_xh_y)_+$, weighted by $(x-y)^2$, is $O_M(1)$ for each activated pair.

The expected number of activated pairs is at most $C_M$ times the expected sum of the wedges over the indicators of site pairs whose compact cutoff is nonzero, with no cutoff amplitude in that wedge sum. This is $O_M(|\Lambda|\nu^2)$ by the conditional Minami bound and the stub-conditioned connector envelope, including the spatial sum. After the velocity factor $O(\nu^2)$, same-sign errors are $O_M(|\Lambda|\nu^4)$, negligible on the required scale. Unactivated spectral pairs have nonnegative full dipoles and can be discarded for the lower bound. For the upper bound simply discard all negative terms and apply the omitted positive control. This proves that the signed trace has the same limit as the retained site-pair calculation below.

### Two-level coefficient and averaging
For a retained background put $A_k=1+\|g_k(0)\|^2$, $e_k=(V_k-S_{kk}(0))/(\nu A_k)$, and $\tau=|S_{ij}(0)|/(\nu\sqrt{A_i A_j})$. The two scaled eigenvalues are uniformly approximated by the ordered eigenvalues $x>y$ of the matrix with diagonal $e_i,e_j$ and off-diagonal of magnitude $\tau$. Indeed the diagonal Schur Taylor remainder is $O_M(\nu^{3/2})$, using the same gap and column norm bound; the connector variation is $o(\nu)$ by the determinant formula. The Gram matrix of the lifted columns is $\operatorname{diag}(A_i,A_j)+o(1)$ by the weighted localization of the two columns. The separated supports ensure stability of both eigenvectors, and when both roots are in the test supports the scaled $e_k$ lie in a fixed compact set. In this approximation the product $-ab$ equals $\tau^2/[(x-y)^2 A_i A_j]$; this is the identity for squared mixing of a real symmetric matrix of size two. The current energy factor cancels $(x-y)^2$, and the change of variables $dV_i\,dV_j=\nu^2 A_i A_j\,de_i\,de_j$ cancels the two slopes. Thus the conditional contribution divided by $\nu^4$ converges uniformly on compact controls away from density discontinuities to
$$
 \rho(S_{ii}(0))\rho(S_{jj}(0))\,F(\tau),\qquad
 F(\tau)=\int_{\mathbb R^2}\tau^2 f_+(x)^2 f_-(y)^2\,\mathrm d e_i\,\mathrm d e_j .
$$
Compact smooth cutoffs allow this expression through moving test-support edges. The approximation does not require replacing $S_{kk}(0)$ by its stub value to accuracy $o(\nu)$: first perform the exact tuning change of variables, then replace in the density factor and slopes. Exclude an $\eta$-neighborhood of each discontinuity before using uniform continuity; the stub-conditioned $b_d$ estimate and the concentration bound below give vanishing cost when $\eta\downarrow0$.

Conditional on the four stubs, use the coefficient local limit theorem on the compact variable $s=\log(|S_{ij}(0)|/\nu)$. Its limiting density factor in the distance window is
$$
 G_\Gamma(d)=(2\pi d\sigma^2)^{-1/2}
       \exp[-(\Gamma-d\gamma_0)^2/(2d\sigma^2)],
$$
where $\sigma^2>0$ is the transfer variance. The $O(\log\Gamma)$ shifts in target and product length do not change this leading factor uniformly on the window. For fixed compact controls all conditional tuning errors are $o(\nu^4)$ uniformly away from the density discontinuities, and are supported in a compact connector bin. In the distance window the bin has probability $O_R(\Gamma^{-1/2})$; therefore the per-distance error after averaging is $o(\nu^4\Gamma^{-1/2})$, not merely $o(\nu^4)$. The weighted integrand $F(e^s/\sqrt{A_iA_j})$, with compact cutoffs, is covered uniformly by fixed interval partitions and equicontinuity. Away from $O(m)$ sites near the true box ends, all four stubs have the same length and their laws are independent; the end site contribution is negligible by the uniform upper estimate. By nesting stubs and using the real-axis resolvent comparison with bounded positive moment, the response columns converge in probability, as do their weighted norms. Then remove the compact cutoffs by the previously established upper-tail control. Shifting $s$ by $-\tfrac12\log(A_i A_j)$ converts its unrestricted integral into $\int_0^\infty F(\tau)\,\mathrm d\tau/\tau$, independent of the random slopes. The two independent endpoint density expectations are each $n_0$, as shown below. Counting each unoriented site pair once gives $(|\Lambda|-d)/|\Lambda|\to1$, and the limiting Riemann sum is
$$
 \lim_{R\to\infty}\lim_{\Gamma\to\infty}\Gamma^{-2}
 \sum_{|d-\Gamma/\gamma_0|\le R\sqrt\Gamma} d^2G_\Gamma(d)=\gamma_0^{-3}.
$$
For example, setting $u=(d-\Gamma/\gamma_0)/\sqrt\Gamma$ gives Gaussian mass $1/\gamma_0$, while $d^2/\Gamma^2\to1/\gamma_0^2$.

### Density of states and limiting measure
Single-site spectral averaging gives the finite-volume local density at energy $E$ as the expectation of $\rho(E+s_{\mathrm l}(E)+s_{\mathrm r}(E))$, with $s_{\mathrm l},s_{\mathrm r}$ the real boundary Green functions (absent terms are zero). In fact, conditional on the other sites, the eigenvalue equation for the variable site is $V=E+s_{\mathrm l}(E)+s_{\mathrm r}(E)$; its derivative is the reciprocal squared site amplitude, which cancels this weight in the local spectral measure. Exceptional poles do not affect the energy integral. The resulting finite-stub expectation converges locally uniformly to the corresponding two half-line expectation. For this conclusion the finite-to-longer-stub fractional-moment estimate is uniform in $E$. Each boundary Green variable equals $(V-E-a_{\rm tail})^{-1}$. On $|a_{\rm tail}|\le B$, compact support and bounded $E$ bound its magnitude away from zero; the reciprocal map on the permitted range gives a density bounded by a constant depending on $B$. The discarded tail tends uniformly to zero by fractional moments. Thus each boundary variable, and the sum of the independent boundary variables, has a uniformly vanishing concentration function. This controls the excluded discontinuity neighborhoods and permits the local uniform passage to the long-stub limit. For a fixed stub the expectation is continuous in $E$ by resolvent continuity off the almost-sure absence of any pole at the chosen $E$, and the concentration bound. Finally, finite local spectral measures converge weakly to the infinite one, so this limit is the continuous density of states. The symmetry/bin pairing argument applied to the two independent half-line boundary variables gives positive probability that their sum lies within the density-lower interval; hence $n_0>0$.

Change variables from $(e_i,e_j)$ to $(x,y)$ at fixed $\tau$; for $\Delta=x-y>0$ the sum over the two signs of $e_i-e_j$ of the Jacobian is $2\Delta/\sqrt{\Delta^2-4\tau^2}$ on $0<\tau<\Delta/2$. Therefore
$$
 \int_0^{\Delta/2}\frac{2\tau\Delta}{\sqrt{\Delta^2-4\tau^2}}\,\mathrm d\tau
 =\frac{\Delta^2}{2}.
$$
Combining the signed trace, distance sum and density factors gives the stated velocity limit on separated smooth tensor tests. Finite tensor approximation and the separated-window uniform mass bound extend it to compactly supported continuous tests off the diagonal. To recover conductivity, first integrate over $x>0>y$, $\delta\le x-y\le1$, using the continuous limit and its null boundary. The preceding dyadic estimate controls the removed $\Delta<\delta$ contribution with normalized limsup $O(\delta^3)$. The Kubo weight is $\pi/\Delta$ after scaling and $\int_{x>0>y,\ \Delta\le1}\Delta\,dx\,dy=1/3$. This yields the stated coefficient.

## References

1. N. F. Mott, Conduction in non-crystalline systems. IV. Anderson localization in a disordered lattice, *Philosophical Magazine* **22** (1970), 7–29.

2. V. L. Berezinskii, Kinetics of a quantum particle in a one-dimensional random potential, *Soviet Physics JETP* **38** (1974), 620–627.

3. W. Kirsch, O. Lenoble, and L. Pastur, On the Mott formula for the a.c. conductivity and binary correlators in the strong localization regime of disordered systems, *J. Phys. A* **36** (2003), 12157–12180. [arXiv:math-ph/0307034](https://arxiv.org/abs/math-ph/0307034).

4. A. Klein, O. Lenoble, and P. Müller, On Mott's formula for the ac-conductivity in the Anderson model, *Ann. of Math.* **166** (2007), 549–577. [arXiv:math-ph/0508007v2](https://arxiv.org/abs/math-ph/0508007v2).

5. E. Hamza, R. Sims, and G. Stolz, A note on fractional moments for the one-dimensional continuum Anderson model, *J. Math. Anal. Appl.* **365** (2010), 435–446. [arXiv:0907.4771](https://arxiv.org/abs/0907.4771).

6. N. Minami, Local fluctuation of the spectrum of a multidimensional Anderson tight binding model, *Comm. Math. Phys.* **177** (1996), 709–725.

7. T.-C. Dinh, L. Kaufmann, and H. Wu, Berry–Esseen bound and local limit theorem for the coefficients of products of random matrices, *J. Inst. Math. Jussieu* **23** (2024), 705–735. [arXiv:2110.09032](https://arxiv.org/abs/2110.09032).

8. H. Xiao, I. Grama, and Q. Liu, Moderate deviations and local limit theorems for the coefficients of random walks on the general linear group, *Stochastic Process. Appl.* **158** (2023), 103–133. [arXiv:2209.04628](https://arxiv.org/abs/2209.04628).
