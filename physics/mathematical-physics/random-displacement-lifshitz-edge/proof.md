# Lifshitz tails and Poisson edge statistics for the continuum random displacement model

**Felix Dongting Fei**  
December 24, 2026 (revised; original manuscript December 17, 2026)

**Abstract.** We study the lower spectral edge of the bounded continuum random displacement model in dimensions \(d\ge2\). We first prove two-sided Lifshitz bounds for full corner support, then identify the leading rate for slowly varying corner costs and a different nonlinear variational rate for regularly varying thin-corner costs. For slowly varying costs we also obtain joint logarithmic asymptotics for fixed low ranks in a dilated Dirichlet box. Finally, in either of the two exact-rate regimes, the lowest Dirichlet eigenvalues unfolded by the integrated density of states and their macroscopic centres converge jointly to a simple marked Poisson process. The slowly varying case includes positive atoms at every corner; the single-site potential need not have fixed sign.

Parts I–IV give the low-energy estimates used in Part V. The exact rate in Part II and the two-level bound in Part IV are used for slowly varying corner costs. Part III supplies the exact rate for thin corners; the corresponding two-level bound is proved in Part V. Part V uses a switch for positive ground states, not an eigenvalue comparison at all ranks or spectral localization on a fixed energy interval. Notation and equation numbers are local to each part unless another part is named.

## Part I: Lifshitz tails for the multidimensional random displacement model: the cost of all corners

### Statement and scope

Fix $d\ge 2$, $0<r<1/4$, $a_*=1/2-r$, $G=[-a_*,a_*]^d$, $\mathcal C=\{-a_*,a_*\}^d$, and $B=2^d$. Let $q$ be real, smooth on $\mathbb R^d$, even separately in each variable, and supported in $[-r,r]^d$. For $Q=(-1/2,1/2)^d$ put

$$
e(a)=\lambda_1^N(-\Delta+q(\cdot-a);Q),\qquad a\in G .
$$

Assume $e(\cdot)$ is not identically zero. No sign condition on $q$ is imposed. The displacement vectors are i.i.d. of law $\mu$ with $\mathcal C\subseteq\operatorname{supp}\mu\subseteq G$. No density or coordinate independence within a vector is required. Let

$$
H_\omega=-\Delta+\sum_{i\in\mathbb Z^d}q(\cdot-i-\omega_i),\qquad
E_0=\inf\sigma(H_\omega)\quad\text{a.s.}
$$

Write $N$ for the right-continuous IDS per unit volume counting energies at most its argument. With closed Euclidean balls define, for $0<s<a_*$,

$$
p_c(s)=\mu(\overline B(c,s)),\qquad S(s)=\sum_{c\in\mathcal C}-\log p_c(s).
$$

These probabilities are positive. The balls are disjoint, so $S(s)\ge B\log B$ by AM–GM.

**Theorem.** There are constants $c_0,C_0,t_0>0$ and $0<b<1<K$ independent of the law such that for $0<t<t_0$,

$$
c_0 t^{-d/2} S(Kt)\ \le\ -\log N(E_0+t)\
\le\ C_0 t^{-d/2} S(bt). \tag{1}
$$

In particular $N(E_0)=0$ even for purely atomic displacements, and $N(E_0+t)>0$ for every $t>0$. This proves the dimensional upper-tail improvement proposed after Theorem 3.5 of [KLNS], including the rounded-corner problem there in (37). The sense of the improvement is

$$
\limsup_{t\downarrow0}\frac{\log|\log N(E_0+t)|}{\log t}\le -d/2.
$$

The corresponding **equality** requires attention to $\mu$. More precisely, let $\alpha_-$ and $\alpha_+$ be the lower and upper limits of $\log S(s)/\log(1/s)$ as $s\downarrow0$. Then the limsup in the preceding display equals $-d/2-\alpha_-$, and the liminf equals $-d/2-\alpha_+$, allowing infinite indices. Indeed, take logarithms of (1), divide first by $\log(1/t)>0$, and note that each fixed rescaling $s=Kt$ or $bt$ preserves both indices. The final change of sign interchanges them. No doubling condition on $p_c$ is used; (1) does not assert an exact leading constant or a comparison at identical radii.

### 1. One energy budget for mass variation, mismatch, and corner distance

We use two established facts. First $E_0=e(c)$ for every corner, $e(a)\ge E_0$, and by [KLNS, Corollary 2.7 and (33)] there is a deterministic $\beta>0$ with
$e(a)-E_0\ge\beta D(a)$, where $D(a)=\operatorname{dist}(a,\mathcal C)$. The edge identification for general laws with this support condition is also in [BLS, §4]. Second, by [BLS, Theorem 2.3(b)] the only periodic displacement configurations attaining $E_0$ are lattice translates of the one given by

$$
c^*_{i,k}=(-1)^{i_k} a_* \qquad (1\le k\le d).
$$

Here the nonexceptional alternative in [BLS] holds by the hypothesis on $e$, and the restrictions on $d,r$ matter. Rectangular periods are allowed.

Take a cube of $L^d$ full cells, indexed by $I=\{0,\ldots,L-1\}^d$, and write $\Lambda=(-1/2,L-1/2)^d$. For $u\in H^1(\Lambda)$ let $m_i=\|u\|_{L^2(i+Q)}$, and choose nearest corners $c_i$ of $\omega_i$ with deterministic tie breaking. Set $D_i=|\omega_i-c_i|$. Let $F_i(a)$ denote the form integral of $|\nabla u|^2+(q(x-i-a)-E_0)|u|^2$ on cell $i$. It is nonnegative for every $a\in G$ by the one-cell Neumann bound. There are no cross-cell potential contributions up to null sets. With $J=\|\nabla q\|_\infty$ (Euclidean gradient norm) we have

$$
F_i(\omega_i)\ge\beta D_i m_i^2,\qquad
F_i(c_i)+D_i m_i^2
\le F_i(\omega_i)+(J+1)D_i m_i^2
\le R F_i(\omega_i),\quad R=1+(J+1)/\beta . \tag{2}
$$

This is the comparison of [KLNS, Lemmas 3.2–3.3] with its positive term kept. In particular it is valid for the **original** state and every displacement, not just at the corners.

Call an internal nearest-neighbor edge $ij$ in direction $k$ matched if $c_j$ is obtained from $c_i$ by flipping exactly coordinate $k$, and bad otherwise. Use the connected open two-cell rectangle, including the interior of the common face, with Neumann conditions only on the exterior; its rounded form shifted by $E_0$ on the restriction of $u$ equals $F_i(c_i)+F_j(c_j)$.

* If matched, reflect the positive one-cell ground state across the shared face. The traces agree and the resulting $H^1$ function attains zero shifted form, the minimum by the cell lower bounds. The two-cell ground state is simple by connectedness and positivity, and its two cell norms agree.
* If bad, the shifted ground energy is strictly positive. Otherwise even reflection of the two-cell Neumann ground state and its potential across the outer faces gives a periodic trial state with zero shifted Rayleigh quotient on a period box (period 4 along the edge, 2 transversely). Reflections preserve the grid and reflect the displacement coordinates because $q$ is separately even. The state is periodic in the form sense by matching traces. The whole-space bottom is at most this quotient plus $E_0$, by periodic Floquet theory or by cutting off many periods, and at least $E_0$ by cell bounds. This contradicts periodic uniqueness since the bad edge persists. The strict two-cell inequality is also used in [Survey, §5, discussion of Proposition 5.2].

Take $\gamma>0$ to be the minimum over this finite list of orientations and corner pairs of the first shifted energy for bad pairs and the second shifted energy for matched pairs. On a matched pair decompose the restriction as $z\phi+w$ with $\phi$ the normalized two-cell ground state and $w\perp\phi$. By the reverse triangle inequality on each cell and the equal cell norms of $\phi$,

$$
|m_i-m_j|\le\|w\|_{L^2(i+Q)}+\|w\|_{L^2(j+Q)}
\le\sqrt{2}\|w\|_2 .
$$

The shifted energy controls $\gamma\|w\|_2^2$. On a bad pair it controls $\gamma(m_i^2+m_j^2)$, and $(m_i-m_j)^2\le m_i^2+m_j^2$. Therefore on every edge

$$
(m_i-m_j)^2+\mathbf 1_{\rm bad}(ij)(m_i^2+m_j^2)
\le (2/\gamma)\,[F_i(c_i)+F_j(c_j)].
$$

Sum over **all** directions and count each edge once. Each nonnegative cell form occurs at most $2d$ times. By (2), with $A=R\max(1,4d/\gamma)$,

$$
\sum_{ij}(m_i-m_j)^2+\sum_{ij\ {\rm bad}}(m_i^2+m_j^2)
+\sum_i D_i m_i^2
\le A\sum_i F_i(\omega_i). \tag{3}
$$

The shared budget in (3) is crucial. No regularity of a random global ground state or inference about small probabilities from a single thin tube is needed.

### 2. Upper bound on the IDS

For clarity, the bracketing used below is

$$
L^{-d}\mathbb E\, n^D_{\omega,L}(E)\le N(E)
\le L^{-d}\mathbb E\,n^N_{\omega,L}(E), \tag{4}
$$

where $n^X$ counts eigenvalues at most $E$ in $\Lambda$ with boundary condition $X$. This follows by tiling large cubes of sides divisible by $L$, applying Dirichlet–Neumann bracketing, and taking the expected IDS limit (see [BLS, (25)]). Even convergence only at continuity points suffices by right continuity of all three quantities. The potential is uniformly bounded by $\|q\|_\infty$, so comparison with the free Neumann cube gives $n^N_{\omega,L}(E_0+1)\le C L^d$ uniformly for $L\ge1$.

Choose $\delta=(8\sqrt{AB})^{-1}$, $K=64AB$ and the even side $L=2\lfloor\delta t^{-1/2}/2\rfloor$; take $t$ small enough that $L\ge\delta t^{-1/2}/2$, $Kt<a_*$ and $4At\le 1/(16B)$. Write $n=L^d$ and partition into $M=n/B$ disjoint side-two blocks.

If the Neumann bottom is at most $E_0+t$, use a normalized minimizing state in (3). Then $\sum_i m_i^2=1$. Write $\bar m=n^{-1}\sum_i m_i$. The first positive eigenvalue of the free-boundary grid Laplacian is $4\sin^2(\pi/(2L))\ge4/L^2$ by the path cosine basis and tensorization. Thus

$$
V:=\sum_i(m_i-\bar m)^2\le L^2 At/4\le 1/(256B),
\qquad \bar m=\sqrt{(1-V)/n}\ge 3/(4\sqrt n).
$$

Mark (i) every cell with $m_i<1/(2\sqrt n)$; (ii) each remaining cell with $D_i>Kt$; and (iii) every cell with $m_i\ge1/(2\sqrt n)$ incident to a bad edge. The respective counts are bounded by

$$
16nV,\qquad 4An/K,\qquad 4Atn ,
$$

by the variance and the last two penalties in (3). Each is at most $n/(16B)$. Hence more than half the blocks have no marked cell. Each such block has all $D_i\le Kt$ and all internal edges matched.

The last two conditions define a good block using displacements in that block alone. Starting at its lowest-index vertex, coordinate flips commute and determine the other corners. Each of the $B$ possible choices at the initial vertex prescribes every corner **exactly once**. Since the balls are disjoint, the good-block probability is exactly $B\exp(-S(Kt))$, even with arbitrarily unbalanced, scale-dependent corner masses. The blocks are independent; the marks themselves need not be. Writing $S=S(Kt)$, a union bound gives

$$
\mathbb P\{\lambda_1^N(\omega,\Lambda)\le E_0+t\}
\le 2^M (B e^{-S})^{M/2}
\le \exp(-MS/4).
$$

Indeed $S\ge B\log B\ge4\log2+2\log B$ since $B\ge4$. The upper side of (4) and the uniform eigenvalue count now give $N(E_0+t)\le C\exp(-MS/4)$. Since $M\gtrsim t^{-d/2}$ and $S\ge B\log B$, absorb the fixed prefactor by reducing $t_0$. This proves the left side of (1), including vanishing at the spectral edge.

### 3. Lower bound on the IDS

Use the matched configuration $c^*$ in a larger even cube. Reflect its normalized positive cell ground state to obtain a periodic weak solution $\psi$ at $E_0$, with unit squared norm per cell. This follows by summing the cell Neumann weak equations; reflection makes the traces agree.

Fix a smooth cutoff $\eta$ compactly supported in $(0,1)^d$ equal to one on $[1/4,3/4]^d$ and rescale it to $\eta_L$ on $\Lambda$. For $u=\eta_L\psi\in H^1_0(\Lambda)$ the weak equation tested with $\eta_L^2\psi$ gives shifted Rayleigh quotient

$$
\frac{\int_\Lambda \psi^2|\nabla\eta_L|^2}{\int_\Lambda \eta_L^2\psi^2}
\le C_* L^{-2},\qquad C_*=4^d\|\nabla\eta\|_\infty^2,
$$

since the plateau contains at least $(L/4)^d$ full cells for $L\ge8$. Take $F\ge1$ with $C_*/F^2\le 1/4$, $L=2\lceil F t^{-1/2}/2\rceil$, and $b=1/[4(1+J)]$. If $|\omega_i-c_i^*|\le bt$ throughout the cube, the potential changes by at most $Jbt\le t/4$ a.e., so the Dirichlet bottom is below $E_0+t$. Each corner is prescribed $L^d/B$ times. The lower side of (4) yields

$$
N(E_0+t)\ge L^{-d}\exp[-(L^d/B) S(bt)] .
$$

This proves the right side of (1) since $L\asymp t^{-1/2}$ and $S(bt)\ge B\log B$.

### 4. What is sharp

* Atoms at all corners give $-\log N(E_0+t)\asymp t^{-d/2}$. If each $p_c(s)$ is bounded below by a positive multiple of a finite power of $s$, the signed double-log limit is $-d/2$. For the uniform law the stronger order is $t^{-d/2}|\log t|$ for $-\log N$.
* A $C^1$ density as in [KLNS, (7)] does not by itself force equality. Fix just one corner $c^\dagger$ and $\alpha>0$ and use on $G$ the normalized density $\exp(-|a-c^\dagger|^{-\alpha})$, defined as zero at $c^\dagger$. This is smooth on the closed cube and has full support there. The corner ball has mass at most $C s^d e^{-s^{-\alpha}}$ and at least $c s^d e^{-2^\alpha s^{-\alpha}}$ by using radii between $s/2$ and $s$. At all other corners the density is positive. Hence $S(s)\asymp s^{-\alpha}$ and the signed limit is $-d/2-\alpha$. Even a single exceptionally rare corner affects the exponent.

The dimensional bound is therefore optimal as a uniform exponent, not a universal equality. No assertion is made for dimension one, $r\ge1/4$, the exceptional flat **cell energy**, or general nonsymmetric alloy models.

### Sources and distinction

* [BLS] Baker, Loss and Stolz, [Low Energy Properties of the Random Displacement Model](https://arxiv.org/pdf/0808.0670), Proposition 2.1, Theorem 2.3(b), §§3–4.
* [KN] Klopp and Nakamura, [Lifshitz Tails for Generalized Alloy Type Random Schrödinger Operators](https://arxiv.org/pdf/0903.2105), (1.6), §4 and Theorem 4.1. Side-two symmetric configurations and the finite-law tail bound were already used there. Our range is the one of [KLNS], not a claim about the entire parameter range printed in [KN].
* [KLNS] Klopp, Loss, Nakamura and Stolz, [Localization for the Random Displacement Model](https://arxiv.org/pdf/1007.2483), (3)–(9), Corollary 2.7, (33)–(37), Theorem 3.5 and the discussion immediately following it.
* [Survey] Same authors, [Understanding the Random Displacement Model](https://arxiv.org/pdf/1107.0386), §§4–5, Proposition 5.2, (21). The distinction here is the simultaneous all-direction comparison of cell norms in (3), followed by a positive density of complete blocks paying the product of the corner masses. Neither periodic uniqueness, the two-cell mismatch gap alone, nor the one-cell replacement is claimed as new.
* Ghribi and Klopp, [Localization for the Random Displacement Model at Weak Disorder](https://arxiv.org/pdf/0904.2890), (H.0)–(H.1), Theorems 1.1–1.2, have a dimensional bound in a different perturbative setting with a constant minimizing displacement. With no additional background a uniform shift merely translates the potential, so their unique constant-displacement minimum does not apply here.


## Part II: Sharp Lifshitz rate and a conditional effective ellipsoid in the random displacement model

### 1. Model and conclusions

Fix \(d\ge2\), \(0<r<1/4\), \(a_*=1/2-r\), \(G=[-a_*,a_*]^d\), and \(\mathcal C=\{-a_*,a_*\}^d\) of size \(B=2^d\). Let \(q\) be real, smooth, supported in \([-r,r]^d\), and even separately in each coordinate; no assumption that it has fixed sign. Put \(Q=(-1/2,1/2)^d\) and let \(e(a)\) be the lowest Neumann eigenvalue of \(-\Delta+q(\cdot-a)\) on \(Q\). Assume the nonexceptional case that \(e\) is not identically zero. The displacements \(\omega_i\), \(i\in\mathbb Z^d\), are i.i.d. with law \(\mu\) such that \(\mathcal C\subseteq{\rm supp}\mu\subseteq G\). Let
\[
 H_\omega=-\Delta+\sum_{i\in\mathbb Z^d}q(\cdot-i-\omega_i), \qquad
 E_0=\inf\sigma(H_\omega)\quad\text{a.s.}
\]
and let \(N(E)\) be the right-continuous integrated density of states per unit volume counting energies at most \(E\). For \(s>0\) sufficiently small set \(p_c(s)=\mu(\overline{B(c,s)})\), \(S(s)=\sum_{c\in\mathcal C}-\log p_c(s)\). Assume exactly the slow variation condition
\[
 \frac{S(Cs)}{S(s)}\longrightarrow1\quad(s\downarrow0)
       \qquad\text{for every fixed }C>0. \tag{1}
\]
No separate limits or comparability of the corner probabilities are required. The disjointness of small corner balls gives \(S(s)\ge B\log B\) by AM–GM. Condition (1) holds if every corner has positive atomic mass, and also when \(-\log p_c(s)=(\kappa_c+o(1))|\log s|\) for each corner with \(\sum_c\kappa_c>0\).

Let the energy-minimizing checkerboard have corner \((c^*_{i})_k=(-1)^{i_k}a_*\) in cell \(i+Q\); other phases are its integer translates. Let \(\psi_*\) be its positive periodic ground-state function at \(E_0\), normalized so \(\int_{i+Q}\psi_*^2=1\) for every cell. Set \(a(y)=\psi_*^2(y)\). Write \(D\) for the positive definite periodic homogenized matrix of the scalar weight \(a\), normalized by averaging on the period of side 2:
\[
 \xi\cdot D\xi=\min_{\chi\ {\rm periodic}}\ \left\langle a|\xi+\nabla\chi|^2\right\rangle, \tag{2}
\]
where constants in \(\chi\) do not matter. In this normalization the mass weight has mean one. Let \(\nu=d/2-1\), \(j_{\nu,1}\) be the first positive zero of \(J_\nu\), and put
\[
 \mathcal E=D^{1/2}B(0,j_{\nu,1}),\qquad
 V_*:=|\mathcal E|=|B(0,1)| j_{\nu,1}^{d}\sqrt{\det D}. \tag{3}
\]
In particular the constant-matrix Dirichlet first eigenvalue on \(\mathcal E\) is 1 by a linear change of variables.

**Theorem (exact rate).**
\[
 \lim_{t\downarrow0}\frac{t^{d/2}\big[-\log N(E_0+t)\big]}{S(t)}
       =\frac{V_*}{B}. \tag{4}
\]
In the atomic case this gives the unnormalized rate \(V_* B^{-1}\sum_{c}-\log\mu(\{c\})\) against \(t^{-d/2}\). In the logarithmic corner-cost case above the rate against \(t^{-d/2}|\log t|\) is \(V_* B^{-1}\sum_c\kappa_c\).

**Theorem (conditional shape).** Fix a bounded cubic open box \(\Omega\) containing a translate of \(\overline{\mathcal E}\) strictly inside. For \(\varepsilon=\sqrt t\), use the Dirichlet operator on the box made of all full lattice cells with scaled closure in \(\Omega\) (their common interior faces are included). Condition on the first eigenvalue being at most \(E_0+t\). Let \(u\ge0\) be the normalized first Dirichlet eigenfunction, \(m_i=\|u\|_{L^2(i+Q)}\), \(c_i\) a nearest corner to \(\omega_i\), and \((\sigma_i)_k=(-1)^{i_k}(c_i)_k/a_*\in\{-1,1\}^d\). Define the phase-resolved scaled step functions \(\phi_{\varepsilon,\sigma}\) to equal \(\varepsilon^{-d/2}m_i\,\mathbf 1_{\{\sigma_i=\sigma\}}\) on scaled cells, and zero off the box. Let \(\mathcal M\) consist of profiles with exactly one nonzero component, which is the normalized positive Dirichlet ground state of \(-\nabla\cdot D\nabla\) on a translate of \(\mathcal E\) contained in \(\overline\Omega\), extended by zero. This set is also well-defined in \(L^2(\Omega;\mathbb R^B)\) for a translate tangent to the box boundary. For every \(\eta>0\) there is \(c_\eta>0\) such that, for all sufficiently small \(t\),
\[
 \mathbb P\!\left(
 {\rm dist}_{L^2}((\phi_{\varepsilon,\sigma})_\sigma,\mathcal M)>\eta
       \,\middle|\,\lambda_1^D\le E_0+t\right)
     \le \exp[-c_\eta S(t)t^{-d/2}]. \tag{5}
\]
This is a statement about a single rare low eigenvalue in a fixed macroscopic Dirichlet box and its phase-amplitude profile. It does not assert that every microscopic displacement is a corner, or an infinite-volume localization or level-spacing theorem.

### 2. Low-energy cell estimates and the two-scale phase compactness

Baker–Loss–Stolz (BLS) identify \(E_0=e(c)\) for all corners and prove uniqueness of the minimizing **periodic** configuration up to translates in the above range. Klopp–Loss–Nakamura–Stolz (KLNS) prove \(e(a)-E_0\ge\beta\,{\rm dist}(a,\mathcal C)\) with \(\beta>0\). The proofs below use these results, not the optimal-order estimate that Part I obtained from them.

Write \(D_i^{\rm dis}={\rm dist}(\omega_i,\mathcal C)\), to distinguish this scalar from the matrix \(D\). On a rectangular finite union of cells let \(u\) be a shape-normalized candidate state, and \(F_i(b)\) its Neumann-cell shifted form \(\int_{i+Q}(|\nabla u|^2+(q(x-i-b)-E_0)|u|^2)\). Set \(J=\|\nabla q\|_\infty\). Then \(F_i(\omega_i)\ge\beta D_i^{\rm dis}m_i^2\) and
\[
 F_i(c_i)+D_i^{\rm dis}m_i^2
       \le F_i(\omega_i)+(J+1)D_i^{\rm dis}m_i^2\le C F_i(\omega_i).
\]
Across an adjacent edge in direction \(k\), call it matched if \(\sigma_i=\sigma_j\), equivalently the rounded corners differ only by flipping coordinate \(k\); otherwise call it bad. On a matched two-cell Neumann box the reflected positive cell ground state has equal cell norms and energy \(E_0\); the next eigenvalue has a positive uniform gap over this finite list. On a bad pair the bottom is strictly greater than \(E_0\): if equal, even reflection of the two-cell trial minimizer across its outer faces gives a periodic zero shifted-energy state whose repeated displacements still contain the bad edge, contrary to BLS periodic uniqueness. A matched restriction decomposed along its lowest state bounds \((m_i-m_j)^2\) by a constant times the two-cell shifted form, by the reverse triangle inequality for the two restriction norms. On bad pairs the two-cell energy gap controls \(m_i^2+m_j^2\) and hence the same difference. Sum these estimates in all directions, counting each shifted cell form at most \(2d\) times. The uniform result is the Part I estimate
\[
 \sum_{ij}(m_i-m_j)^2+
 \sum_{ij\ {\rm bad}}(m_i^2+m_j^2)+\sum_i D_i^{\rm dis}m_i^2
 \le C\sum_i F_i(\omega_i). \tag{6}
\]
If the global box has Dirichlet faces, every adjacent boundary cell has a mixed Dirichlet–Neumann ground energy strictly above \(E_0\), uniformly in its displacement and boundary-face direction. Indeed it is strictly above the corresponding Neumann ground energy by simplicity and positivity of the Neumann ground state's trace, and the gap is a continuous positive function on the compact displacement cube; there are finitely many face directions. This controls also \(\sum_{\rm boundary}m_i^2\) by the right side of (6).

Now consider any sequence \(0<\varepsilon\downarrow0\) of such Dirichlet boxes in a fixed bounded macroscopic cube after scaling, whose first eigenvalues satisfy \(\lambda_1^D-E_0\le s\varepsilon^2\) for some fixed \(s>0\). Use normalized nonnegative ground states \(u_\varepsilon\). The functions \(\phi_{\varepsilon,\sigma}\) above obey a uniform discrete \(H^1\) bound:
\[
 \sum_{\sigma}\varepsilon^{d-2}\!\!\sum_{ij\ {\rm including\ zero\ boundary\ neighbors}}
      |\phi_{\varepsilon,\sigma}(i)-\phi_{\varepsilon,\sigma}(j)|^2
 \le C_s .
\]
On matched edges the sum is the squared mass difference with scaling factor \(\varepsilon^{-2}\); on bad ones it is the sum of the two masses squared with that factor. Edges to the zero extension use the boundary estimate. Also the sum of the squared \(L^2\) norms is one. Multilinear interpolants on the grid of cell centers have uniformly bounded \(H^1\) seminorms and differ from the step functions by \(O(\varepsilon)\) in \(L^2\). To see the bounds, on each elementary grid cube, subtract one vertex value and write the differences with its other vertices as sums over at most \(d\) nearest-neighbor edges. The finite multilinear basis has rescaled bounded first derivatives \(O(\varepsilon^{-1})\); integrate squared bounds over the cube and use bounded repetition of edges. The same estimates on the finitely many overlaps with centered step cells give the claimed difference. Extend the grid by zero outside, so the interpolants all lie in \(H^1_0\) of a common slightly larger box. Rellich compactness gives a subsequence with
\[
 \phi_{\varepsilon,\sigma}\to\phi_\sigma\quad\text{strongly in }L^2,\qquad
 \phi_\sigma\ge0,\quad
 \phi_\sigma\phi_{\sigma'}=0\quad(\sigma\ne\sigma'),\quad
 \sum_\sigma\|\phi_\sigma\|_2^2=1. \tag{7}
\]
The limiting profiles are in \(H^1_0\) of the common box, and when the original scaled boxes fill a fixed cube \(\Omega\), they vanish a.e. off \(\overline\Omega\), hence belong to \(H^1_0(\Omega)\). Disjointness follows by strong product convergence in \(L^1\).

### 3. Exact effective-mass liminf, allowing unmatched and noncorner cells

Let \(\psi_b\) be the positive normalized Neumann ground state on \(Q\) for displacement \(b\in G\). The cell gap above it is uniformly positive by compactness, positivity, and continuity. The functions \(\psi_b\) are bounded from zero and infinity uniformly and are uniformly Lipschitz in the parameter \(b\) in \(C^0(\overline Q)\). One verification uses even reflection to a fixed torus of side two: the shifted potentials paste smoothly at faces, since the support stays inside the cell and all jets of a smooth compactly supported potential vanish wherever the support abuts a face. Even reflection of the Neumann ground state is the positive ground state of the reflected periodic potential. Perturbation in \(L^\infty\) and the uniform spectral gap give parameter Lipschitz dependence of the normalized positive eigenvectors in \(L^2\); elliptic regularity on the fixed torus applied to the difference equations upgrades this to \(C^0\) (the scale-independent smooth potential bounds and differences follow from the original smooth \(q\)). Positivity and compactness give the uniform lower bound. The periodic matched ground states used in (2) are smooth by the weak gluing across faces and elliptic regularity. All checkerboard phases are translates, hence their homogenized matrices are identical.

In scaled coordinates \(x\), on cell \(\varepsilon(i+Q)\) set
\[
 U_\varepsilon(x)=\varepsilon^{-d/2}u_\varepsilon(x/\varepsilon),\qquad
 h_i(x)=U_\varepsilon(x)/\psi_{\omega_i}(x/\varepsilon-i),\qquad
 a_i^\varepsilon(x)=\psi_{\omega_i}^2(x/\varepsilon-i).
\]
The exact Neumann ground-state transform, applied on each cell, gives
\[
 \frac{\lambda_1^D-E_0}{\varepsilon^2}
   =\sum_i\int_{\varepsilon(i+Q)} a_i^\varepsilon|\nabla h_i|^2
        +\varepsilon^{-2}\sum_i(e(\omega_i)-E_0)m_i^2. \tag{8}
\]
The transform follows by testing the cell ground-state equation with \(\psi_{\omega_i} |u_\varepsilon/\psi_{\omega_i}|^2\), first for smooth functions and then by Sobolev approximation and the uniform positive lower bound. Thus the broken gradients are uniformly square-integrable, and the weighted mass in the last term of (6) is \(O(\varepsilon^2)\). Local projection onto the positive ground state has a uniform \(L^2\) error bound squared by the per-cell energy divided by the cell spectral gap. Its coefficient is nonnegative, and the difference between this coefficient and \(m_i\) is at most the projection error (reverse triangle inequality). Dividing by \(\psi_{\omega_i}\) and rescaling, we obtain
\[
 \sum_i\int_{\varepsilon(i+Q)}
     |h_i-\varepsilon^{-d/2}m_i|^2=O(\varepsilon^2). \tag{9}
\]
In particular \(h_{\varepsilon,\sigma}\), equal to \(h_i\) in cells of phase \(\sigma\) and zero elsewhere, converges strongly in \(L^2\) to \(\phi_\sigma\).

**Control of interface terms after truncation.** Fix \(\delta>0\) and put \(H_{\varepsilon,\sigma}=(h_{\varepsilon,\sigma}-\delta)_+\). It converges strongly in \(L^2\) to \((\phi_\sigma-\delta)_+\); it is allowed to jump across interfaces. On a scaled face the trace estimate is
\[
 \int_{\rm face}|h_i|^2
 \le C(\varepsilon^{-1}m_i^2+\varepsilon\int_{\varepsilon(i+Q)}|\nabla h_i|^2),
\]
by scaling the cube trace inequality and the positive lower bound of \(\psi_{\omega_i}\). The sum of these bounds on both sides of bad faces is \(O(\varepsilon)\) by (6) and (8). The jump of \(H_{\varepsilon,\sigma}\) there is bounded by the sum of \(h_i^2/\delta\) on the incident cells, because \((h-\delta)_+\le h^2/\delta\) for \(h\ge0\).

On matched faces the two rounded ground states have identical traces, and the untransformed \(U_\varepsilon\) has a single trace. Uniform positivity and parameter regularity thus give \(|h_i-h_j|\le C(D_i^{\rm dis}+D_j^{\rm dis})\min(h_i,h_j)\), with trace ratios bounded. Unless the truncated jump is zero, at least one trace exceeds \(\delta\); both are then at least \(c\delta\). The jump magnitude is bounded by \(C\delta^{-1}(D_i^{\rm dis} h_i^2+D_j^{\rm dis}h_j^2)\), using the comparability of the two traces and the Lipschitz truncation. The sum of the weighted squared traces is \(O(\varepsilon)\), by the same trace inequality with weights \(D_i^{\rm dis}\) (uniformly bounded) and (6), (8). Outer Dirichlet traces are zero. We have proved that the total \(L^1\) norm of all jumps of \(H_{\varepsilon,\sigma}\) is \(O_\delta(\varepsilon)\). This is the reason the exact effective coefficient survives arbitrary small-energy misplacements.

**Dual homogenization.** Let \(a_\sigma(y)\) be the squared periodic ground state of phase \(\sigma\). For coordinate directions use the periodic divergence-free smooth fluxes \(p_{\sigma,k}(y)=a_\sigma(y)(e_k+\nabla\chi_{\sigma,k}(y))\) from (2). Existence follows by periodic Lax–Milgram with zero mean; regularity follows by ellipticity and smoothness. Their averaged fluxes are the columns of \(D\) and
\(\langle a_\sigma^{-1}p_{\sigma,k}\cdot p_{\sigma,\ell}\rangle=D_{k\ell}\), by the corrector equations. For a smooth compactly supported macroscopic vector \(\xi(x)\), test with \(p^\varepsilon(x)=\sum_k \xi_k(x)p_{\sigma,k}(x/\varepsilon)\). On the open cells of phase \(\sigma\) with \(h_i>\delta\), the pointwise quadratic dual inequality bounds their energy from below by
\[
 2\int \nabla_{\rm br} H_{\varepsilon,\sigma}\cdot p^\varepsilon
 - \int_{\{\sigma_i=\sigma,\ h_i>\delta\}}(a_i^\varepsilon)^{-1}|p^\varepsilon|^2 .
\]
The derivative is the cellwise derivative, zero where truncated or in other phases. Replace the inverse weight in the second term by \(a_\sigma(x/\varepsilon)^{-1}\): its error is \(O_\delta(\varepsilon^2)\), since \(|a_i^{-1}-a_\sigma^{-1}|\le C D_i^{\rm dis}\) there and the measure with \(h_i>\delta\) in a cell is at most \(C\delta^{-2}m_i^2\). Enlarge the negative integration to the common box. For the first term integrate by parts cell by cell; the bounded flux and the jump bound make the sum of face terms \(o(1)\). The microscopic divergence of each \(p_{\sigma,k}\) is zero, leaving \({\rm div}_x p^\varepsilon=\sum_k\nabla\xi_k(x)\cdot p_{\sigma,k}(x/\varepsilon)\). Strong \(L^2\) convergence of \(H\), and bounded periodic averaging for the flux and the quadratic term, now give the lower bound
\[
 2\int\nabla(\phi_\sigma-\delta)_+\cdot D\xi-\int \xi\cdot D\xi .
\]
Supremize over smooth compact \(\xi\) (dense in \(L^2\)) and take \(\delta\downarrow0\). The gradients of these scalar truncations converge in \(L^2\) to \(\nabla\phi_\sigma\), using nonnegativity and the fact that a Sobolev gradient vanishes a.e. on zero sets. Sum over the finitely many phases, dropping the nonnegative potential penalty in (8). The resulting exact liminf is
\[
 \sum_\sigma \int\nabla\phi_\sigma\cdot D\nabla\phi_\sigma
       \le\liminf_{\varepsilon\downarrow0}
                       \varepsilon^{-2}(\lambda_1^D-E_0). \tag{10}
\]

### 4. From compact profiles to rare-event cost

For a macro box contained in a fixed larger cube \(\Omega'\), every sequence with scaled eigenvalue at most \(s\) has a subsequence whose profiles converge in \(L^2(\Omega';\mathbb R^B)\) to the compact class \(\mathcal K_s\) of nonnegative disjoint profiles with total norm squared one, in \(H^1_0(\Omega')\), and effective energy at most \(s\). This class is compact by Rellich and weak lower semicontinuity, together with preservation of disjointness by \(L^2\) convergence. It follows by contradiction that all such finite-scale profiles have \(L^2\) distance to \(\mathcal K_s\) tending to zero uniformly. When using the shape result on a particular limiting box \(\Omega\), take \(\mathcal K_s\subset H^1_0(\Omega)^B\), by the support fact in §2.

Put \( {\cal V}(\phi)=\sum_\sigma|\{x:\phi_\sigma(x)>0\}|\). Anisotropic Faber–Krahn (apply the ordinary inequality after \(x=D^{1/2}y\)) gives, for each nonzero component, its energy at least \((V_*/|\{\phi_\sigma>0\}|)^{2/d}\|\phi_\sigma\|_2^2\). This version for \(H^1\) functions supported on measurable sets follows by rearrangement. Since the component supports are disjoint, (7) gives
\[
 {\cal V}(\phi)\ge V_* s^{-d/2}. \tag{11}
\]
At \(s=1\) equality forces all but one component to vanish, because each nonzero component with proper smaller support would strictly violate the bound at total volume \(V_*\). Equality then requires an effective ellipsoid and its first eigenfunction by the equality case of Faber–Krahn. The functional \({\cal V}\) is lower semicontinuous under strong \(L^2\), by passing to an a.e.-convergent subsequence and applying Fatou. Therefore on the compact set \(\mathcal K_1\) that is a fixed positive \(L^2\) distance from \(\mathcal M\), the volume has a strict gap above \(V_*\), provided that set is nonempty.

The following fixed-box probability estimate works for these classes, including a closed restricted class for the shape claim. Suppose \(\mathcal K\) is a compact class of possible limit profiles and \(\inf_{\phi\in\mathcal K}{\cal V}(\phi)\ge V\), \(V>0\). For any desired small loss \(\eta>0\), there is a fixed \(\delta>0\) such that every \(\phi\in\mathcal K\) has total measure at least \(V-\eta\) on the disjoint sets \(\{\phi_\sigma>2\delta\}\). Otherwise take thresholds decreasing to zero and corresponding profiles; compactness and a.e. convergence, with Fatou on the strict-positive sets, contradict the assumed volume. Cover \(\mathcal K\) by a finite sufficiently fine \(L^2\) net with centers in that class. For each center, approximate its disjoint sets \(\{\phi_\sigma>2\delta\}\) in measure by disjoint finite unions of grid cubes \(P_\sigma\) within the common box (up to arbitrary small volume error). For instance use increasingly fine common grids and select cubes where the given set has more than half the measure; the Lebesgue differentiation theorem gives convergence in measure and disjointness. These finitely many deterministic patterns have total volumes at least \(V-O(\eta)\), and boundaries of measure zero.

For an event profile sufficiently close to a center in this net, the measure in each \(P_\sigma\) where \(\phi_{\varepsilon,\sigma}<\delta\) is small: outside the center's superlevel set count the measure-error; inside use the squared \(L^2\) error divided by \(\delta^2\). The mesh and net size are chosen so the summed loss is at most \(C\eta\). Any whole scaled cell inside its labelled \(P_\sigma\) with \(\phi_{\varepsilon,\sigma}\ge\delta\) has the correct phase. Moreover among these cells the total volume of those with \(D_i^{\rm dis}>Kt\), \(t=\varepsilon^2\), is at most \(C_s/(K\delta^2)\) by (6). Choose the fixed \(K\) large enough after \(\eta,\delta\), so this loss is at most \(\eta\). Thus all but \(C\eta\varepsilon^{-d}\) labelled cells (and a vanishing boundary-volume error) must have displacement in the ball of radius \(Kt\) about the prescribed checkerboard corner.

For each pattern and each corner \(c\), the number of cells prescribing \(c\), times \(\varepsilon^d\), tends to \(\sum_\sigma|P_\sigma|/B\). Indeed within any fixed grid cube the \(B\) coordinate parity classes have equal limiting densities; each phase assigns distinct corners to those classes. A finite union yields the same statement. For any specified subset of omissions of at most \(C\eta\varepsilon^{-d}\) cells, the probability of all remaining requirements is the product of their corner-ball probabilities by independence. Its negative logarithm is at least
\[
 \varepsilon^{-d} S(Kt)\big[(V-O(\eta))/B-o(1)-C\eta\big],
\]
since each removed cost is at most \(S(Kt)\), and the finitely many corner count errors are \(o(\varepsilon^{-d})\). The set of omissions can be chosen in at most \(\exp[\varepsilon^{-d}o_\eta(1)]\) ways, for all small \(t\), by the binary entropy bound on subsets of the at most \(C_{\Omega'}\varepsilon^{-d}\) cells (the entropy term \(o_\eta(1)\to0\) for fixed box). The net contains only finitely many centers independently of \(t\). Since \(S(t)\ge B\log B\) and \(S(Kt)/S(t)\to1\) by (1), first take \(t\to0\), then \(\eta\to0\), to obtain
\[
 \liminf_{t\downarrow0}\frac{t^{d/2}
          [-\log\mathbb P(\text{specified low-energy event})]}{S(t)}
       \ge V/B. \tag{12}
\]
In the unrestricted eigenvalue event take \(V=V_*s^{-d/2}\). In the shape-exclusion event, compactness and (10)–(11) allow \(V>V_*\); equivalently one can use a slightly smaller fixed distance in the limiting class. No assumption about a probability of any exact phase set being independent of the eigenfunction is used: the coarse patterns in the union bound are deterministic.

### 5. Matching lower bound and the global IDS

For the local lower bound take a slightly dilated effective ellipsoid, so its effective first eigenvalue is strictly below \(1\), and choose a compactly supported smooth variational test \(f\) inside it with \(\int\nabla f\cdot D\nabla f/\int f^2<1\). With \(s_*\) one fixed phase, use the rescaled periodic trial field
\[
 \psi_*(x/\varepsilon)
   \left[f(x)+\varepsilon\sum_k\chi_{s_*,k}(x/\varepsilon)\,\partial_k f(x)\right].
\]
The periodic ground-state transform and elementary periodic averaging give its shifted Rayleigh quotient divided by \(t=\varepsilon^2\) tending to \(\int\nabla f\cdot D\nabla f/\int f^2\). Specifically the leading derivative of the bracket is \(\nabla f+\sum_k\nabla_y\chi_{s_*,k}(x/\varepsilon)\partial_k f\), the remaining terms are \(O(\varepsilon)\) in \(L^2\), and the mass weight averages to one. At unscaled sites whose cells intersect the dilated ellipsoid, prescribe displacements within \(bt\) of the periodic phase's corners, for sufficiently small fixed \(b>0\). The potentials on the support of the trial field differ in \(L^\infty\) by at most \(Jbt\) because only the cell's own displacement potential contributes a.e.; the energy slack then ensures the first Dirichlet eigenvalue is at most \(E_0+t\). Other cells need not be constrained. The corner counts in the ellipsoid are each asymptotic to \(|\text{ellipsoid}|/(B\varepsilon^d)\) by the lattice Riemann sum for each parity (boundary measure zero). This event's log probability is therefore \(-(|\text{ellipsoid}|/B+o(1))S(bt)t^{-d/2}\). By (1) this pays the predicted rate as the dilatation tends to one. It proves the corresponding reverse of (12) for the local box at \(s=1\) whenever that box contains the ellipsoid strictly inside. Together with the volume gap in §4 this yields (5), with a positive constant strictly smaller than the resulting rate difference.

For the IDS lower bound use the same trial inside a lattice-aligned Dirichlet cube containing the macroscopic ellipsoid. Dirichlet bracketing gives \(N(E)\ge \mathbb E n_\Lambda^D(E)/|\Lambda|\); dividing the probability by this polynomial volume has negligible logarithmic cost at the scale \(S(t)t^{-d/2}\).

For the IDS upper bound use **Dirichlet** localization, not Neumann box rare droplets. Choose an integer \(L=\lfloor R/\sqrt t\rfloor\) for fixed large \(R\). Standard smooth cutoffs subordinated to translates of lattice-aligned cubes of side \(C L\), by the \(L\mathbb Z^d\) grid, can be normalized so \(\sum_j\eta_j^2=1\), with \(\sum_j|\nabla\eta_j|^2\le C_d L^{-2}\). They can be built by scaling a fixed smooth plateau and normalizing the sum of squares, as for the finite-overlap construction above. In a very large Dirichlet box let \(S_{\Lambda,t}\) be the spectral subspace of energies at most \(E_0+t\); extend its members by zero. Map it to the direct sum of local low spectral spaces by
\(u\mapsto(P_j\eta_j u)_j\), where \(P_j\) is the local Dirichlet projector onto energies at most \(E_0+t+C'_d L^{-2}\) and \(C'_d>C_d\). The map is injective: if all these projections vanish for a nonzero vector, the sum of local quadratic forms on the cutoff pieces is at least \((E_0+t+C'_dL^{-2})\|u\|^2\); IMS makes it at most \((E_0+t+C_d L^{-2})\|u\|^2\). The cutoffs are supported strictly within the local operator cubes, so each piece is admissible in the Dirichlet form, including across the extended global boundary. Thus the global eigenvalue count is at most the sum of local Dirichlet counts, with \(O(|\Lambda|L^{-d})\) contributing boxes after ignoring a vanishing boundary ratio. By uniform boundedness of the potential the local count is bounded by \(C L^d\) times the indicator of a local eigenvalue at most the threshold, using the free Dirichlet comparison. Taking expected IDS limits and stationarity under lattice shifts gives a volume-independent constant times that local probability. If only convergence at IDS continuity energies is taken as the starting definition, apply the estimate to continuity energies slightly above \(E_0+t\), with an arbitrarily small relative increment, and use monotonicity; the lower bound likewise follows by approximation from above and right continuity. No extra absence-of-atoms regularity is needed.

In scaled coordinates the local boxes belong to a fixed macro box depending on \(R\), and their eigenvalue threshold is at most \(s_Rt\) above \(E_0\), with \(s_R=1+C''_d/R^2\) for all small \(t\). Apply (12) with \(s_R\). The constant prefactor has no effect when divided by \(S(t)t^{-d/2}\). Let \(R\to\infty\) after taking the small-\(t\) limit to obtain the matching upper bound on \(N\), completing (4).

### 6. Precise comparison and limitations

* [Baker–Loss–Stolz, arXiv:0808.0670](https://arxiv.org/pdf/0808.0670#page=3), Proposition 2.1 and Theorem 2.3(b), already prove the critical periodic minimizer in this \(r<1/4\), nonexceptional range. [Klopp–Loss–Nakamura–Stolz, arXiv:1007.2483](https://arxiv.org/pdf/1007.2483#page=15), Cor. 2.7, (33) and Theorem 3.5, prove the cell/rounding estimates and the older one-dimensional exponent bound; they specifically propose the dimensional improvement following Theorem 3.5. Part I already establishes that improvement and the corner-cost order for arbitrary full-corner laws. [Klopp–Nakamura, arXiv:0903.2105](https://arxiv.org/pdf/0903.2105#page=16), Theorem 4.1 and Eq. (1.6), use \(2^d\) symmetric patterns in finite-law settings, without the exact rate above. Here the novel ingredients are the phase-resolved exact homogenized lower bound despite defective interfaces, then sharp deterministic-pattern entropy and a matching effective ellipsoid.
* Exact Lifshitz constants and selection of near-spherical clearings are classical in other settings, notably [Donsker–Varadhan, Wiener sausage](https://doi.org/10.1002/cpa.3160280406), and highly developed for hard Poisson or Bernoulli obstacles, e.g. [Sznitman, arXiv:2203.08123, §4](https://arxiv.org/abs/2203.08123) and [Ding–Fukushima–Sun–Xu, arXiv:1806.08319](https://arxiv.org/abs/1806.08319). None of those results identifies this nonmonotone bounded displacement field with a positive killing potential; obstacles there are not competing translated checkerboards. [Fukushima–Ueki, arXiv:1012.2508](https://arxiv.org/abs/1012.2508) considers a differently randomly perturbed lattice, including unbounded displacement to clear low-potential regions, not this bounded checkerboard mechanism. [Emilsdóttir–Monakov, arXiv:2605.27793](https://arxiv.org/abs/2605.27793) concerns random circle dynamics and recovers a one-dimensional Anderson tail. Targeted searches for exact rate/shape in this bounded continuum displacement model in the research literature, public AI records and Git found no matched theorem; this is not an absolute priority claim.
* Slow variation (1) is a substantive hypothesis of the sharp rate. For ultra-thin corner probabilities such as \(-\log p_c(t)\) of order \(t^{-\alpha}\), (1) need not hold and no leading constant or shape is asserted. In that case the leading microscopic amplitude cost competes with the kinetic energy even at order \(t\); Part I's two-sided general bounds do not settle that different limit problem. We do not treat \(d=1\), larger support \(r\), exceptional flat \(e\), signed long-range couplings, or claims about eigenvalue statistics of the infinite-volume spectrum.


## Part III: Thin-corner Lifshitz tails: an exact nonlinear variational rate for bounded random displacement

### 1. Statement

Use the same bounded continuum random displacement model as Parts I and II: \(d\ge2,\ 0<r<1/4,\ a_*=1/2-r,\ G=[-a_*,a_*]^d,\ {\cal C}=\{-a_*,a_*\}^d\), \(B=2^d\); the single-site potential \(q\) is real smooth, separately even, and supported on \([-r,r]^d\). The i.i.d. displacement law \(\mu\) has \({\cal C}\subseteq{\rm supp}\mu\subseteq G\). The nonexceptional Neumann cell energy \(e(a)\) on \(Q=(-1/2,1/2)^d\) is not identically zero. Let \(E_0=\inf\sigma(H_\omega)\) a.s., \(N(E)\) the right-continuous IDS, and \(D\) the positive definite effective energy matrix of the periodic minimizing checkerboard: for its positive ground state \(\psi_*\) with unit mass squared per cell, \(a(x)=\psi_*^2(x)\) has mean one, and \(\xi\cdot D\xi=\min_\chi\langle a|\xi+\nabla\chi|^2\rangle\) over periodic correctors. The translation phases have the same \(D\).

Let \(c(a)\) denote a nearest corner with fixed tie breaking, let \(Y(a)=e(a)-E_0\ge0\), and use the **actual cell energy** rather than Euclidean corner distance in the assumption. For some positive function \(A(t)\) regularly varying at zero with index \(-\alpha<0\) (thus \(A(bt)/A(t)\to b^{-\alpha}\) for fixed \(b>0\), \(A(t)\to\infty\)), suppose
\[
 F_c(t)=\mathbb P\{c(\omega_0)=c,\ Y(\omega_0)\le t\},\qquad
 \frac{-\log F_c(t)}{A(t)}\longrightarrow\kappa_c\in[0,\infty),\qquad
 \sum_c\kappa_c>0. \tag{1}
\]
In particular some corners can have atoms, polynomial probabilities, or thinner tails with a smaller regular-variation order than \(A\). The common order \(-\alpha\) only needs to dominate. Corner probabilities are positive for small \(t\) by corner support and continuity of \(e\).

Put \(\vartheta=\alpha/(1+\alpha)\), \(p=2\vartheta\in(0,2)\), and
\(K_* = B^{-1}\sum_{c\in{\cal C}}\kappa_c^{1/(1+\alpha)}\). For \(f\in H^1(\mathbb R^d)\cap L^p,\ \|f\|_2=1\), let \(K_D(f)=\int\nabla f\cdot D\nabla f\) and \(Q_p(f)=\int |f|^p\). Define
\[
 {\cal I}_{\alpha,D,K_*}
   =K_*^{\alpha+1}
        \inf_{\substack{\|f\|_2=1\\ K_D(f)<1\\ f\in H^1\cap L^p}}
            \frac{Q_p(f)^{\alpha+1}}{(1-K_D(f))^\alpha} . \tag{2}
\]
Then
\[
 \boxed{\displaystyle
  \lim_{t\downarrow0}\frac{t^{d/2}}{A(t)}[-\log N(E_0+t)]
             ={\cal I}_{\alpha,D,K_*}\in(0,\infty).} \tag{3}
\]
The infimum may be taken over smooth nonnegative compactly supported functions with the stated norm and strict kinetic condition; this follows by absolute value, cutoff, mollification, and renormalization using strong \(H^1\) and strong \(L^p\) convergence (for \(p<1\) use convergence of the \(p\)-power integral; on bounded sets it follows from strong \(L^2\)). This is a nonlinear rare-island cost. Even one exceptionally thin corner affects the rate through \(K_*\). No result for arbitrary oscillatory tails or multiple competing noncommensurate leading profiles is claimed.

The equivalent scale-optimized form is
\[
 {\cal I}_{\alpha,D,K_*}
 =K_*^{\alpha+1}
  \left(\frac{d+2\alpha}{d}\right)^{d/2}
  \left(\frac{d+2\alpha}{2\alpha}\right)^\alpha
 \inf_{\substack{\|f\|_2=1\\f\in H^1\cap L^p}}
       K_D(f)^{d/2}Q_p(f)^{\alpha+1}. \tag{4}
\]
Indeed dilation \(f_\ell(x)=\ell^{-d/2}f(x/\ell)\) gives \(K_D\mapsto\ell^{-2}K_D\) and \(Q_p^{\alpha+1}\mapsto \ell^d Q_p^{\alpha+1}\); the optimum spends \(d/(d+2\alpha)\) of the unit spectral budget on kinetic energy. The factor of anisotropy in (4) is exactly \(\sqrt{\det D}\) by an \(L^2\)-preserving linear change to Euclidean coordinates. Positivity follows from Sobolev/interpolation: under \(K_D<1\) and \(\|f\|_2=1\), \(\|f\|_b\) is uniformly bounded for some \(b>2\) (take \(b=2d/(d-2)\) if \(d>2\), \(b=4\) if \(d=2\)); Hölder interpolation between powers \(p<2<b\) then bounds \(Q_p\) below. A normalized smooth test dilated to \(K_D<1\) shows finiteness. At spectral budget \(s>0\) replace \(1-K_D\) by \(s-K_D\); the resulting constant is \(s^{-d/2-\alpha}{\cal I}_{\alpha,D,K_*}\) by dilation.

### 2. Single-site Laplace cost including \(\kappa_c=0\)

For \(\lambda>0\) fixed, write
\[
 L_c(t,\lambda)=\mathbb E\!\left[\mathbf1_{\{c(\omega_0)=c\}}
                   e^{-\lambda A(t)Y(\omega_0)/t}\right].
\]
Then
\[
 \frac{-\log L_c(t,\lambda)}{A(t)}
    \longrightarrow C_\alpha\,\kappa_c^{1/(1+\alpha)}\lambda^\vartheta,
 \qquad C_\alpha=(1+\alpha)\alpha^{-\vartheta}. \tag{5}
\]
For \(\kappa_c>0\) the law on that corner has no atom at zero. Integration by parts writes \(L_c=\lambda A(t)\int_0^\infty e^{-\lambda A(t)b}F_c(tb)\,db\). By (1) and regular variation, \(-\log F_c(tb)/A(t)\to\kappa_c b^{-\alpha}\). This convergence is uniform on each positive compact \(b\)-interval, by monotonicity of the left side as a function of \(b\) and continuity of the limit (subdivide the interval). On \((0,\delta)\) bound \(F_c(tb)\le F_c(t\delta)\); the rate \(\kappa_c\delta^{-\alpha}\) can be made arbitrarily large. On \((M,\infty)\) use \(F_c\le1\) and the rate \(\lambda M\). On compact intervals the elementary Laplace argument, bounding above and below near the minimizer, gives the infimum of \(\lambda b+\kappa_cb^{-\alpha}\), namely the right side of (5). For \(\kappa_c=0\) use \(0<L_c\le1\) and the lower bound \(L_c\ge e^{-\lambda A(t)\delta}F_c(t\delta)\) for fixed \(\delta>0\), then let \(\delta\downarrow0\). This also covers a zero-energy atom at that corner.

### 3. Deterministic compactness with the microscopic potential budget retained

Set \(\varepsilon=\sqrt t\) and consider Dirichlet boxes of bounded macroscopic size in the scaled coordinates. The normalized lowest state \(u\) has cell masses \(m_i\) and phase labels \(\sigma_i\in\{-1,1\}^d\) obtained by removing the checkerboard parity from each nearest corner. In addition to Part II's phase step fields \(\phi_{\varepsilon,\sigma}\) (value \(\varepsilon^{-d/2}m_i\) on a scaled cell of that phase, zero for other phases), keep the nonnegative number
\[
 V_\varepsilon=t^{-1}\sum_i Y(\omega_i)m_i^2 .
\]
For a sequence with \(\lambda_1^D-E_0\le st\), each \(V_\varepsilon\) is at most \(s\) by the exact cell ground-state transform. Part II, §§2–3, show strong \(L^2\) subsequential compactness of all phase fields, with nonnegative mutually disjoint limit components \(\phi_\sigma\) of total squared mass one, in \(H^1_0\) of a common fixed macro box. More precisely its exact transform and corrector dual proof give the effective kinetic liminf for the **first** term on the right of Part II, Eq. (8), alone, without absorbing the \(Y\) term. The reasons are that the true ground-state ratios are used on the cell interiors, the jump errors after positive truncation are \(O_\delta(\varepsilon)\) on both bad and phase-matched shifted faces, and all checkerboard phases have the same \(D\). Therefore for any subsequential limit \(V_\varepsilon\to V\),
\[
 V+\sum_\sigma K_D(\phi_\sigma)\le s . \tag{6}
\]
There is uniform distance to the compact \(L^2\times\mathbb R\) class of profiles satisfying (6), by a contradiction subsequence, using the same bounded box and weak lower semicontinuity of the effective energy. If \(\phi=\sum_\sigma\phi_\sigma\), then \(\|\phi\|_2=1\), \(Q_p(\phi)=\sum_\sigma Q_p(\phi_\sigma)\), \(K_D(\phi)=\sum_\sigma K_D(\phi_\sigma)\), since the components are nonnegative and disjoint and their Sobolev gradients vanish a.e. on their zero sets. All finite-box profiles have finite \(Q_p\).

### 4. Upper probability at the exact rate: finite nets and deterministic lower weights

We give the probability upper bound in a single such box with threshold \(E_0+st\). Fix a limiting pair \((\phi_\sigma,V)\) in the compact class. For any \(\lambda>0\), first approximate the amplitude contribution from below with finitely many labels and levels. Divide the sets \(\{\phi_\sigma>0\}\) into finitely many bins with amplitude bounded away from zero, truncate above at a finite level, and for each retained bin choose a number \(b>0\) such that \(\phi_\sigma\ge\sqrt b+\delta\) throughout the bin up to null sets, with a common fixed margin \(\delta>0\). The levels and truncations can be chosen so the sum of \(b^\vartheta\) times bin volumes approaches \(\sum_\sigma\int \phi_\sigma^{2\vartheta}\) arbitrarily closely, by monotone approximation in \(L^1\) of the \(p\)-powers. For each center approximate these disjoint measurable bins by disjoint finite unions of deterministic axis-aligned grid cubes, using common fine grids and the majority rule; this converges in measure by Lebesgue differentiation and preserves disjointness. Their labels are the phase \(\sigma\) and the value \(b\). The former fixes the required actual corner in each lattice cell depending on its parity.

When the actual phase step fields are close enough in \(L^2\) to this center, all but an arbitrarily small macroscopic volume of whole scaled lattice cells in the labelled cubes have the assigned phase and \(m_i^2\ge\varepsilon^d b_i\). To see this, on the true bin subset the amplitude has a gap \(\delta\) above \(\sqrt b\); compare the squared \(L^2\) difference to \(\delta^2\) times the measure of the violated set. The rest is controlled by the measure discrepancy of the coarse cubes; deleting their finite boundaries removes a vanishing volume. The bound applies to complete cells since \(\phi_{\varepsilon,\sigma}\) is a cellwise constant. If additionally \(V_\varepsilon\le V+\eta\), then on the retained cells
\[
 \sum_{\rm retained} b_i Y(\omega_i)
       \le t\varepsilon^{-d}(V+\eta). \tag{7}
\]
Only the sum over retained cells is used, so discarded energy and mass cannot make (7) fail. Unlike Part II's slow-variation proof, no independent cutoff of the cell distances at one common radius is used here.

For any prescribed retained set, take the product Chernoff bound with parameter \(\lambda A(t)/t\):
\[
 {\mathbb P}(\text{required corners on retained cells and (7)})
 \le \exp\{\lambda A(t)\varepsilon^{-d}(V+\eta)\}
      \prod_{\rm retained} L_{c_i}(t,\lambda b_i). \tag{8}
\]
This is unconditional over the cell law, not a law conditioned artificially on the corner; the indicator in (5) is essential. For each finite pattern of bins and labels, parity counts converge within every deterministic cube to equal fractions \(1/B\). All Chernoff parameters \(\lambda b_i>0\) belong to a fixed finite list. In the cost (5), the loss from omitting a set of macroscopic volume \(\eta'\) is bounded by \(C\eta'\) times \(A(t)\varepsilon^{-d}\), with the constant allowed to depend on \(\lambda\) and the largest chosen bin; hence choose the net and the errors after fixing those. The combinatorial number of omitted sets is at most \(\exp(C_{\Omega}\varepsilon^{-d})\), negligible because \(A(t)\to\infty\). Thus (8), after dividing negative log by \(A(t)\varepsilon^{-d}\), gives with errors as small as desired the lower rate
\[
 C_\alpha K_*\,\lambda^\vartheta Q_p(\phi)-\lambda V . \tag{9}
\]
No random choice of the finite coarse patterns is assumed independent of the field; the union bound uses deterministic choices from the fixed centers.

For \(V>0\), maximizing (9) over \(\lambda\) yields \(K_*^{\alpha+1} Q_p(\phi)^{\alpha+1}/V^\alpha\), by one real-variable differentiation using \(C_\alpha\). For \(V=0\) the supremum is infinite, since \(Q_p(\phi)>0\). By (6) this optimized value is always at least the spectral-budget-\(s\) version of (2). Justification of uniformity uses compactness without an infinite Chernoff union: for each center choose one finite \(\lambda\) and one finite set of levels/cubes giving a bound within the target rate minus an arbitrary margin; (7) and (8) remain valid with the chosen margins on an open neighborhood of that center. Extract a finite subcover of the compact limiting class, and use that the full sequence of event profiles has distance to that class tending uniformly to zero. A finite union does not change the normalized log rate. Hence the box probability of a Dirichlet eigenvalue at most \(E_0+st\) has lower limit of negative log against \(\varepsilon^{-d}A(t)\) at least \(s^{-d/2-\alpha}{\cal I}_{\alpha,D,K_*}\).

### 5. Matching lower probability: cell-energy allowances and first-order work

It suffices to take a smooth compactly supported nonnegative \(f\) with \(\|f\|_2=1\), \(K_D(f)<1\), inside a fixed macroscopic box. Choose a small \(\delta>0\) so \(R_0=1-K_D(f)-\delta>0\). In cells of a single prescribed phase, allow the actual cell energy \(Y(\omega_i)\le t\,W_{c_i}(x_i)\), where \(x_i=\varepsilon i\) and \(c_i\) is that phase's prescribed corner (also enforce \(c(\omega_i)=c_i\)). The profiles \(W_c\) will be bounded above and below by positive constants on the fixed box. On \(f>0\), the optimizing allowance when \(\kappa_c>0\) is
\[
 W_c(x)=\frac{R_0\,\kappa_c^{1/(1+\alpha)}}{K_*Q_p(f)}
                    |f(x)|^{-2/(1+\alpha)} ,
\]
which can be truncated above by \(M\), using value \(M\) at \(f=0\). For corners with \(\kappa_c=0\), first replace by a common small positive \(\zeta\); equivalently reserve an additional arbitrarily small budget to cover those corners. The sum of the weighted allowances before upper truncation, with zero-cost corners formally at zero, is exactly \(R_0\):
\(\frac1B\sum_c\int |f|^2 W_c=R_0\).
The truncated positive continuous choices satisfy \(\frac1B\sum_c\int |f|^2 W_c<1-K_D(f)\) if \(\zeta\) is small. Their probability cost is
\[
 \frac1B\sum_c\kappa_c\int W_c(x)^{-\alpha}dx
       \underset{M\to\infty}{\longrightarrow}
 K_*^{\alpha+1}Q_p(f)^{\alpha+1}/R_0^\alpha .
 \tag{10}
\]
The integrals for the truncated functions are over the fixed box. For positive-cost corners this follows by dominated convergence of the costs (bounded above by the cost at the first finite truncation), also where \(f=0\); zero-cost corners do not contribute. This produces the desired cost without assuming a strictly positive-amplitude ground state throughout the entire box.

For clarity, verify that these *true cell-energy allowances* imply the needed spectral bound for the original nonmonotone shifted potential. Let \(a_i\) be a displacement satisfying the allowance. Since \(e(a)-E_0\ge\beta\,{\rm dist}(a,\mathcal C)\), it lies at distance \(O(t)\) from the prescribed \(c_i\), uniformly over the allowed event for fixed bounded \(W_c\). Use the matched periodic ground state and periodic correctors of Part II to form the trial with macro bracket
\(f(x)+\varepsilon\sum_k\chi_k(x/\varepsilon)\partial_k f(x)\).
Its squared norm tends to \(1\), and its matched periodic shifted energy divided by \(t\) tends to \(K_D(f)\). In an actual cell the potential perturbation \(q(\cdot-a_i)-q(\cdot-c_i)\) has uniform \(L^\infty\) size \(O(t)\). For the normalized cell corner ground state \(\psi_{c_i}\), the uniformly gapped perturbation rule gives
\[
 \left\langle\psi_{c_i},
   (q(\cdot-a_i)-q(\cdot-c_i))\psi_{c_i}\right\rangle
       =Y(a_i)+O(t^2) .
 \tag{11}
\]
Indeed consider the linear interpolation of the two cell operators. The ground projection and its normalized positive vector differ by \(O(t)\) uniformly by the spectral gap, and integrate the Feynman–Hellmann first derivative \(\langle\psi_\theta,\delta q\,\psi_\theta\rangle\) over the interpolation. This fixes the actual single-site slope without any directional law assumption. The macro bracket squared in the cell differs from \(f(x_i)^2\) by \(O(\varepsilon)\) uniformly, including the bounded correctors. After normalization by the rescaling, the sum of per-cell potential differences therefore equals
\[
 \varepsilon^d\sum_i f(x_i)^2Y(a_i)+O(t^2+t\varepsilon).
\]
The error bounds are independent of all choices in the indicated event with fixed \(W_c\). By the allowance and parity Riemann sums, upon division by \(t\) the leading expression is at most \(\frac1B\sum_c\int f^2 W_c+o(1)\). Together with the periodic kinetic term and the strict slack, the first Dirichlet eigenvalue is below \(E_0+t\) for all sufficiently small \(t\).

Finally the event probability is the independent product \(\prod_i F_{c_i}(t W_{c_i}(x_i))\) over the cells of the fixed box. The uniform-on-compact-tail estimate as in §2, the bounded positive \(W_c\), and parity Riemann sums give exactly the cost (10). First let \(M\to\infty\), then let the slack \(\delta\downarrow0\), and optimize in the allowed smooth \(f\). Dirichlet bracketing yields the lower IDS probability bound; the normalization by volume is only polynomial and negligible against \(A(t)t^{-d/2}\).

For the other bound on the IDS, use the deterministic IMS injection into overlapping **Dirichlet** low spaces from Part II, §5, with local sizes \(L\asymp R/\sqrt t\). The infinite-volume IDS is at most a fixed prefactor times the local probability at \(E_0+s_Rt\), \(s_R=1+O(R^{-2})>1\). The macro box is fixed for each \(R\), so §4 applies and gives lower negative-log rate at least \(s_R^{-d/2-\alpha}{\cal I}_{\alpha,D,K_*}\). First take the thermodynamic IDS limit at fixed \(t>0\) and \(R\), as in Part II, §5. Next take \(t\downarrow0\) at fixed \(R\), and finally let \(R\to\infty\). This proves (3).

### 6. A checkable class, and scope relative to Part II and the literature

For example, close to a given corner let the displacement density be proportional to \(\exp[-g_c |a-c|^{-\alpha}]\), \(g_c>0\), with positive smooth factors bounded above/below there. Let \(L_c\) be the vector of inward derivatives of \(e\) at \(c\), all strictly positive by KLNS's linear distance lower bound and differentiability. For inward vector \(v\ge0\), \(Y(c-v_{\rm inward})=L_c\cdot v+O(|v|^2)\). For \(|v|=1\), the minimum of \(L_c\cdot v\) over inward directions is \(\ell_c=\min_j(L_c)_j>0\). Thus \(Y\le t\) implies \(|v|\le t/\ell_c+O(t^2)\) and gives one side of (1) with \(A(t)=t^{-\alpha}\). For the opposite side choose a fixed interior cone arbitrarily close to the minimizing coordinate ray and a fixed fractional radial interval arbitrarily close to distance \(t/\ell_c\) from below. This set is contained in \(Y\le t\) for small \(t\) and its polynomial volume cost is negligible relative to \(t^{-\alpha}\). Letting cone and radial margins approach the optimal ray and radius gives \(\kappa_c=g_c\ell_c^\alpha\). Other corners may have atoms, ordinary polynomial mass, or lower-order tails; then \(\kappa_c=0\) at those corners. The formula therefore shows a single rare corner can already induce a leading nonlinear profile. It explicitly distinguishes the energetic slope from a raw Euclidean radius.

[Biskup–König, *Long-Time Tails in the Parabolic Anderson Model with Bounded Potential*, arXiv:math-ph/0004014, Theorem 1.3 and §4.3](https://arxiv.org/pdf/math-ph/0004014#page=6) already prove precise Lifshitz asymptotics and nonlinear variational formulas for a discrete **additive** independent random potential; [Metzger, arXiv:1106.5728](https://arxiv.org/abs/1106.5728) analyzes additive PAM/Lifshitz relations and Weibull laws. The Laplace/Chernoff and subquadratic variational structure are not claimed as new general principles. [Fukushima–Ueki, arXiv:1012.2507 and 1012.2508](https://arxiv.org/abs/1012.2508) analyze a different perturbed lattice with unbounded displacements and clearing/capacity mechanisms. The bounded, nonmonotone continuum displacement model here does not reduce to any of those additive or unbounded-clearing models. The new work is the exact homogenized kinetic lower bound and phase locking from Part II while retaining the true cell-energy budget; the parity product with microscopic energy levels; and the matched Feynman–Hellmann construction converting the cost back into an actual displacement trial. Searches for the same bounded displacement regime and exact nonlinear rate, including public AI/Git, did not find the stated theorem; this is a bounded literature check. Part II handles slow variation where the leading shape is an effective ellipsoid with a first Dirichlet mode; (2) instead allocates a genuine fraction of the target energy to the microscopic allowance and its optimal cost profile is spatially inhomogeneous. No claim is made here about a conditioned disorder shape, regularity/uniqueness of nonlinear minimizers, or global localization.


## Part IV: Several rare low levels in a bounded random displacement field

**Exact joint costs, two effective wells, and a three-level cluster.**

**Abstract.** For the multidimensional bounded continuum random displacement model, we compute the leading logarithmic probability that the first \(k\) Dirichlet eigenvalues in the same growing box fall below prescribed multiples of the small energy scale above the spectral bottom. The threshold vector is arbitrary and fixed, and a sufficiently large but fixed rescaled box suffices. The answer is a volume-constrained optimization for the **joint** spectrum of the homogenized operator associated with a minimizing checkerboard. The result allows atomic corner displacements. For an equal threshold the second level has exactly twice the one-level cost and selects two effective ellipsoids; the first two levels then coalesce on the energy scale being considered. In dimensions two and three the three-level cost is strictly between two and three times the one-level cost. In particular it is exponentially cheaper to realize a cluster of three low levels than to pay for three independent optimal one-level droplets. This is a fixed-macroscopic-box rare-event law, not an unfolded point-process theorem.

### 1. Model and statements

Let \(d\ge2\), \(0<r<1/4\), \(a_*=1/2-r\), \(Q=(-1/2,1/2)^d\), \(G=[-a_*,a_*]^d\), and \(\mathcal C=\{-a_*,a_*\}^d\), with \(B=2^d\). Let \(q_0\) be real, smooth, separately even in all coordinates and supported in \([-r,r]^d\). It need not have a fixed sign. The i.i.d. displacements \(\omega_i\) for \(i\in\mathbb Z^d\) have probability law \(\mu\) with \(\mathcal C\subseteq\operatorname{supp}\mu\subseteq G\). In the notation of [BLS, KLNS], \(e(b)\) is the Neumann ground energy of \(-\Delta+q_0(\cdot-b)\) on \(Q\); we exclude the exceptional case \(e\equiv0\). Put
\[
 H_\omega=-\Delta+\sum_{i\in\mathbb Z^d}q_0(\cdot-i-\omega_i),
 \qquad E_0=\inf\sigma(H_\omega)\quad\text{a.s.}
\]
The minimizing periodic configurations in [BLS, Prop. 2.1 and Thm. 2.3(b)] are the translates of the \(2\)-periodic checkerboard with corner \(c_i^*=((-1)^{i_\ell}a_*)_{\ell=1}^d\), and \(E_0=e(c)\) at each corner \(c\).

For \(s>0\) let \(p_c(s)=\mu(\overline{B(c,s)})\) and let
\[
 S(s)=\sum_{c\in\mathcal C}-\log p_c(s).
\]
We impose the same slow variation as [Part II]:
\[
 S(cs)/S(s)\longrightarrow1\quad(s\downarrow0)
 \quad\text{for every constant }c>0.                                  \tag{1}
\]
For small \(s\) the corner neighborhoods are disjoint, so \(S(s)\ge B\log B\) by AM–GM. Every fully corner-supported atomic law satisfies (1). So do power-order corner probabilities, with possibly unequal exponents. The thinner regular-variation variational law of [Part III] is a different regime and is not assumed here.

For the positive periodic ground state \(\psi_*\) of a minimizing checkerboard, normalize the squared \(L^2\) norm to one in each unit cell. With \(a(y)=\psi_*^2(y)\), use the effective matrix \(D\) given by
\[
 \xi\cdot D\xi=\min_{\chi\ {\rm 2\!-\!periodic}}
       \langle a|\xi+\nabla\chi|^2\rangle .
\]
The mean of \(a\) is one, and every phase, being a translate, has the same positive definite \(D\). Denote the \(j\)-th Dirichlet eigenvalue of \(-\nabla\cdot D\nabla\) on a finite-measure quasi-open set \(U\) by \(\lambda_j^D(U)\), with multiplicities. We use \(H^1_0(U)=\{f\in H^1(\mathbb R^d):\tilde f=0\ \text{quasi-everywhere off }U\}\), where \(\tilde f\) is the quasi-continuous representative and capacity is Sobolev \(H^1\) capacity. For \(k\ge1\) and \(0<s_1\le\cdots\le s_k<\infty\), define
\[
 \mathcal V_D(\boldsymbol s)
   =\inf\{|U|:\ U\ {\rm quasi\!-\!open},\ \lambda_j^D(U)\le s_j
                       \ (1\le j\le k)\}.                             \tag{2}
\]
This is finite, strictly positive, and the infimum is achieved by a bounded set, as proved in §2. For an equal threshold of one write \(V_j=\mathcal V_D(\underbrace{1,\ldots,1}_{j})\). Put
\[
 {\cal E}=D^{1/2} B(0,j_{d/2-1,1}),\qquad V_*:=|{\cal E}|,
\]
where \(j_{\nu,1}\) is the least positive zero of \(J_\nu\). Then \(V_1=V_*\) by Faber–Krahn.

Given a fixed open macroscopic cube \(\Omega\), let \(\varepsilon=\sqrt t\). The microscopic Dirichlet box \(\Lambda_\varepsilon\) consists of all \(i+Q\) with scaled closures inside \(\Omega\), including their common internal faces (equivalently, take the interior of the union of those closed cells). Its \(j\)-th true Dirichlet energy for \(H_\omega\) is denoted \(E_j(\varepsilon,\omega)\). We write
\[
 A_\varepsilon(\boldsymbol s)
 =\bigcap_{j=1}^k\{E_j(\varepsilon,\omega)\le E_0+s_jt\},
 \qquad t=\varepsilon^2.                                              \tag{3}
\]

**Theorem 1 (joint spectrum).** For each \(k,\boldsymbol s\) and any fixed \(\Omega\) containing a translate of the closure of a bounded minimizer of (2) strictly inside, one has
\[
 \boxed{\lim_{t\downarrow0}\frac{t^{d/2}}{S(t)}
       [-\log\mathbb P(A_{\sqrt t}(\boldsymbol s))]
          =\frac{\mathcal V_D(\boldsymbol s)}{B}.}                     \tag{4}
\]
In particular there is a finite side length, depending on \(d,k,D,\boldsymbol s\), above which every fixed cube qualifies. For smaller fixed cubes the lower bound on the negative log probability in (4) still holds; no matching claim is made if the prescribed optimal shape cannot fit. The statement is a joint lower-orthant rate at fixed \(k\); it does not assert an LDP for rectangles with upper and lower endpoints or for \(k\) growing with \(t^{-1}\). It recovers the known one-level box rate in [Part II] at \(k=1\).

We specify the meaning of the shape conclusions. Let \(u^1,\ldots,u^k\) be a real orthonormal frame of the first \(k\) Dirichlet eigenfunctions in their energy order, with any choice within multiplicities. If \(c_i\) is a rounded nearest corner to \(\omega_i\) with a fixed tie rule, define its phase \((\sigma_i)_\ell=(-1)^{i_\ell}(c_i)_\ell/a_*\). Let \(\psi_b\) be the positive normalized Neumann ground state in the single cell at displacement \(b\). The signed projected frame \((\Phi_\sigma^a)_{\sigma,a}\) consists of the step functions
\[
 \Phi_\sigma^a(x)=\varepsilon^{-d/2}
     \langle \psi_{\omega_i}(\cdot-i),u^a\rangle_{L^2(i+Q)}
                  \mathbf1_{\{\sigma_i=\sigma\}},\quad
            x\in\varepsilon(i+Q),                                     \tag{5}
\]
extended by zero. The limit frame class \(\mathcal K(\Omega,\boldsymbol s)\) consists of real \(H^1_0(\Omega)\) functions \(F_\sigma^a\) with
\[
 \begin{gathered}
 \sum_\sigma\langle F_\sigma^a,F_\sigma^b\rangle=\delta_{ab},\qquad
 \left(\sum_a|F_\sigma^a|^2\right)\left(\sum_a|F_{\sigma'}^a|^2\right)=0
                  \quad\text{a.e. for }\sigma\ne\sigma',\\
 \sum_\sigma \int \nabla\Big(\sum_{a\le j}v_a F_\sigma^a\Big)\cdot
           D\nabla\Big(\sum_{a\le j}v_a F_\sigma^a\Big)
       \le s_j\sum_{a\le j}v_a^2
              \quad (v\in\mathbb R^j,\quad 1\le j\le k).
 \end{gathered}                                                       \tag{6}
\]
The symbol \(\delta_{ab}\) here is the Kronecker delta. Define the occupied volume of the frame by
\[
 {\cal U}(F)=\sum_\sigma |\{x:\sum_a|F_\sigma^a(x)|^2>0\}|.
\]
The set \(\mathcal M(\Omega,\boldsymbol s)\) is the subset of \(\mathcal K(\Omega,\boldsymbol s)\) with \({\cal U}(F)=\mathcal V_D(\boldsymbol s)\).

**Theorem 2 (conditional frames and concrete low levels).** Under the box assumption of Theorem 1, \(\mathcal M(\Omega,\boldsymbol s)\) is nonempty and compact in \(L^2\). For every \(\eta>0\), there is \(c_\eta>0\) such that for all sufficiently small \(t\),
\[
 \mathbb P\big(\operatorname{dist}_{L^2}(\Phi,\mathcal M)>\eta\
              \big|\ A_{\sqrt t}(\boldsymbol s)\big)
       \le \exp[-c_\eta S(t)t^{-d/2}].                                 \tag{7}
\]
The upper estimate is uniform in the ordered orthonormal frame chosen at finite-scale degeneracies: it also bounds the event that some such frame is far. The following statements use a fixed box large enough for the specified threshold vectors.

* For \(k=2,\boldsymbol s=(1,1)\), \(V_2=2V_*\). The class \(\mathcal M\) consists precisely of two translates of \({\cal E}\), with disjoint interiors contained in \(\Omega\) up to its boundary, and one checkerboard phase on each ellipsoid. The two phases may agree or differ. The limit frame is any orthonormal basis obtained by rotating the two \(L^2\)-normalized positive ellipsoid ground states (each embedded in its respective phase). This is a statement about the two-dimensional low subspace, not an assignment of each ordered finite-volume eigenfunction to a single ellipsoid. Moreover conditionally on \(E_2\le E_0+t\), \((E_1-E_0)/t\) and \((E_2-E_0)/t\) both converge to one, with exponentially small probability of any fixed downward deviation on the scale \(S(t)t^{-d/2}\).
* For \(d=2,3\) and \(k=3,\boldsymbol s=(1,1,1)\), one has \(2V_*<V_3<3V_*\). Every member of \(\mathcal M\) has a single active checkerboard phase, though the precise minimizing shape is not asserted. If \(p_j(t)=\mathbb P(E_j\le E_0+t)\) in the same sufficiently large cube, this gives
\[
     \lim_{t\downarrow0}\frac{t^{d/2}}{S(t)}
          \log\frac{p_3(t)}{p_1(t)^3}
         =\frac{3V_*-V_3}{B}>0.                                       \tag{8}
\]
The cost comparison refers to the full three-level event at the **equal** threshold, not to general unequal levels or to the level spacing on a finer energy scale.

### 2. The deterministic volume problem

For \(U=D^{1/2}W\) one has \(\lambda_j^D(U)=\lambda_j^{I}(W)\) and \(|U|=\sqrt{\det D}|W|\), by the unitary linear change of variables. On unit-volume Euclidean quasi-open sets minimize the continuous, coordinate-wise nondecreasing function
\[
       \max_{1\le j\le k}\lambda_j^I(W)/s_j .
\]
Its minimum \(m_*\) is achieved in a bounded set by Mazzoleni–Pratelli, Theorem A [MP]. Both \(m_*>0\) (Faber–Krahn for the first) and \(m_*<\infty\) (e.g. balls). Dilation gives \(\mathcal V_D(\boldsymbol s)=\sqrt{\det D}\,m_*^{d/2}\) with a bounded minimizer: a unit-volume minimizer dilated by \(\sqrt{m_*}\) has all thresholds, and any feasible \(W\) after rescaling to unit volume gives \(m_*\le |W|^{2/d}\). Also \(\mathcal V_D(c\boldsymbol s)=c^{-d/2}\mathcal V_D(\boldsymbol s)\).

For a frame satisfying (6), set \(f^a=\sum_\sigma F_\sigma^a\) and \(U=\{(\sum_{\sigma,a}|\widetilde F_\sigma^a|^2)^{1/2}>0\}\), a quasi-open set formed from quasi-continuous representatives. The \(f^a\) belong to \(H^1_0(U)\). Orthogonality of different phases and vanishing of Sobolev gradients a.e. on zero sets show that their pairwise \(L^2\) and energy products are exactly the sums of the corresponding phase products. The scalar frame therefore obeys the same ordered min-max bounds, and \(\lambda_j^D(U)\le s_j\) for all \(j\). Since the phase supports are disjoint a.e., \(|U|={\cal U}(F)\). Hence
\[
  {\cal U}(F)\ \ge\ \mathcal V_D(\boldsymbol s).                        \tag{9}
\]
Conversely, when a bounded minimizer fits inside the cube, its first ordered orthonormal eigenfunctions in a single phase give a frame satisfying (6) with volume at most that of the minimizer. By (9) this volume is precisely \(\mathcal V_D\). A frame in (6) has bounded \(H^1\) norm by taking coordinate vectors and \(j=k\). Rellich compactness, closure of orthonormality and phase disjointness under strong \(L^2\), and weak lower semicontinuity of the inequalities in (6) make \(\mathcal K\) compact. The volume is lower semicontinuous by passing to almost everywhere limits and using Fatou on the positive sets. This proves that \(\mathcal M\) is nonempty and compact and that \({\cal U}\) has a strict gap above \(\mathcal V_D\) on a nonempty closed subset a positive \(L^2\) distance from \(\mathcal M\).

### 3. Deterministic convergence of the entire ordered spectral frame

We give the signed, simultaneous extension of the principal-state estimates of [Part II, §§2–3]. All constants below may depend on \(q_0,d,\Omega\) and \(k,\boldsymbol s\), but not on the realization or on \(\varepsilon\). Write
\[
 F_i(b;u)=\int_{i+Q}(|\nabla u|^2+(q_0(x-i-b)-E_0)|u|^2),\qquad
 R_i=\operatorname{dist}(\omega_i,\mathcal C).
\]
Each shifted Neumann cell form is nonnegative. The quantitative KLNS cell bound gives \(e(\omega_i)-E_0\ge \beta R_i\) for a fixed \(\beta>0\). Therefore, using the Lipschitz constant of \(q_0\),
\[
 F_i(c_i;u)+R_i\|u\|_{2,i}^2\le C F_i(\omega_i;u).                    \tag{10}
\]
The pair of rounded adjacent cells is matched exactly when their \(\sigma_i\)'s are equal. Otherwise call that face bad. Across a matched pair the normalized Neumann ground state is the reflected gluing of the two corresponding normalized cell ground states, divided by \(\sqrt2\); its energy is \(E_0\), and the next eigenvalue is uniformly separated since only finitely many patterns enter. Across a bad pair the Neumann ground energy is strictly greater than \(E_0\). Indeed equality would allow even reflection across the outer faces, producing a \(2\)- or \(4\)-periodized \(E_0\) ground state with the bad pair still present. This contradicts the periodic classification in [BLS]. Equivalently, this is the two-cell estimate used in [Part II]. Mixed Dirichlet–Neumann forms on a cell abutting a Dirichlet wall are also uniformly strictly above \(E_0\) for all displacements: equality at any displacement would require the normalized positive Neumann ground state to have zero trace on a full face. Continuity on the compact set of displacements and finitely many wall directions makes the gap uniform.

Let \(p_i(u)=\langle\psi_{\omega_i}(\cdot-i),u\rangle_{2,i}\), and \(p_i^\circ(u)\) the same with \(c_i\) in place of \(\omega_i\). The functions \(\psi_b\) are uniformly positive and bounded, have a uniformly positive gap to the next Neumann energy, and are Lipschitz in the displacement in \(C^0(\overline Q)\). These facts follow from compactness and the simple ground eigenvalue, the spectral projection estimate for the bounded potential change, and elliptic regularity for the difference equation. One can reflect to a fixed torus of side two for the last estimate; the shifted smooth sites and their jets vanish at every support-touching face, so the reflected potentials have uniform smoothness and Lipschitz difference bounds. Consequently
\(|p_i(u)-p_i^\circ(u)|^2\le C R_i^2\|u\|_{2,i}^2\).
The matched-pair gap controls \(|p_i^\circ-p_j^\circ|^2\) by the rounded shifted pair energy (compare with the projection on its ground state); on bad pairs the pair gap controls \(\|u\|_{2,i}^2+\|u\|_{2,j}^2\). Adding these inequalities and (10), with each cell counted only at most \(2d\) times, gives
\[
 \begin{split}
 \sum_{\langle i,j\rangle\ {\rm matched}}|p_i(u)-p_j(u)|^2
 &+\sum_{\langle i,j\rangle\ {\rm bad}}(\|u\|_{2,i}^2+\|u\|_{2,j}^2)
      +\sum_{i\ {\rm wall}}\|u\|_{2,i}^2
      +\sum_i R_i\|u\|_{2,i}^2\\
 &\le C\sum_i F_i(\omega_i;u).                                        \tag{11}
 \end{split}
\]
For the wall use the mixed gap just established. This estimates signed projections, not differences of the magnitudes of excited waves.

On \(A_\varepsilon(\boldsymbol s)\), the span of \(u^1,\ldots,u^j\) has shifted form at most \(s_j\varepsilon^2\|u\|_2^2\), for each \(j\). In particular (11) for each \(u^a\) gives a uniform discrete \(H^1\) bound on the phase step functions (5), including their extension by zero at the box boundary. On a matched edge use the squared difference in (11); on a bad edge the vector difference squared is the sum of the two signed squares, each bounded by the cell mass squared. Scaling the discrete gradient multiplies the sum by \(\varepsilon^{-2}\). Standard multilinear interpolation on the centers of the grid thus gives bounded \(H^1\) interpolants with \(L^2\) difference \(O(\varepsilon)\) from the step functions. To see this, on each elementary cube of centers subtract a fixed vertex value and bound each difference through at most \(d\) edge differences. The basis derivatives are \(O(\varepsilon^{-1})\) and the cube has volume \(\varepsilon^d\). Bounded overlap gives the gradient estimate; the same estimate without the derivative gives squared \(L^2\) difference bounded by \(\varepsilon^2\) times the gradient estimate. Zero exterior cells ensure the interpolants vanish outside an \(O(\varepsilon)\) neighborhood of \(\Omega\). Rellich, on a slightly larger fixed cube, gives subsequential strong \(L^2\) limits \(F_\sigma^a\). Their zero extension and the Lipschitz boundary of \(\Omega\) place them in \(H^1_0(\Omega)\). Products of squared norms of different phase vectors vanish a.e. in the limit, by strong \(L^2\) and almost everywhere subsequences.

Let \(P_\varepsilon\) be the orthogonal projection onto the direct sum over all cells of their actual one-dimensional Neumann ground spaces. The uniform cell gap gives
\[
     \|(I-P_\varepsilon)u\|_2^2
        \le C\sum_i F_i(\omega_i;u)
        \le C s_j\varepsilon^2\|u\|_2^2\quad(u\in{\rm span}\{u^a:a\le j\}).
                                                                         \tag{12}
\]
Thus \(\sum_i p_i(u^a)p_i(u^b)=\delta_{ab}+O(\varepsilon^2)\), since the discarded parts are orthogonal to all projected parts and each discarded norm is \(O(\varepsilon)\). This is exactly the joint limiting Gram identity in (6). There is no loss of rank at a sign change or a degeneracy.

For clarity we prove the effective liminf for **any** real linear combination \(u=\sum_{a\le j}v_a u^a\) with fixed coefficients. Its same phase projections converge to \(F_\sigma=\sum_{a\le j}v_a F_\sigma^a\). On the scaled cells set
\[
 U_\varepsilon(x)=\varepsilon^{-d/2}u(x/\varepsilon),\qquad
 h_i(x)=U_\varepsilon(x)/\psi_{\omega_i}(x/\varepsilon-i),\qquad
 a_i^\varepsilon(x)=\psi_{\omega_i}^2(x/\varepsilon-i).
\]
The exact ground-state transform on each Neumann cell, with no term on its outer face, is
\[
 \varepsilon^{-2}\sum_i F_i(\omega_i;u)
  =\sum_i\int_{\varepsilon(i+Q)} a_i^\varepsilon|\nabla h_i|^2
     +\varepsilon^{-2}\sum_i(e(\omega_i)-E_0)\|u\|^2_{2,i}.              \tag{13}
\]
This follows by testing the ground-state equation with \(\psi_{\omega_i}|u/\psi_{\omega_i}|^2\) and approximating by smooth \(u\); the same proof applies to signed \(u\). Both terms on the right are nonnegative. By (12) and uniform lower bounds on the \(\psi_b\), extending \(h_i\) by the phase indicators gives \(h_{\varepsilon,\sigma}\to F_\sigma\) strongly in \(L^2\).

Fix \(\delta>0\) and use the odd truncation \(\theta_\delta(z)=\operatorname{sgn}(z)(|z|-\delta)_+\), not the positive-part projection of a signed eigenfunction. Put \(H_{\varepsilon,\sigma}=\theta_\delta(h_{\varepsilon,\sigma})\). The sum of the \(L^1\) face jumps of \(H_{\varepsilon,\sigma}\) is \(O_\delta(\varepsilon)\). On bad faces the scaled trace inequality
\[
 \int_{\rm face}|h_i|^2\le C\big(\varepsilon^{-1}\|u\|_{2,i}^2+
                   \varepsilon\int_{\varepsilon(i+Q)}|\nabla h_i|^2\big)
\]
and (11), (13) bound the sum of squared face traces by \(O(\varepsilon)\); use \(|\theta_\delta(z)|\le |z|^2/\delta\). On a matched face the rounded \(\psi_{c_i}\), \(\psi_{c_j}\) agree there, and \(U_\varepsilon\) has one common trace. The two \(h\) traces therefore have the same sign and comparable absolute values. The jump before truncation is bounded by \(C(R_i+R_j)\min(|h_i|,|h_j|)\), using the positive lower bounds and Lipschitz displacement dependence of the \(\psi_b\). If truncation leaves a nonzero jump, at least one of their absolute values exceeds \(\delta\), so both are bounded below by \(c\delta\). The jump of their odd truncations is then at most \(C\delta^{-1}(R_i|h_i|^2+R_j|h_j|^2)\). Sum the weighted trace inequality and use (11), (13) and boundedness of \(R_i\). At the exterior Dirichlet faces the trace is zero. This proves the stated \(L^1\) jump bound.

For a coordinate vector \(e_\ell\) let \(p_{\sigma,\ell}(y)=a_\sigma(y)(e_\ell+\nabla\chi_{\sigma,\ell}(y))\) be the smooth periodic divergence-free corrector flux for phase \(\sigma\). Its average is \(De_\ell\), and
\(\langle a_\sigma^{-1}p_{\sigma,\ell}\cdot p_{\sigma,j}\rangle=D_{\ell j}\)
by the cell equations. For a compactly supported smooth macroscopic vector \(\xi\), use \(p^\varepsilon=\sum_\ell\xi_\ell(x)p_{\sigma,\ell}(x/\varepsilon)\). On the cells of phase \(\sigma\) and \(|h_i|>\delta\), quadratic duality bounds the corresponding kinetic energy below by
\[
 2\int \nabla_{\mathrm{br}}H_{\varepsilon,\sigma}\cdot p^\varepsilon
 -\int_{\{\sigma_i=\sigma,\,|h_i|>\delta\}}
                (a_i^\varepsilon)^{-1}|p^\varepsilon|^2.
\]
In the second term replacing the inverse weight by \(a_\sigma^{-1}(x/\varepsilon)\) costs \(O_\delta(\varepsilon^2)\), by the cell Lipschitz estimate, (11) and \(|\{|h_i|>\delta\}|\le C\delta^{-2}\|u\|_{2,i}^2\) in each scaled cell. Enlarge the negative integration to the full common cube. In the first term integrate by parts on the cells; flux is bounded and the \(L^1\) jump sum is \(o(1)\). Its microscopic divergence vanishes, and the remaining divergence contains only derivatives of \(\xi\). Strong \(L^2\) convergence of \(H_{\varepsilon,\sigma}\), periodic averaging and a second integration by parts give the limit lower bound
\[
      2\int\nabla\theta_\delta(F_\sigma)\cdot D\xi-\int \xi\cdot D\xi.
\]
Supremize over \(\xi\), sum over the finitely many phases, and let \(\delta\downarrow0\). The gradients of the truncations converge strongly in \(L^2\) because the Sobolev gradient vanishes a.e. where \(F_\sigma=0\). The nonnegative second term of (13) may be dropped. The resulting bound is
\[
 \sum_\sigma \int \nabla F_\sigma\cdot D\nabla F_\sigma
             \le\liminf_{\varepsilon\downarrow0}
                     \varepsilon^{-2}\sum_iF_i(\omega_i;u)
             \le s_j\sum_{a\le j}v_a^2.                               \tag{14}
\]
The convergence subsequence is the one of the complete projected frame, not one selected for the particular coefficients. Our deterministic argument works for every \(j,v\) on that subsequence (or first use rational vectors and extend by continuity). Thus all limit frames obey (6), and compactness gives uniform convergence of their distance to \(\mathcal K\) to zero over the event (3), even when the ordered eigenframe is not unique. The largest distance over choices of an eigenframe is measurable: eigenvalues and their spectral subspaces are measurable for the finite-box self-adjoint family, a measurable frame is obtained by selection and Gram–Schmidt from a countable fixed dense set, and the allowable choices then form the finite products of compact orthogonal groups in the tied blocks. The distance function is continuous in each of those choices.

### 4. Probability upper bound by finitely many prescribed patterns

This step applies to the whole limit class \(\mathcal K(\Omega,\boldsymbol s)\) or to any closed restricted subclass capturing a specified event. Suppose all possible limit frames of that event belong to a compact class \(\mathcal H\) with \(\inf_{\mathcal H}{\cal U}\ge V\). The deterministic result in §3 gives uniform \(L^2\) proximity to the class, by subsequence contradiction. If the class is empty, the event is impossible for all sufficiently small \(t\).

For any small \(\zeta>0\), one can select a fixed \(\delta>0\) such that each \(F\in\mathcal H\) has total measure at least \(V-\zeta\) on the disjoint sets \(\{x:(\sum_a|F_\sigma^a|^2)^{1/2}>2\delta\}\). Otherwise select a sequence of thresholds decreasing to zero and violating frames, take an almost-everywhere convergent subsequence, and use Fatou on the strict-positive supports of its limit. The \(L^2\) distance between the amplitude arrays \(((\sum_a|F_\sigma^a|^2)^{1/2})_\sigma\) is bounded by the \(L^2\) distance between frames. Take a finite sufficiently fine frame net with centers in \(\mathcal H\). For each center approximate its disjoint superlevel sets in measure by disjoint finite unions of cubes \(P_\sigma\) with closures inside \(\Omega\), to total error at most \(\zeta\). For example, approximate the disjoint indicator partition on a common dyadic mesh, label cubes where one phase set occupies more than half of the volume, and discard boundary cubes in a vanishing collar. Lebesgue differentiation gives the measure approximation. These are finitely many deterministic labeled patterns of total volume at least \(V-O(\zeta)\).

If an event frame at the finite scale is sufficiently close to a net center, the measure in the \(P_\sigma\)'s where its amplitude is less than \(\delta\) is at most \(C\zeta\). On the center's superlevel set this follows from Chebyshev with the \(L^2\) frame error divided by \(\delta^2\); elsewhere use the measure approximation. Among the whole scaled cells in \(P_\sigma\) whose phase array has amplitude at least \(\delta\), we have \(\sigma_i=\sigma\) and
\(\sum_a\|u^a\|_{2,i}^2\ge\varepsilon^d\delta^2\).
Summing (11) over the frame bounds \(\sum_i R_i\sum_a\|u^a\|_{2,i}^2\le C\varepsilon^2\). Hence the scaled volume of cells where that amplitude condition holds but \(R_i>Kt\) is at most \(C/(K\delta^2)\), where \(K\) is a fixed cutoff chosen after \(\delta,\zeta\). Choose \(K\) making this at most \(\zeta\). Therefore all but \(C\zeta\varepsilon^{-d}+o(\varepsilon^{-d})\) labeled cells in at least one deterministic pattern must be within \(Kt\) of its prescribed checkerboard corner.

The number of cells prescribing each \(c\in\mathcal C\), times \(\varepsilon^d\), equals \(\sum_\sigma |P_\sigma|/B+o(1)\): every periodic phase bijects the \(B\) parity classes with the \(B\) corners, and a finite union of cubes has no volume in its boundary. For specified omissions, independence gives the product of \(p_c(Kt)\) for the remaining cells. Each omission sacrifices at most \(S(Kt)\) in negative log probability. The choice of at most \(C\zeta\varepsilon^{-d}+o(\varepsilon^{-d})\) omissions has log count at most \(\varepsilon^{-d}o_\zeta(1)\) for all small \(t\), by the binary entropy bound among \(O_\Omega(\varepsilon^{-d})\) cells; \(o_\zeta(1)\to0\) as \(\zeta\downarrow0\). The finite net contributes negligible log cost when \(t\to0\) with \(\zeta\) fixed. Thus for the specified event
\[
 \liminf_{t\downarrow0}\frac{t^{d/2}}{S(t)}[-\log\mathbb P(\text{event})]
        \ge V/B.                                                     \tag{15}
\]
In passing to the limit first use (1) with the fixed \(K\), together with the positive lower bound on \(S(t)\), then send \(\zeta\downarrow0\). No density or continuity of the single-site law enters this step. In particular, the omissions argument does not silently absorb a nonvanishing entropy term in the atomic case.

Apply (15) to \(\mathcal H=\mathcal K\) and use (9) to get the lower bound on negative log probability in (4). For frames a fixed positive distance from \(\mathcal M\), use the closed subclass of \(\mathcal K\) at distance at least that positive distance. The volume gap proved in §2 gives a strict improvement in (15). This estimate is also valid for the event that some allowable ordered frame is far: a violating frame may be selected in the deterministic compactness argument, and the label-net probability bound remains unchanged.

### 5. Matching joint lower bound on the probability

Choose a bounded minimizer \(U\) of (2) that fits in \(\Omega\) with a positive margin, after translation. Dilate it slightly about a fixed point: \(U_\ell\), \(1<\ell<1+\eta\), still fits with margin, and all target eigenvalue inequalities become strict. For prescribed small \(\rho>0\), take an open superset \(O\subset\Omega\) containing \(U_\ell\), of volume at most \(|U_\ell|+\rho\). This follows from quasi-openness by adjoining an open set of arbitrarily small Sobolev capacity and hence small volume, then intersecting with an open cube strictly inside \(\Omega\) containing \(\overline U_\ell\). Inclusion of the Dirichlet form spaces gives \(\lambda_j^D(O)\le\lambda_j^D(U_\ell)<s_j\). Approximate its first \(k\) orthonormal eigenfunctions in \(H^1_0(O)\) by real \(w^1,\ldots,w^k\in C_c^\infty(O)\). They can be taken so close that their Gram matrix is positive definite, and the top Rayleigh quotient on each span \(\{w^a:a\le j\}\) remains less than \(s_j\) by a positive margin. Indeed the finitely many Gram and energy matrix entries converge, and the maximum quotient on every fixed coefficient sphere is continuous when the Gram denominator is strictly positive. A finite union \(P\) of open cubes with closure in \(O\) can cover the common compact support, so \(|P|\le|O|\) and \(\partial P\) has measure zero.

Fix a single periodic checkerboard phase \(\sigma\). The scaled trial map, linear in \(w\), is
\[
       T_\varepsilon w(x)
       =\psi_\sigma(x/\varepsilon)\left(
          w(x)+\varepsilon\sum_{\ell=1}^d
                      \chi_{\sigma,\ell}(x/\varepsilon)\partial_\ell w(x)
                                 \right).
\]
It is supported in the chosen pattern. The true microscopic trial function is
\(\varepsilon^{d/2}T_\varepsilon w(\varepsilon x)\) on \(\Lambda_\varepsilon\).
For the perfect periodic displacement, the rescaled shifted form is the ground-state transform with weight \(a_\sigma\). Its Gram and energy matrices on the finite span converge to the continuum \(L^2\) and \(D\)-energy matrices. Indeed the main gradient of the bracket is \(\nabla w+\sum_\ell\nabla_y\chi_{\sigma,\ell}(x/\varepsilon)\partial_\ell w\), its remainder is \(O(\varepsilon)\) in \(L^2\), the mass weight averages to one, and the microscopic energy quadratic form averages to \(D\). Bilinear convergence follows by polarization, so the quotient estimates are uniform in each of the finite-dimensional spans.

At all cells intersecting the support pattern \(P\), require the true displacement to be within \(bt\) of the prescribed corner, where \(b>0\) is a fixed sufficiently small constant. At almost every point only its own cell's translated site potential can contribute. The difference of the true and the perfect potentials on the trial support is at most \(Cbt\) in \(L^\infty\). At the rescaled Rayleigh quotient level this error is at most \(Cb\), uniformly on all trial spans, and can be made smaller than the above minimum strict margin. For small \(t\) the actual true Dirichlet \(j\)-th eigenvalue is then at most \(E_0+s_jt\) for **every** \(j\le k\), by min-max; the approximate eigenfunctions need not solve the random problem. Independence and balanced parity counts in \(P\) give the limiting negative log cost \(|P|/B\) after normalization, using (1) with \(b\). Since \(|P|\le\ell^d\mathcal V_D(\boldsymbol s)+\rho\), send \(\rho\downarrow0,\ell\downarrow1\) to complete (4). The strict gap for the shape-restricted event in (15) relative to (4) proves (7).

### 6. Two-well rigidity and the three-level comparison

For \(\lambda_2^D(U)\le1\), the usual Hong–Krahn–Szegő argument works directly for the quasi-open Dirichlet spaces. Let \(g_1\ge0\) be a normalized first eigenfunction and choose a normalized \(g_2\perp g_1\) at the second eigenvalue. If \(g_2\) changes sign, weak testing with its positive and negative parts gives each nonzero part Rayleigh quotient \(\lambda_2^D(U)\le1\). If \(g_2\) has one sign, its absolute value and \(g_1\) are a.e. disjoint by orthogonality and each has quotient at most one. In both cases Faber–Krahn applied to the two disjoint Sobolev supports gives \(|U|\ge2V_*\); at equality both are translates of \({\cal E}\) up to null sets and fill \(U\) up to null sets. This equality conclusion uses the usual equality case of the Sobolev Faber–Krahn bound after the fixed linear change by \(D^{1/2}\); the spectral inequality and equality geometry are classical. Their disjoint union realizes \(\lambda_1^D=\lambda_2^D=1\).

If the equality-support two ellipsoids touch, they meet at most at a point (strict convexity and disjoint interiors); any \(H^1\) function supported in their union has zero exterior trace on either smooth boundary except at that one point. The traces therefore vanish on both boundaries, and the function is the sum of its two \(H^1_0\) restrictions. This is true also for separated ellipsoids. In particular the quadratic form on this support is the direct sum of the Dirichlet forms, with two ground modes at one and with the rest strictly above one. (On the original quasi-open space a possible additional constraint cannot lower these eigenvalues.) If a frame in (6) has minimal volume \(2V_*\), its scalar frame must span exactly those two modes, because all its combinations have form at most their squared norms. The phase assignment on each ellipsoid is constant: take the scalar combination equal to the positive ground state there and zero on the other ellipsoid, and divide each of its phase components by the positive ground state locally in the ellipsoid. Those ratios lie in \(H^1_{\rm loc}\) and take only the values zero and one a.e., by disjointness. Their gradients vanish (differentiate \(f^2=f\) for these bounded functions), so each is constant on the connected ellipsoid. This choice fixes the phase for the entire frame where that ground state is nonzero. Conversely, any two such ellipsoids and assignments, with any orthogonal mixing of the two normalized modes, give a member of \(\mathcal M\). This proves the stated equality class; it does not assert that every tangency or assignment occurs with the same subleading weight.

For \(0<\delta<1\) a bounded minimizer for \(\mathcal V_D(1-\delta,1)\) exists by §2. At volume \(2V_*\) the equality geometry just proved would force \(\lambda_1^D\ge1\), so \(\mathcal V_D(1-\delta,1)>2V_*\). Apply the probability upper bound (15) at this threshold and use the denominator rate in (4) for \((1,1)\). Conditionally on \(E_2\le E_0+t\), a scaled \(E_1\) below \(1-\delta\) has exponentially small probability. The same is true for scaled \(E_2\) below \(1-\delta\) by ordering. This establishes scaled coalescence without any claim about a tunneling-scale splitting.

For the third level, a bounded minimizer exists and cannot have volume \(2V_*\), because the two equality ellipsoids of the second-level problem have their third Dirichlet energy strictly above one, including for any smaller quasi-open Dirichlet form space with that support. Thus \(V_3>2V_*\). The ball of radius \(j_{\nu+1,1}\), \(\nu=d/2-1\), has at least three eigenvalues at most one: its radial ground state and two independent first angular modes. Hence
\[
       V_3/V_*\ \le\ (j_{\nu+1,1}/j_{\nu,1})^d .
\]
For \(d=2\) one has \(j_{1,1}<4\) and \(j_{0,1}>7/3\). For a direct check, the alternating series of \(J_1(4)/2\) is bounded above by its sum through degree four in \(u=4\), \(1-2+4/3-4/9+4/45<0\), with the remaining terms decreasing in modulus. For \(J_0(x)\) on \(0\le x\le7/3\), the lower alternating bound \(1-u+u^2/4-u^3/36\), \(u=x^2/4\), is decreasing on this interval and positive at \(u=49/36\) (value \(53747/1679616\)). Thus \((j_{1,1}/j_{0,1})^2<(12/7)^2<3\). For \(d=3\), \(j_{1/2,1}=\pi\) and \(j_{3/2,1}\) is the first positive nonzero root of \(\tan x=x\) in \((\pi,3\pi/2)\). It is below \(4.5\): the tangent there is \(\cot(3\pi/2-4.5)>(1-.213^2/2)/.213>4.5\). Then \((4.5/\pi)^3<3\) using \(\pi>3.14\). This proves \(V_3<3V_*\) for these two dimensions.

For a three-frame at the minimal volume, its disjoint phase supports \(U_\sigma\) can be treated as a direct sum of quasi-open Dirichlet spaces. By (6) this direct sum has at least three eigenvalues at most one. If the levels require several phases, one may distribute three among them as \(2+1\) or \(1+1+1\); Faber–Krahn and the \(V_2\) inequality cost at least \(3V_*\) either way. Since the total volume is smaller, some one phase supplies three levels. Its volume is at least \(V_3\), leaving no positive volume for another phase. This proves the claimed single-phase conclusion without identifying the minimizer of the third Dirichlet eigenvalue. Finally (8) follows by subtracting the respective true rates (4). It is not a contradiction to spectral Poisson laws on other scales or in other models.

### 7. Sources and limits of originality

- **[BLS]** J. Baker, M. Loss and G. Stolz, *Low energy properties of the random displacement model*, J. Funct. Anal. 256 (2009), 2722–2740, [author version](https://arxiv.org/pdf/0808.0670#page=3), Proposition 2.1 and Theorem 2.3(b). **[KLNS]** F. Klopp, M. Loss, S. Nakamura and G. Stolz, *Localization for the random displacement model*, Duke Math. J. 161 (2012), 587–621, [author version](https://arxiv.org/pdf/1007.2483#page=13), Corollary 2.7, (33), Lemmas 3.2–3.3 and Theorem 3.5. These give the correct original cell gap/rounding and periodic scope; their quoted assumptions on the distribution for unrestricted localization are not being inferred for the singular laws here. Their Lifshitz discussion following Theorem 3.5 concerns the IDS rather than the multi-level event (3).
- **Earlier parts.** Part II, Sections 2–5, establishes the deterministic ground-state transform, truncated-flux estimates, slowly varying probability cost and one-level shape. Part III gives the corresponding thin-corner rate, not a multilevel theorem in that regime.
- **[MP]** D. Mazzoleni and A. Pratelli, *Existence of minimizers for spectral problems*, J. Math. Pures Appl. 100 (2013), 433–453, [Theorem A](https://cvgmt.sns.it/media/doc/paper/1703/Mazzoleni_Pratelli.pdf#page=2). The shape optimization existence, Faber–Krahn and Hong–Krahn–Szegő are classical inputs, not the probabilistic conclusions. The version of the second-eigenvalue stability and its equality used for comparison is L. Brasco and A. Pratelli, [*Sharp stability of some spectral inequalities*](https://cvgmt.sns.it/paper/1034/); our proof of the qualitative two-set reduction in §6 is included to handle quasi-open supports and phase labels.
- **Nearby spectral statistics.** F. Klopp, *Inverse tunneling estimates and applications to the study of spectral statistics of random operators on the real line*, [Theorem 0.1 and §5.2](https://webusers.imj-prg.fr/~frederic.klopp/papiers/min1d.pdf#page=2), already treats unfoldings of the actual **one-dimensional** random displacement model with continuous disorder under localization and an IDS increment assumption. This is not the multidimensional bounded-corner, fixed-macroscopic-box joint large deviation considered here. F. Germinet and F. Klopp, [*Spectral statistics for random Schrödinger operators in the localized regime*](https://ems.press/journals/jems/articles/11822), and J.-M. Combes, F. Germinet and A. Klein, [*Poisson statistics for eigenvalues of continuum random Schrödinger operators*](https://arxiv.org/abs/0807.0455), use localization/counting in different hypotheses or in the continuum alloy-type Anderson model. They do not imply (4) for arbitrary atomic corner laws. The two- and three-level conclusions are not Minami estimates, claims of absence of level repulsion, or statements about a Poisson limit. Targeted checks of literature, public AI indexes and Git found no same joint variational rate; no absolute priority is asserted.

This manuscript retains the original separately even, compactly supported site, \(r<1/4\), and nonexceptional cell hypotheses. It treats fixed \(d\ge2\) and fixed \(k,\boldsymbol s\) in a fixed scaled Dirichlet cube as \(t\downarrow0\), not large-scale unfolded spectra, the exact gap after coalescence, or optimal higher-eigenvalue shapes beyond the stated comparisons.


## Part V: The extreme eigenvalues of a bounded random displacement field

**A simple Poisson process at the Lifshitz edge, including atomic disorder.**

**Abstract.** We prove a joint Poisson limit for the lowest Dirichlet eigenvalues, unfolded by the integrated density of states, and their macroscopic centres. We treat the original multidimensional continuum random displacement Hamiltonian. This includes completely atomic corner laws and sign-changing single-site potentials. The joint low-level large deviations in a droplet-sized box do not alone give this limit. The new local ingredient is an ordered switch for the *ground energy*: a mismatched pair surrounded by a fixed checkerboard collar can be advantageously replaced, uniformly for positive incident data, although the two potentials need not be ordered. We use it in a relative small-interval bound. A partition of unity allowing different energy errors in the interior and near the cuts then identifies the intensity with the true infinite-volume density-of-states measure. Neither a Minami estimate for general intervals nor infinite-volume localization is assumed.

### 1. Model and theorem

Let \(d\ge2,\ 0<r<1/4,\ a_*=1/2-r,\ Q=(-1/2,1/2)^d,\ G=[-a_*,a_*]^d\), and \({\cal C}=\{-a_*,a_*\}^d,\ B=2^d\). The potential \(q\) is real, smooth, separately even and supported in \([-r,r]^d\). Write \(e(b)\) for the Neumann ground energy of \(-\Delta+q(\cdot-b)\) on \(Q\); exclude \(e\equiv0\). Take i.i.d. displacement vectors with law \(\mu\) satisfying \({\cal C}\subseteq\operatorname{supp}\mu\subseteq G\). Put
\[
 H_\omega=-\Delta+\sum_{i\in\mathbb Z^d}q(\cdot-i-\omega_i),\qquad
 E_0=\inf\sigma(H_\omega)\quad\text{a.s.}
\]
Write \(N(E)\) for the right-continuous integrated density of states per unit volume, counting up to and including \(E\). Rectangles of whole cells include internal faces. All finite-volume eigenvalues below are Dirichlet unless specified otherwise. Each box operator depends only on the displacements in it.

By [BLS], \(E_0=e(c)\) at every corner and \(e(b)\ge E_0\) throughout \(G\). The periodic minimizers are translates of the checkerboard described below.

Take either of the following laws from the earlier rate theorems.

* **S (Part II and Part IV).** \(S(t)=\sum_{c\in{\cal C}}-\log\mu(\overline B(c,t))\) is slowly varying at zero, i.e. \(S(bt)/S(t)\to1\) for each fixed \(b>0\). This includes positive atoms at all corners, as well as power-order corner probabilities.
* **T (Part III).** For a nearest corner \(c(b)\) with fixed tie breaking, \(Y(b)=e(b)-E_0\), and a positive function \(A(t)\) regularly varying at zero with index \(-\alpha<0\),
\[
 \frac{-\log\mathbb P\{c(\omega_0)=c,\ Y(\omega_0)\le t\}}{A(t)}
 \longrightarrow\kappa_c\in[0,\infty),\qquad \sum_c\kappa_c>0 .
\]
Zero-cost corners in this display are allowed. This additional case is not used to narrow S.

Let \(\Lambda_L=(-1/2,L-1/2)^d,\ V=L^d,\ L\) an integer tending to infinity, and denote its eigenpairs in increasing order by \((E_{j,L},u_{j,L})\), including multiplicity, with a measurable choice of orthonormal basis at ties. Let \(Z_{j,L}\) be the barycentre of \(|u_{j,L}|^2 dx\) after the map \(x\mapsto (x+\tfrac12{\bf 1})/L\) to the unit cube.

**Theorem, energy part.** In S or T, \(\sum_j\delta_{V N(E_{j,L})}\) converges to a unit-rate simple Poisson point process on \([0,\infty)\), and with probability tending to one all levels in any fixed bounded unfolded range are simple. Counts use the true unmodified \(N\), not a smoothed or randomized version.

**Theorem, spatial refinement.** In the same setting,
\[
 \boxed{\displaystyle
 \sum_{j\ge1}\delta_{(V N(E_{j,L}),\, Z_{j,L})}
  \ \Longrightarrow\ \operatorname{PPP}(dy\,dz)
  \quad\text{on }[0,\infty)\times[0,1]^d .}                       \tag{1}
\]
The convergence is in law for vague convergence of locally finite point measures. The same holds with any measurable point of maximum of \(|u_{j,L}|\), rescaled as above. There is no cluster multiplicity and no extra factor for the \(2^d\) checkerboard phases. In particular the ordered unfolded energies converge jointly, for every fixed initial segment, to partial sums of independent mean-one exponentials, with independent uniform centres.

Here is the physical energy calibration. Let \(\psi\) be the positive periodic checkerboard ground state at \(E_0\), of squared mass one per cell, with displacements \(((-1)^{i_k}a_*)_{k=1}^d\) in cell \(i\). Set \(a=\psi^2\) and
\[
 \xi\cdot D\xi=\min_{\chi\ {\rm 2\!-\!periodic}}
       \langle a|\xi+\nabla\chi|^2\rangle,\qquad
 V_*=\big|D^{1/2}B(0,j_{d/2-1,1})\big|,
\]
where brackets average on a period and \(j_{\nu,1}\) is the first positive Bessel zero. The prior results give \(J(t):=-\log N(E_0+t)\sim I(t)\), with
\[
 \begin{array}{c|c|c}
  & I(t)&\text{regular-variation index of }J\text{ at zero}\\\hline
 {\rm S}&(V_*/B)S(t)t^{-d/2}&-\nu=-d/2\\
 {\rm T}&{\cal I} A(t)t^{-d/2}&-\nu=-d/2-\alpha .
 \end{array}                                                       \tag{2}
\]
For T put \(p=2\alpha/(1+\alpha)\), \(K_* = B^{-1}\sum_c\kappa_c^{1/(1+\alpha)}\), \(K_D(f)=\int\nabla f\cdot D\nabla f\), and
\[
 {\cal I}=K_*^{\alpha+1}\inf_{\|f\|_2=1,\ K_D(f)<1}
 \frac{(\int |f|^p)^{\alpha+1}}{(1-K_D(f))^\alpha}
\]
on \(H^1(\mathbb R^d)\cap L^p\). For fixed \(y>0\) set
\[
 e_L(y)=\inf\{E:N(E)\ge y/V\},\qquad t_L=e_L(1)-E_0 .
\]
Then
\[
 I(t_L)\sim\log V,\quad e_L(y)-E_0\sim t_L,\quad
 V N(e_L(y))\longrightarrow y .                                    \tag{3}
\]
Counts at the physical cutoffs \(e_L(y)\) converge jointly to the counts at \(y\) in (1). Each fixed \(E_{j,L}-E_0\) divided by \(t_L\) tends to one in probability. For atoms at every corner,
\(t_L\sim[(V_*/B)\sum_c(-\log\mu(\{c\}))/\log V]^{2/d}\).
On the log coordinate \(x=\log V-J(E-E_0)\) the limiting intensity is \(e^x dx\,dz\). The *exact* \(J\), not \(I\), is used in this coordinate: a relative \(o(1)\) in (2) need not be an additive \(o(1)\). We do not assert an affine energy normalization at the fluctuation scale.

### 2. Tail inputs and exclusion of pairs in a mesoscopic box

The only tail inputs required are (2) and the following bound for any fixed \(s>0\) and any whole-cell Dirichlet cube \(U_t\) of side at most \(C t^{-1/2}\):
\[
 \liminf_{t\downarrow0}\frac{-\log\mathbb P\{\lambda_2(U_t)\le E_0+st\}}{I(t)}
       \ \ge\ 2s^{-\nu}.                                           \tag{4}
\]
In S this is Part IV, Theorems 1–2: enlarge to a sufficiently large fixed rescaled cube and use the two-level volume \(2V_*\), then dilate. Integer translation preserves the law. For T we supply the proof in §8. No independence of overlapping cubes is presumed. We repeatedly use
\[
 \mathbb E\, n_U(E)\le |U| N(E),\qquad
 n_U(E_0+1)\le C_0|U|,                                               \tag{5}
\]
where \(n_U\) counts Dirichlet levels. The first follows by tiling with the given integer rectangle and Dirichlet bracketing, first at continuity points then by right continuity. The second follows by free comparison since the potential is uniformly bounded. As usual the thermodynamic expectation limit at continuity points follows from the ergodic IDS theorem (also used in Part I/B); tilings can use a sequence of integer cubes with sides divisible by every side of the given rectangle.

The first two assertions of (3) use only (2). Indeed \(N(E_0)=0,\ N(E_0+t)>0\) for \(t>0\), and \(t_L\downarrow0\). We have \(J(t_L)\le \log V\le J((1-\epsilon)t_L)\) for each fixed \(0<\epsilon<1\). Take ratios using regular variation and then send \(\epsilon\) to zero. Comparing \(J((1\pm\epsilon)t_L)\) with \(\log(V/y)\) gives the second assertion. In particular \(t=t_L=(\log V)^{-1/\nu+o(1)}\).

Choose powers
\[
 0<a_1<g<h<b<1/2,\qquad k:=3a_1/2-b>0.
\]
Choose \(\epsilon>0\) sufficiently small that
\(4\epsilon<\min\{k,(b-h)/d,1-2b\}\).
Choose a fixed \(\delta>0\) so small that \((1+5\delta)^{-\nu}>1-\epsilon/2\).
Set \(F_i=E_0+(1+i\delta)t\) for \(i=1,\ldots,5\). For all large \(L\),
\[
 N(F_5)\le V^{-1+\epsilon},\qquad
 \mathbb P\{\lambda_2(U_t)\le F_5\}\le V^{-2+2\epsilon}              \tag{6}
\]
for any fixed side constant in (4).

Partition \(\Lambda_L\) into rectangles \(P\) of integer sides comparable to \(L^b\), with no remainder (divide each coordinate into \(\lfloor L^{1-b}\rfloor\) nearly equal integer lengths). They are independent. Write \(m_P=\lambda_1(P)\). We claim
\[
 \sum_P\mathbb E\big[n_P(F_3){\bf1}_{n_P(F_3)\ge2}\big]=o(1).
                                                                         \tag{7}
\]
For a second eigenvalue below or equal to \(F_3\), the positive and negative parts of a real second eigenfunction are both nonzero and have Rayleigh quotient equal to that eigenvalue, by testing the weak equation. Extend them by zero and localize each by a smooth quadratic partition of unity on cubes of side \(C_\delta t^{-1/2}\) with squared gradients summing to at most \(\delta t\). Such partitions are obtained by scaling a fixed bounded-overlap translate cover with smooth cutoffs normalized by the square root of their squared sum. Enlarge supports to whole-cell open cubes. By the IMS identity, each part yields a nonzero localized test of quotient at most \(F_4\). The number of candidate windows is at most \(C |P|\). For disjoint cell windows use independence and (5)–(6). Intersecting windows fit in one cube of comparable side. The two tests there are disjoint a.e., also in their gradients by Sobolev locality, so the entire two-dimensional span has quotient at most \(F_4\); use (6). Consequently
\[
 \mathbb P\{n_P(F_3)\ge2\}
    \le |P|^2 V^{-2+2\epsilon+o(1)}
\]
(the powers of \(t^{-1}\) cost \(V^{o(1)}\)). With (5) the sum in (7) is at most \(V^{-1+2b+2\epsilon+o(1)}\). In particular the cheaper-than-triple three-level events of Part IV cannot supply surviving multiple points.

### 3. A fixed ordered switch despite nonmonotone displacement

We construct a fixed large cube \(W=W_R\) of whole cells, side comparable to \(R\), with a central pair \(K\) of face-adjacent cells and centre reference point 0 in the central region. Pattern \(+\) is an ideal checkerboard. Pattern \(-\) differs only within \(K\): move one corner so the pair is mismatched, i.e. not related by flipping just the common-face normal coordinate. Denote the forms shifted by \(E_0\) by \(Q_\pm\), with a subscript for the integration set when needed. For the ideal plus pattern,
\[
 Q_{+,U}(v)=\int_U a|\nabla(v/\psi)|^2
\]
on every union of cells of \(W\), with *no boundary restriction* on \(v\): the single-cell positive ground state has zero Neumann data and the reflected states glue. On the minus pair,
\[
 Q_{-,K}(u)\ge c\|u\|_{H^1(K)}^2\quad (u\in H^1(K)).                 \tag{8}
\]
Indeed the shifted Neumann pair has a positive gap from zero by the mismatch lemma of Part I §1. If it had zero energy, even reflection across the outer faces would give a periodic minimizer retaining a bad edge, contrary to [BLS, Thm. 2.3(b)]. The \(L^2\) gap and bounded potential imply (8).

For \(u\) with positive continuous boundary values let \(v=\psi w\) minimize the plus form with the same trace. Thus \({\rm div}(a\nabla w)=0\), \(w>0\), and \(z=u/\psi-w\in H^1_0(W)\). We show, for one sufficiently large fixed \(R\),
\[
 Q_-(u)-Q_+(v)\ \ge\ c_R w(0)^2.                                   \tag{9}
\]
In this comparison the incident data need not be almost constant at the boundary. The exact difference is
\[
 Q_{-,K}(u)+\int_{W\setminus K}a|\nabla z|^2
    -2\int_K a\nabla w\cdot\nabla(u/\psi)+\int_K a|\nabla w|^2 .
\]
This uses \(\int_W a\nabla w\cdot\nabla z=0\). By (8), Young's inequality, and
\(\int_K|\nabla z|^2\le C\|u\|_{H^1(K)}^2+2\int_K|\nabla w|^2\),
it is bounded below by
\[
 c\big(\|u\|_{H^1(K)}^2+\|\nabla z\|_{L^2(W)}^2\big)
                - C \|\nabla w\|_{L^2(K)}^2                            \tag{10}
\]
with constants independent of \(R\).
For \(d\ge2\),
\[
 \|z\|_{L^2(K)}^2\le C(1+\log R)\|\nabla z\|_{L^2(W)}^2 .
\]
To see this extend by zero to a ball of radius \(C R\), integrate the radial derivative from \(r'\) to \(C R\) and apply Cauchy–Schwarz with weight \(s^{d-1}\). The resulting factor \(\int_{r'}^{CR}s^{1-d}\,ds\) integrated against \((r')^{d-1}\,dr'\) up to a fixed radius covering \(K\) gives the stated bound, initially for smooth compactly supported functions and then by density. Thus the positive part of (10) controls \(c\|w\|_{L^2(K)}^2/(1+\log R)\).

The interior Harnack and Hölder estimates for positive solutions of uniformly elliptic divergence-form equations give
\[
 \|w\|_{L^2(K)}^2\ge c w(0)^2,\qquad
 {\rm osc}_{B(0,C_K)} w\le C R^{-\beta} w(0)
\]
for some \(\beta>0\) and a fixed ball containing \(K\) well inside. Indeed use Harnack on a ball of radius comparable to \(R\) inside \(W\) and then the scale-invariant interior oscillation estimate. The ellipticity constants of \(a\) do not change with \(R\). Caccioppoli on that fixed ball after subtraction of a constant gives \(\|\nabla w\|_{L^2(K)}^2\le C R^{-2\beta}w(0)^2\). This proves (9) on fixing \(R\) large. The logarithm here is important in dimension two.

Now take a normalized positive ground state \(u\) of a larger Dirichlet rectangle \(P\), at \(\lambda\in[E_0,E_0+c_*]\), and place a translate of \(W\) at distance at least 2 from the boundary. Suppose its actual displacements are entrywise within \(\zeta\) of the minus pattern. Replace them by *any* displacements within \(\zeta\) of the plus pattern, and inside the block replace \(u\) by \(v\) constructed above for the exact plus pattern from the old trace. With \(x_W\) the translated reference point, Harnack on the block and its collar for the original equation gives
\[
 c_R u(x_W)\le u\le C_R u(x_W)\quad\text{on }\overline W.
\]
The maximum principle for \(w\) and positive bounded \(\psi\) give the same comparisons for \(w,v\). Thus perturbing the two potentials and shifting the reference energy from \(E_0\) to \(\lambda\) in (9) costs at most \(C_R(\zeta+c_*)u(x_W)^2\), by smoothness of \(q\). Fix \(\zeta,c_*>0\) sufficiently small, with the two pattern events disjoint. The new form at \(\lambda\) on the replacement test is lower by at least \(c u(x_W)^2\).

For any nonempty collection of disjoint such blocks make all replacements **simultaneously**, always using the original traces. The new state is admissible by trace matching, and its squared norm is bounded by a constant independent of their number since each new block mass is bounded by a constant times the corresponding old mass. Rayleigh's principle yields
\[
             \lambda_1^{\rm new}(P)
          \le \lambda_1^{\rm old}(P)-c\sum_W u(x_W)^2.               \tag{11}
\]
There is no monotonicity claim for general site moves or excited states.

### 4. Relative anti-concentration down to the cutting error

Put \(\eta=\exp(-L^g)\), \(\sigma=\sqrt\eta\). For any fixed \(D_0>0\), uniformly for \(E\le F_3\), for all large \(L\),
\[
 \mathbb P\{m_P\in[E,E+10\sigma]\}
  \le C_{D_0}\sqrt{\log V}\,V^{-k}\,\mathbb P\{m_P<E\}+V^{-D_0}.
                                                                         \tag{12}
\]
It suffices to consider intervals meeting \([E_0,\infty)\).
Split \(P\) into at most \(C V^{b-a_1}\) tiles of side comparable to \(L^{a_1}\). Fix one tile and restrict the event on the left to a ground-state maximum there. Inside it pack \(M\asymp V^{a_1}\) disjoint candidate blocks as in §3, leaving distance 2 from \(\partial P\). For any such maximum, each reference point satisfies
\[
        u(x_W)\ \ge\ c |P|^{-1/2}\exp(-C L^{a_1}).                  \tag{13}
\]
Indeed the maximum is at least \(|P|^{-1/2}\) and is a fixed positive distance from the boundary. For the latter assertion the uniform gradient bound \(\|\nabla u\|_\infty\le C\|u\|_\infty\) follows by odd reflection across rectangular Dirichlet faces (even reflection of the bounded potential) and the interior \(W^{2,p}\) estimate with \(p>d\) on unit balls. A fixed-radius interior Harnack chain along the segment to \(x_W\) proves (13). All constants here are independent of the field and of \(L\). Since \(a_1<g\), (11) for even one such advantageous switch decreases the energy by more than \(10\sigma\).

Each fixed pattern neighborhood has positive probability by corner support. Decompose the independent block laws into an active part of constant positive probability and a residual law: remove equal masses from the two pattern neighborhoods, using their respective conditional laws. On an active block sample both candidates independently and put an independent fair bit on which one to use, 1 denoting plus. After conditioning on everything except the active bits there are \(n\) independent fair choices, with \(n\ge cM\) except on an event of probability at most \(e^{-c'M}\). The constants can be tiny but are fixed.

For clarity, let \(A\subseteq\{0,1\}^n\) be the restricted small-interval event and \(D=\{m_P<E\}\). Every strict coordinatewise successor of a point of \(A\) belongs to \(D\), by (11)–(13) applied at that point. In particular \(A\) is an antichain. The following *relative* estimate is useful because the spectral event itself is rare:
\[
 \mathbb P_{\rm bits}(A)\le C_H\sqrt{\log V/n}\,
              \mathbb P_{\rm bits}(D)+2 V^{-H}.                     \tag{14}
\]
Choose a uniform random maximal chain by permuting the bits and, independently, a rank \(X\sim{\rm Bin}(n,1/2)\). Its vertex at \(X\) is uniform. Ranks outside \(|j-n/2|\le C_H'\sqrt{n\log V}\) cost at most \(2V^{-H}\) by the binomial tail bound. For each central rank \(j\),
\(\mathbb P(X=j)\le C_H\sqrt{\log V/n}\,\mathbb P(X>j)\):
the next \(\lfloor\sqrt{n/\log V}\rfloor\) ranks have masses at least a constant times the mass at \(j\), by multiplying the consecutive ratios \((n-i)/(i+1)\). Here \(n\ge c V^{a_1}\). A chain hits \(A\) at most once and if so all later ranks lie in \(D\). Integrate the rank comparison over the chains to obtain (14). Removing conditioning and summing over the tiles gives (12), taking \(H\) large; the power is \(b-a_1-a_1/2=-k\).

In particular by (5)–(6), uniformly in the lower endpoint in (12),
\[
 \sum_P \mathbb P\{m_P\in[E,E+10\sigma]\}
            \le V^{-k+\epsilon+o(1)} .                             \tag{15}
\]
Distinct blocks are independent. The probability of any pair of distinct block ground energies below \(F_2\) within \(2\sigma\) of one another is at most \(V^{-k+2\epsilon+o(1)}=o(1)\), by conditioning on the first energy, using (15) for the others and \(\sum_P\mathbb P(m_P\le F_2)\le V N(F_2)\). This is not a uniform-in-energy Wegner bound for the full spectrum.

### 5. Two different IMS errors and the true IDS

We need a comparison with an error much smaller than a fixed fraction of \(t\) for the interior levels. Write \(\ell=L^b,\ H=L^h\), and use the above rectangular partition. On each \(P\) use the interior cutoff \(\chi_P=\cos\theta(\operatorname{dist}(x,\partial P))\), zero outside \(P\). Use one common seam cutoff \(\chi_s=\sin\theta\) defined piecewise on the same partition. Here \(\theta(0)=\pi/2\) and
\[
 -\theta'=\sqrt{\eta\cos^2\theta+\tfrac12\delta t\sin^2\theta}
\]
until it reaches 0; thereafter \(\theta=0\). This happens within width \(C_\delta t^{-1/2}(1+|\log\eta|)=o(H)\), by integrating separately above and below \(\pi/4\). These are Lipschitz cutoffs. By the a.e. distance gradient bound,
\[
 \sum_P|\nabla\chi_P|^2+|\nabla\chi_s|^2
 \le \eta\sum_P\chi_P^2+\tfrac12\delta t\,\chi_s^2.
\]
Split the seam cutoff into \(\chi_s\rho_w\) by a quadratic partition \(\rho_w\) with total squared gradients at most \(\delta t/2\), on whole-cell windows \(U_w\) of side \(C_\delta t^{-1/2}\) as in §2. The cross terms sum to zero. Only windows meeting the seam are used; extend functions by zero at the outer Dirichlet boundary. With bounded overlap and window size \(o(H)\), their total volume is at most \(C V H/\ell\). This follows by thickening each rectangular boundary by \(2H\) on both sides.

Let \({\cal J}\) be the isometry from multiplication by this quadratic partition into the direct sum of the block and window spaces. The IMS identity gives the form comparison
\[
 H_{\Lambda_L}\ \ge\ {\cal J}^*{\cal A}{\cal J},\qquad
 {\cal A}=\bigoplus_P(H_P-\eta)\ \oplus\
           \bigoplus_w(H_{U_w}-\delta t).
\]
The cutoffs yield Dirichlet functions in every component. By min–max and Dirichlet bracketing,
\[
 \sum_P n_P(E)\ \le\ n_{\Lambda_L}(E)
 \ \le\ \sum_P n_P(E+\eta)+\sum_w n_{U_w}(E+\delta t).             \tag{16}
\]
By (5)–(6) the last sum has expectation \(O(V^{(h-b)/d+\epsilon})=o(1)\) for \(E\le F_3\). Thus with probability tending to one **all** shifted seam levels exceed \(F_3\).

For the intensity one needs more than (16) on a single cube. For each given shape \(P\), tile arbitrarily large cubes, through side lengths divisible by the integer rectangular side lengths, by copies of that shape. Perform the same construction with each shape, \(t,\ell,H,\eta\) and the cutoff widths held fixed. Take expectations, divide by the number of copies and pass to the thermodynamic limit before proceeding to the outer \(L\to\infty\) limit with its finite shape classes. The window volume bound is now \(C|P|H/\ell\) per copy, and (5) applies even to windows straddling cuts. First at continuity points of \(N\), then by right continuity, this gives
\[
 0\le |P|N(E)-\mathbb E n_P(E)
 \le \mathbb E[n_P(E+\eta)-n_P(E)]
          +C|P|(H/\ell)N(E+\delta t).                               \tag{17}
\]
Using (7), (15), and (17) yields, uniformly for \(E\le F_2\),
\[
 0\le\sum_P \left(|P|N(E)-\mathbb P(m_P\le E)\right)=o(1).          \tag{18}
\]
Every summand is nonnegative. This controls arbitrary spatial subcollections as well. Subtracting at two endpoints and using (15) proves
\[
 \sup_{E\le F_1+ \delta t/2}
    V\left[N(E+2\sigma)-N(E-2\sigma)\right]=o(1).                   \tag{19}
\]
In particular jumps in this range are \(o(V^{-1})\) without assuming IDS continuity for singular disorder. For fixed \(y>0\) the inverse \(e_L(y)\) lies below \(F_1\) for large \(L\); \(N(e_L(y)-)\le y/V\le N(e_L(y))\). This proves the last assertion of (3).

### 6. The independent points

Let \(z_P\) be the normalized geometric centre of \(P\). Consider one point \((V N(m_P),z_P)\) per block. For any spatial rectangle \(R\subseteq[0,1]^d\), (18) and (3) imply
\[
 \sum_{z_P\in R}\mathbb P(m_P\le e_L(y))\longrightarrow y|R|
\]
because the rescaled mesh tends to zero. These events for \(y-\xi\) and \(y+\xi\), \(0<\xi<y\), bracket \(\{V N(m_P)\le y\}\) for large \(L\), by (3) and monotonicity. This handles possible flat pieces of \(N\). The maximal block probability on a bounded range is \(O(V^{b-1})\), by (5) and the upper bracket. Hence for each continuous nonnegative compactly supported \(f\), the sum of
\(\mathbb E[1-e^{-f(VN(m_P),z_P)}]\) converges to \(\int(1-e^{-f})\,dy\,dz\), first for rectangles and then by approximation. The sum of their squares tends to zero. Independence and multiplication of the individual Laplace functionals prove the Poisson limit (1) for the independent points.

### 7. Transfer to the actual spectrum and eigenfunctions

Work on the event that there is no shifted seam level at or below \(F_3\), each block has at most one level at or below \(F_3\), and distinct block ground energies at or below \(F_2\) are separated by more than \(2\sigma\). Sections 2, 4 and 5 show that this event has probability tending to one.

For every \(j\) with \(\lambda_j({\cal A})\le F_1\), this shifted level has the form \(m_{P_j}-\eta\); the next level of \({\cal A}\) lies at least \(\sigma\) higher, for large \(L\). Min–max in §5 and the test space of the first \(j\) unshifted block states extended by zero imply
\[
 m_{P_j}-\eta\ \le\ E_{j,L}\ \le\ m_{P_j}.                          \tag{20}
\]
In particular these true levels are simple, including against the next one: \(E_{j+1,L}\ge\lambda_{j+1}({\cal A})\ge\lambda_j({\cal A})+\sigma\), while \(E_{j,L}\le\lambda_j({\cal A})+\eta\) and \(\eta\ll\sigma\). Conversely if \(E_{j,L}\le F_1\), then \(\lambda_j({\cal A})\le F_1\). Every point of either process in a fixed compact unfolded range has physical energy below \(F_1\), since \(V N(F_1)\to\infty\) by (2). Thus (19) controls the unfolded matching error in (20) uniformly by \(o(1)\).

This already proves the energy part without a claim about individual eigenfunctions: use (20) on a compact range enlarged by one, the tightness from §6, and uniform continuity of a test function of the energy alone.

**Additional projection argument for the centre marks.** Let \(\Pi_j\) project onto the first \(j\) states of \({\cal A}\), and let \(v_i={\cal J}u_{i,L}\). For every \(j\) in (20),
\[
 \begin{split}
 \sigma\sum_{i\le j}\|(1-\Pi_j)v_i\|^2
 &\le \sum_{i\le j}\langle v_i,{\cal A}v_i\rangle
                      -\sum_{i\le j}\lambda_i({\cal A})\\
 &\le j\eta .
 \end{split}                                                        \tag{21}
\]
The first inequality follows in the eigenbasis of \({\cal A}\): the weight missing below the cut equals the weight above, and the gap is at least \(\sigma\). Pairings here are quadratic forms. The second uses (20) and the form comparison. Applying (21) also at \(j-1\), orthogonality gives
\(\|\Pi_{j-1}v_j\|^2\le\sum_{i<j}\|(1-\Pi_{j-1})v_i\|^2\).
Consequently \(v_j\) has squared mass at least \(1-2j\eta/\sigma\) in the one-dimensional \(j\)-th eigenspace of \({\cal A}\), lying in the \(P_j\) component. Since this component is \(\chi_{P_j}u_{j,L}\), the true state has squared mass at most \(C V\sqrt{\eta}\) outside \(P_j\), by (5). Its barycentre is within \(O(L^{b-1}+V\sqrt\eta)=o(1)\) of \(z_{P_j}\). A maximum cannot be farther than 2 in physical units from \(P_j\): otherwise the unit-ball interior \(L^2\)-to-sup estimate for the bounded-potential equation, using odd reflections at outer faces, contradicts \(\|u_{j,L}\|_\infty\ge V^{-1/2}\). The same conclusion holds for the maximum mark.

Now match all points in the support of any compactly supported continuous test function, using (19)–(21) and an enlarged compact unfolded range. Its number of independent points is tight by §6. Uniform continuity shows that the two tested sums differ by \(o_{\mathbb P}(1)\), proving (1). The same matching and the brackets of §6 give joint counts at any finite list of deterministic cutoffs \(e_L(y)\), since the limiting Poisson process has no points at any specified endpoint. The order-statistic conclusions follow by taking successively smaller positive and larger finite \(y\) and using (3).

### 8. The two-level upper probability bound for T

We give the missing extension of Part III, not an appeal to the slow-variation theorem. Take a box as in (4), translating and enlarging inside a fixed rescaled cube if needed. On the event in (4) take the two separately normalized nonnegative nodal parts \(u^+,u^-\) of a real second mode. Each has quotient at most \(E_0+st\), with \(u^+u^-=0\) a.e. Let \(\varepsilon=\sqrt t\). Use the same nearest-corner phase labels as Part II: remove \((-1)^{i_k}\) from the signs of the rounded corner in cell \(i\) to obtain \(\tau_i\in\{\pm1\}^d\). Write \(m_i^\pm=\|u^\pm\|_{L^2(i+Q)}\), and
\[
 T_\pm=t^{-1}\sum_i Y(\omega_i)(m_i^\pm)^2 .
\]
The phase step functions take value \(\varepsilon^{-d/2}m_i^\pm\) on the scaled cell in component \(\tau_i\) and zero in the other components, with zero extension. Along a subsequence they converge strongly in \(L^2\) to nonnegative profiles \(f^\pm_\tau\) with disjoint phase supports within each sign. Also \(T_\pm\to v_\pm\in[0,s]\). With \(f^\pm=\sum_\tau f_\tau^\pm\),
\[
 \|f^\pm\|_2=1,\qquad K_D(f^\pm)+v_\pm\le s .                       \tag{22}
\]
These are exactly the deterministic compactness and kinetic lower bound of Part II §§2–3, Part III §3. They apply to normalized nonnegative tests: substitute the Rayleigh quotient for the first eigenvalue in the cell transform Part II (8); the edge estimates, truncated jumps and dual flux estimates require only that quotient bound, not a differential equation for the test. The two *sign* supports are also disjoint in the limit. Indeed project both restrictions in each cell onto its positive normalized Neumann ground state. The sums of the squared residual norms are \(O(t)\) by the uniform cell gap, and the coefficients differ in \(\ell^2\) from the mass vectors by \(O(\sqrt t)\). Their scalar product tends to zero by \(\langle u^+,u^-\rangle=0\). Hence \(\int f^+f^-=0\). This step avoids treating the two microscopic nodal events as independent.

Set \(\vartheta=\alpha/(1+\alpha)\), \(C_\alpha=(1+\alpha)\alpha^{-\vartheta}\). By Part III (5), for each fixed \(\lambda>0\),
\[
 \frac{-\log\mathbb E[{\bf1}_{c(\omega_0)=c}
           \exp(-\lambda A(t)Y(\omega_0)/t)]}{A(t)}
    \longrightarrow C_\alpha\kappa_c^{1/(1+\alpha)}\lambda^\vartheta .
                                                                         \tag{23}
\]
At any candidate profile pair and \(v_\pm\) from (22), and fixed \(\lambda_\pm>0\), the lower bound on the negative log probability of a sufficiently small neighborhood, divided by \(A(t)t^{-d/2}\), is arbitrarily close from below to
\[
 \sum_{\pm}\left(C_\alpha K_*\,\lambda_\pm^\vartheta
                \int (f^\pm)^{2\vartheta}-\lambda_\pm v_\pm\right).
                                                                         \tag{24}
\]
Here are the details of the joint use of the one-profile estimate. Bin the squared amplitudes from below in finitely many positive levels \(b_i\), with a fixed positive gap between each square root and the amplitude on its bin. Discard very small and very large amplitudes and refine the levels so the integrals of the \(\vartheta\)-powers of the bin values approach those of the squared profiles. All sign–phase bins are disjoint up to null sets. Approximate them simultaneously in measure by disjoint finite unions of axis-parallel cubes, using one fine common grid and majority labels. For profiles sufficiently close in \(L^2\), all but arbitrarily small scaled volume of the labeled whole cells have the prescribed phase and \((m_i^\pm)^2\ge \varepsilon^d b_i\) for their designated sign, by the amplitude gap and Chebyshev's inequality. Grid boundaries cost vanishing volume. Calling these cells retained gives
\[
 \sum_{\text{retained of sign }\pm} b_iY(\omega_i)
       \le t\varepsilon^{-d}(v_\pm+o_{\rm nbhd}(1)),
\]
where the error can be made as small as desired by shrinking the neighborhood. Union over deterministic choices of omitted cells costs at most \(\exp(C\varepsilon^{-d})\), negligible since \(A(t)\to\infty\). For any such choice use the two Chernoff bounds together: each retained cell occurs only once and contributes (23) with parameter \(\lambda_\pm b_i\) and its prescribed corner. Before omissions each phase in a labeled cube prescribes equal asymptotic fractions of every corner by parity. Omissions cost arbitrarily little after the finite list of levels and parameters has been fixed. Summing (23) therefore gives (24).

For each sign the supremum over \(\lambda_\pm\) is
\[
 K_*^{\alpha+1}\frac{(\int|f^\pm|^p)^{\alpha+1}}{v_\pm^\alpha}
        \ \ge\ s^{-\nu}{\cal I}
\]
by (22) and dilation; for \(v_\pm=0\) the supremum is infinite. Choose finite parameters giving the sum at least \(2s^{-\nu}{\cal I}\) minus any specified margin. The class of pairs in the common bounded scaled box with (22), the stated disjointness, phase energy sum bound and \(0\le v_\pm\le s\) is compact in the product \(L^2\) and real coordinates by Rellich and lower semicontinuity. Every sequence of event profiles approaches this class by the deterministic argument above. Thus a finite subcover of the neighborhoods suffices; no union over random parameters is required. This proves (4) for T.

### 9. Structure of the proof

* **Unsmoothed IDS, jumps and inverse endpoints.** The first two comparisons in (3) require regular variation, not continuity. The last uses (19) to bound jumps. The two-sided brackets in §6 avoid any strict-increase assumption. All intervals in the original counting function include the upper endpoint.
* **Single and multiple levels.** Positivity enters only for ground-state switches (9)–(13). The second-mode test in §2 is nodal and independent of that switch. The estimate (7) removes multiple block levels in expectation as well as in probability.
* **Mesoscopic partition and intensity.** Equation (16) alone does not give intensity. In (17) the limit of arbitrarily large tilings is taken for each fixed block shape before varying \(L\). All errors in (18) are nonnegative and sum to \(o(1)\), so the same bound holds for the spatial subcollections in §6.
* **Ranks, multiplicities and spatial centres.** The shifted direct sum has no seam level in the range in question. Its consecutive gaps and the upper and lower min–max bounds (20) preserve ranks, ruling out ties there. The energy limit does not need (21). The projection argument (21) identifies the true mass centre and the maximum, not merely a tag on an auxiliary independent box.
* **Different tail laws.** For S the only multilevel input is Part IV at rank two. For T the two budgets and joint disjoint-support proof of §8 replace that input.

### 10. Inputs, related results and scope

* [BLS] J. Baker, M. Loss, G. Stolz, [*Low energy properties of the random displacement model*](https://arxiv.org/pdf/0808.0670#page=3), Prop. 2.1, Thm. 2.3(b), §4; [KLNS] F. Klopp, M. Loss, S. Nakamura, G. Stolz, [*Localization for the random displacement model*](https://arxiv.org/pdf/1007.2483), Cor. 2.7, (33), Thms. 1.2, 3.5, 4.1. Their cell and periodic minimizer results are used. KLNS use regularity near corners for the Wegner/localization argument, not available for pure corner atoms. We do not infer localization from the tail law.
* Part I, Section 1, supplies the two-cell mismatch gap.
* Part II supplies the exact slowly varying rate and deterministic estimates; Part III supplies the exact thin-corner rate; Part IV supplies the fixed-rescaled-box joint rate used in the slowly varying case.
* Energy–centre Poisson statistics preceded this work. [Killip–Nakano](https://link.springer.com/content/pdf/10.1007/s00023-006-0298-0.pdf), Thm. 1.1, give joint energy and eigenfunction statistics in the localized lattice Anderson model. [Germinet–Klopp, JEMS 16, §1.8](https://ems.press/content/serial-article-files/31991#page=20), Thms. 1.13–1.14, already give Poisson limits for unfolded eigenvalues paired with actual eigenfunction localization centres, including covariant spatial scaling. Those theorems use independence at distance, Wegner, Minami and localization hypotheses, together with the respective power-type IDS lower-increment bounds (1.45) and (1.42).
* [Germinet–Klopp, *Enhanced Wegner and Minami estimates and eigenvalue statistics of random Anderson models at spectral edges*](https://arxiv.org/pdf/1111.1505#page=4), Thm. 2.2, already give a unit-intensity IDS-unfolded Poisson process on a half-line at a one-sided spectral edge. They combine localization and enhanced Wegner–Minami estimates with (2.13), an IDS increment lower bound of order \(\exp(-|t|^{-\rho})\) with \(\rho<1/d\). The decay (2) for the present \(d\ge2\) lower edge does not satisfy that lower bound. Their §2.3 discusses standard one-dimensional and modified higher-dimensional Anderson examples.
* [Biskup–König](https://arxiv.org/pdf/1311.0395#page=3), Thm. 1.2 and Cor. 1.3, already prove a spatially marked Poisson limit and an extreme order-statistics law for the upper spectrum of a lattice operator with unbounded i.i.d. potentials of doubly-exponential upper-tail type. Their Thm. 2.3 couples the extreme eigenvalues to top energies of independent boxes. The potential law and normalization differ from those here.
* [Bourgain–Klein](https://arxiv.org/pdf/1112.1716#page=3), Thm. 1.1, prove deterministic log-Hölder continuity of the density-of-states outer measure for bounded continuum Schrödinger potentials in \(d=1,2,3\). This implies ordinary IDS continuity there when the IDS exists, including for these displacement laws. That modulus does not by itself give the \(o(V^{-1})\) control of the IDS mass in the cutting windows of (19); (19) is not a claim that ordinary continuity is new.
* F. Klopp's [inverse tunneling work](https://webusers.imj-prg.fr/~frederic.klopp/papiers/min1d.pdf#page=2), Thm. 0.1, includes the actual one-dimensional displacement model under an IDS increment condition (0.4), not the present multidimensional bottom. [Dietlein–Elgart](https://ems.press/journals/jems/articles/17403) treat continuum alloy disorder and level spacing. Y. Han's [one-dimensional Anderson–Bernoulli result](https://arxiv.org/abs/2610.21268) concerns interior energies of a discrete operator's almost-sure spectrum, not this continuum edge.
* Bernoulli decomposition and probabilistic Sperner arguments in random-operator theory have substantial precedents, notably [Aizenman–Germinet–Klein–Warzel](https://germinet.u-cergy.fr/wp-content/uploads/2012/10/AGKW_June29a.pdf). The ordering in (9)–(11) is constructed for these displacement blocks; it is not assumed for individual sites. The PDE estimates used here are the classical interior Harnack, De Giorgi–Nash oscillation, Caccioppoli and interior elliptic regularity estimates.

The claimed contribution is the marked extreme-process theorem at the bottom of this bounded continuum displacement model, including atomic corner disorder, with the ordered replacement, relative small-window argument, nodal pair exclusion and asymmetric cutting comparison as its proof. We do not present the theorem as the resolution of a specific published conjecture or claim absolute priority. This is not an interior-statistics result, a general Minami estimate, a localization theorem in an entire fixed energy interval, a statement for all oscillatory tails outside S and T, or a claim that the first-order logarithmic rate alone supplies the microscopic unfolding.



* Combes–Germinet–Klein, [Poisson Statistics for Eigenvalues of Continuum Random Schrödinger Operators](https://doi.org/10.2140/apde.2010.3.49), Anal. PDE 3 (2010), prove Poisson eigenvalue statistics at the bottom of a continuum Anderson model in a localized regime with absolutely continuous amplitude disorder. The model there is not the continuum random displacement model with atomic corner laws studied here.
