# Cover-Time Moments of Critical Galton–Watson Trees with Finite Variance

Felix Dongting Fei · 17 December 2026

**Abstract.** We prove convergence of all annealed cover-time moments for critical Galton–Watson trees conditioned on their size, assuming only finite, positive offspring variance. This answers the moment question in Problem 3 of Andriopoulos, Croydon, Margarint and Ménard. The same conclusion holds for cover-and-return times. A fringe-pruning estimate controls the expected covering number; its logarithm is sufficiently integrable for a Gaussian entropy bound on the maximal quenched mean.

## Statement
Let $\xi$ be a nonnegative integer-valued offspring variable with $\mathbb E\xi=1$ and $0<\sigma^2=\operatorname{Var}\xi<\infty$. Write $T_n$ for its Galton–Watson tree conditioned to have $n$ vertices, along sizes of positive probability. Both walks on $T_n$ start at the root: discrete-time simple random walk, and its constant-speed version with independent rate-one holding times. Write $\tau_{\mathrm{cov}}$ for their respective cover times, and $\tau_{\mathrm{cov}}^{+}$ for the first return to the root at or after cover. In the limit, $U$ and $U^+$ are the corresponding root-started times on the Brownian continuum random tree, with the normalization of [2].

**Theorem.**
For every real $p\ge1$, in either walk convention,
$
 \sigma^p n^{-3p/2}\mathbb E[\tau_{\mathrm{cov}}^p]\longrightarrow \mathbb E[U^p],
 \qquad
 \sigma^p n^{-3p/2}\mathbb E[(\tau_{\mathrm{cov}}^{+})^p]\longrightarrow \mathbb E[(U^+)^p].
$
Both limiting moments are finite.


The expectation on the left averages over the walk and the conditioned tree. Corollaries 1.3 and 1.5(b) of [2] supply the finite-variance distributional limits. Their Corollaries 1.4 and 1.5(c) give the moment conclusions with an exponential offspring moment. Problem 3 asks whether finite variance suffices for Corollary 1.4, and separately suggests a stronger covering-number tail estimate. Our argument proves moment convergence without that stronger tail estimate.

## Fringe pruning
Use graph distance $d$, and let $N_T(s)$ be the minimum number of closed vertex balls of radius $s$ covering $T$. For an integer $r\ge1$, retain the root and vertices with a descendant at distance at least $r$ below them. The retained vertices form a connected subtree with $L_r$ edges. A deleted child has fringe height at most $r-1$, so each deleted vertex is at distance at most $r$ from its attachment. An Euler tour of length $2L_r$, sampled at integer multiples of $r$ including zero, covers the retained tree to radius $r$. Thus, writing $T_v$ for the fringe tree at $v$,
$
 N_T(2r)\le 1+\frac{2L_r}{r},
 \qquad
 L_r\le\sum_{v\in T}\mathbf 1_{\{H(T_v)\ge r\}}.
$

Let $T$ be the unconditioned tree and $S_k$ a sum of $k$ independent copies of $\xi$, with $S_0=0$. For each nonnegative fringe functional $f$, the conditioned fringe-count identity (cf.\ [5]) is
$
 \mathbb E\sum_{v\in T_n}f((T_n)_v)
 =
 n\sum_{m=1}^n \mathbb E[f(T)\mathbf 1_{\{|T|=m\}}]\,
       \frac{\mathbb P(S_{n-m}=n-m)}{\mathbb P(S_n=n-1)}.
$
Indeed, condition the independent offspring word to have total $n-1$, and rotate it to its unique good cyclic start by the cycle lemma. The sum over starting positions of the circular first-descent block functional is unchanged by rotation. In the good word every such block ends by the end of the word and encodes one fringe. At a fixed circular start the block has the unconditioned Galton–Watson law up to its first descent, and once its length is $m$ the independent remaining sum must be $n-m$.

The lattice local central limit theorem bounds the displayed ratio by $C\sqrt n/\sqrt{n-m+1}$ on admissible sizes: the denominator has a lower bound $c/\sqrt n$, and the numerator is either zero or at most $C/\sqrt{n-m+1}$. The queue coding and cycle lemma give $\mathbb P(|T|=m)=m^{-1}\mathbb P(S_m=m-1)\le C m^{-3/2}$. For $m\le n/2$ the ratio is bounded. Taking $f=\mathbf 1_{\{H\ge r\}}$, these terms total at most $Cn\mathbb P(H(T)\ge r)\le Cn/r$. To see the last bound, the survival probabilities decrease to zero and satisfy $u_{r+1}=u_r-(\sigma^2/2)u_r^2+o(u_r^2)$ by the expansion of the offspring generating function at one; thus the increments of $1/u_r$ are bounded below eventually. For $m>n/2$ use $f\le1$; these terms total at most $C\sum_{k=0}^{\lfloor n/2\rfloor}(k+1)^{-1/2}\le C\sqrt n$. Hence $\mathbb E L_r\le Cn/r$ for $1\le r\le\sqrt n$. Using $r=\lfloor s/2\rfloor$ for $s\ge4$ and $N_{T_n}(s)\le n$ below that scale gives
$
  \mathbb E N_{T_n}(s)\le C n/s^2,\qquad 1\le s\le\sqrt n.
$

## From logarithmic entropy to cover moments
For a fixed tree pin its Gaussian free field $G$ at the root and set $a_n=\mathbb E_G\max G$. Its canonical metric is $\sqrt d$, since resistance on a tree equals graph distance. For a tree with at least two vertices, Ding–Lee–Peres [3], Theorem 1.1 and the Gaussian entropy bound of Dudley [4] yield
$
 t_* \le C n a_n^2,\qquad
 a_n\le C\int_0^{\sqrt{\operatorname{diam}(T_n)}}\!
      \sqrt{\log(1+N_{T_n}(u^2))}\,du,
$
where $t_*=\max_x\mathbb E_x\tau_{\mathrm{cov}}$ is quenched. The singleton is trivial and the two clock conventions have the same quenched means.

Put $s_j=\sqrt n\,4^{-j}$ for $j\ge0$. The fringe estimate and $N_{T_n}(s_j)\le n<16^j$ when $s_j<1$ show $\mathbb E N_{T_n}(s_j)\le C16^j$. Thus Markov's inequality gives
$
 \mathbb P\bigl(\log(1+N_{T_n}(s_j))>c(j+1)+v\bigr)\le C e^{-v}
 \quad(v\ge0)
$
for a fixed $c$. The square root of the log has tree-law $L^q$ norm at most $C_q\sqrt{j+1}$ for every finite $q\ge1$. By monotonicity of the covering number, on the interval $(n^{1/4}2^{-j-1},n^{1/4}2^{-j}]$ use the bound at $s_{j+1}$. After division by $n^{1/4}$, the contribution from $u\le n^{1/4}$ has bounded $L^q$ norm, since $\sum_{j\ge0}2^{-j}\sqrt{j+2}<\infty$. Above $n^{1/4}$, the integral is bounded by
$
 \sqrt{\operatorname{diam}(T_n)}\sqrt{\log(1+N_{T_n}(\sqrt n))}.
$ Hölder's inequality and the finite-variance sub-Gaussian height bound [1], Theorem 1.2 bound this contribution in $L^q$ by $C_q n^{1/4}$, since diameter is at most twice height. It follows that $\sup_n\mathbb E[(t_*/n^{3/2})^q]<\infty$ for all finite $q\ge1$.

Finally, on each nontrivial tree, the walk covers afresh in a block of length $\lceil 2t_*\rceil$ with probability at least $1/2$ from every starting vertex. Iteration at deterministic block endpoints bounds the remaining tail by a geometric sequence, yielding $\mathbb E_x\tau_{\mathrm{cov}}^q\le C_q t_*^q$ in both conventions. For cover-and-return the maximum, over arbitrary block starting vertices, of the mean time to cover afresh and then hit the designated root is at most $2t_*$, by the strong Markov property and the bound of a root hitting time by a cover time. The same iteration, with block length $\lceil4t_*\rceil$, yields the return bound. Consequently the normalized times have uniformly bounded moments of every finite order. Use $q>p$ for uniform integrability and [2], Corollaries 1.3 and 1.5(b) for the weak limits. The limits in clock time and step count agree: under the independent exponential clock coupling the conditional variance of the clock minus the step count equals that count, whose annealed mean is $O(n^{3/2})$. Hence their difference after rescaling by $\sigma n^{-3/2}$ vanishes in $L^2$. This proves the theorem.

## References

1. [Addario-Berry, Devroye and Janson, Sub-Gaussian tail bounds for the width and height of conditioned Galton–Watson trees](https://arxiv.org/abs/1011.4121).
2. [Andriopoulos, Croydon, Margarint and Ménard, On the cover time of Brownian motion on the Brownian continuum random tree](https://arxiv.org/abs/2410.03922v2).
3. [Ding, Lee and Peres, Cover times, blanket times, and majorizing measures](https://doi.org/10.4007/annals.2012.175.3.8).
4. [Dudley, The sizes of compact subsets of Hilbert space and continuity of Gaussian processes](https://doi.org/10.1016/0022-1236(67)90017-1).
5. [Janson, Asymptotic normality of fringe subtrees and additive functionals in conditioned Galton–Watson trees](https://doi.org/10.1002/rsa.20568).
