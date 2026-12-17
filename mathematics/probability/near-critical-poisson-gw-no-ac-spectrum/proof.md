# Absence of Quenched Absolutely Continuous Spectrum on Near-Critical Poisson Galton–Watson Trees

Felix Dongting Fei · 17 December 2026

**Abstract.** For every mean in a right neighborhood of one, the adjacency operator of a Poisson Galton–Watson tree almost surely has no absolutely continuous component, also conditional on survival. This contrasts with the known positive absolutely continuous density of the averaged spectral measure at the same means. To extend the bounded-degree binomial method of Becker–Oltman, we control the unbounded offspring sum and obtain a uniform four-step contraction covering arbitrarily large energies.

**Theorem.**
There exists $\epsilon>0$ such that for each $1<c<1+\epsilon$, the adjacency operator on the Poisson$(c)$ Galton–Watson tree has almost surely no absolutely continuous spectral subspace. The conclusion also holds conditional on survival, and the absolutely continuous part of every vertex spectral measure vanishes.


The no-a.c. interval for regular-tree Bernoulli bond percolation, corresponding to bounded binomial forward offspring, was proved by Becker–Oltman [2]; we use their hyperbolic gap and convolution estimates. The new scope is a genuine unbounded-degree Poisson tree, without a restriction to a bounded energy window. Bordiga–Cipolloni–Salvi [3], Theorem 1.1 prove that for the Poisson law at every $c>1$, the *annealed* root measure has a strictly positive absolutely continuous density almost everywhere on $\mathbb R$. The same annealed contrast holds conditional on survival, since the finite-tree part of the average is supported on the countable set of finite-tree eigenvalues. Arras–Bordenave [1] establish quenched absolutely continuous spectrum when the Poisson mean is sufficiently large. We do not identify an exact quenched threshold, a spectral type for the remaining spectrum, or a localization rate.

## Boundary values and the infinite-descendant recursion
Adjacency is essentially self-adjoint on the finitely supported vectors for the finite-mean Galton–Watson law [4], Theorem 2.2 and Corollary 2.3. This applies simultaneously to all realized forward branches by countability. Each cavity towards the root after an edge deletion is a finite path with finitely many incident forward branches, coupled by finitely many bounded edges; its adjacency is essentially self-adjoint as well. To see measurability, embed the operators by decoupling absent vertices in the countable deterministic label space. Finite deterministic compressions converge on finitely supported core vectors and therefore converge in strong resolvent sense. Every diagonal Green function is thus measurable. Standard Herglotz boundary values of finite spectral measures and Fubini give a deterministic conull set of real energies $E$ where, almost surely at each such $E$, all countably labelled full and cavity diagonal values are finite. Discard also all finite-tree eigenvalues; in particular $E\ne0$. For $\Im z>0$, finite-rank root coupling gives the Schur formula as $(z+\sum_jG_j(z))G(z)=-1$. The multiplied identity passes to the finite boundary values and ensures a nonzero denominator.

Let $s=\mathbb P(\text{survival})=1-e^{-cs}$. We have $s\downarrow0$ as $c\downarrow1$, since the fixed-point equation at $c=1$ has only zero in $[0,1]$. Poisson marking gives independent counts $K\sim\operatorname{Pois}(cs)$ and $L\sim\operatorname{Pois}(c(1-s))$ of infinite and finite child trees, with the appropriate independent conditional child laws. Given survival we condition $K$ on $K\ge1$, leaving $L$ unchanged. Write $D_E$ for the real sum of the finite children’s boundary values and $W$ for the survival-conditioned root boundary value. The law of $W$ obeys
$
W\ \stackrel{\rm law}=\ g_E\!\left(D_E+\sum_{j=1}^{K} W_j\right),
 \qquad g_E(w)=-1/(E+w),\tag{1}
$
where $W_j$ are independent copies, independent of the marked counts and finite branches. If $\theta=\mathbb P(\Im W=0)$, positivity of imaginary parts yields $\theta=\mathbb E[\theta^K\mid K\ge1]$. Because $K$ can exceed one, $\theta\in\{0,1\}$.

Assume $\theta=0$, and let $\nu$ be the law on the upper half-plane $\mathbb H$. Set $q=\mathbb P(K\ge2\mid K\ge1)$. Let $P$ average pushforward by $w\mapsto g_E(w+D_E)$, and let $Q\nu$ be the same averaging applied to the mixture of convolution powers conditional on $K\ge2$. Then $\nu=(1-q)P\nu+qQ\nu$. In the law defining $P$ there are two labelled events: no finite branches, and exactly one finite branch which is a singleton. With $m=c(1-s)$ their probabilities are $a=e^{-m}$ and $b=m e^{-2m}$: the extinction-conditioned singleton probability is $e^{-c}/(1-s)=e^{-m}$. These probabilities are bounded below for $c$ near one. Their maps are $M_0=g_E$ and $M_1=g_Eh_E$, where $h_E(w)=w-1/E$.

## Uniform contraction at all energies
On $L^2(\mathbb H)$ with hyperbolic area, a real Möbius map $g$ acts unitarily by $T_gf=f\circ g^{-1}$. The operator $P$ is the average of these unitary actions and $\|P\|\le1$. For $0<|E|\le4$, compare two-step words consisting of all $M_0$ or a lone $M_1$ at either end. Multiplication of the latter words on the left by the inverse of the all-zero word gives $h_E$ and $g_E^{-1}h_Eg_E$. Lemma 2.1 of [2], with $D=4$, gives a uniform joint gap for these relative maps. The identity
$
\|f\|_2^2-\|\mathbb E Tf\|_2^2
   =\tfrac12\mathbb E\|Tf-T'f\|_2^2\tag{2}
$
for independent random unitary words $T,T'$ lets us retain only those two comparisons, with weight $a^3 b$ each. Hence $\|P^2\|\le\rho_0<1$ uniformly on this energy range and for $c$ near one.

For $|E|\ge4$ use instead the four-step all-zero word and the two single-end replacements, with relative maps $h_E$ and $g_E^{-3}h_Eg_E^3$. Put $t=-1/E$. The matrix of $g_E$ is $\bigl(\begin{smallmatrix}0&-1\\1&E\end{smallmatrix}\bigr)$, and the lower-left entry of its cube is $C=E^2-1$. In general, for $A=\bigl(\begin{smallmatrix}\alpha&\beta\\ C&d\end{smallmatrix}\bigr)$ of determinant one,
$
 A^{-1}\begin{pmatrix}1&t\\0&1\end{pmatrix}A
  =\begin{pmatrix}1+tdC&td^2\\-tC^2&1-tdC\end{pmatrix}.
$
Translate the second fixed point $-d/C$ to zero and then conjugate by the dilation of factor $|C|$. The two resulting parabolics have upper and lower shear parameters of magnitudes $|tC|\ge15/4$, respectively. They generate a free discrete group: on the real projective line, a nonzero power of the upper shear sends $|x|\le1$ into $|x|\ge |tC|-1$, and a nonzero power of the lower shear sends $|x|\ge1$ into $|x|\le (|tC|-1)^{-1}$. A reduced word applied at $x=1$ ends uniformly away from $1$ in the projective metric, showing both freeness and discreteness. On hyperbolic $L^2$ the group representation decomposes over a fundamental domain into copies of the regular representation. Equivalently, the inverse-symmetric generator sum has norm $2\sqrt3$, by the free-group estimate used in [2], (15). Therefore
$
 \|(T_{h_E}-I)f\|_2^2+\|(T_{g_E^{-3}h_Eg_E^3}-I)f\|_2^2
 \ge (4-2\sqrt3)\|f\|_2^2.
$
The retained comparisons in (2) now have weight $a^7 b$. Combining both energy ranges (using $\|P\|\le1$ in the bounded range) gives
$
\sup_E\|P^4\|\le\rho<1\tag{3}
$
for the allowed energies, uniformly for $c$ near one.

## Unbounded arity and the full operator
Let $S_R$ denote the fixed-radius normalized hyperbolic ball smoothing of [2], (12), so $f=S_R\nu$ is nonzero in $L^2$ and smoothing intertwines the Möbius action. By [2], Proposition 2.2, $\|S_R(\nu^{*j})\|_2\le B_j\|f\|_2$, with $B_j=(C_0/2)^{\lceil\log_2 j\rceil}$ and hence $B_j\le C_1 j^\beta$ for fixed finite constants. Here convolution is addition in the half-plane. Minkowski's inequality gives
$
 \|qS_R Q\nu\|_2\le M_c\|f\|_2,\qquad
 M_c=\sum_{j\ge2}\mathbb P(K=j\mid K\ge1)B_j=O(cs).
$
Indeed with $x=cs$, the denominator $1-e^{-x}\ge x/2$ for small $x$, whereas the factorial-weighted sum in the numerator is at most $Cx^2$. In the smoothed fixed-point relation regard $H=qS_RQ\nu$ as one fixed vector and iterate only $A=(1-q)P$:
$
 f=A^4 f+\sum_{i=0}^{3}A^iH.
$
By (3) this implies $1\le\rho+4M_c$, a contradiction for $c$ sufficiently close to one. Thus $\theta=1$. All realized forward root boundary values are real almost surely at each allowed $E$, by the branching law, finite-tree exclusions and countably many labels.

To obtain the full operator statement, a root is not presumed cyclic. For any vertex, its cavity towards the parent is a finite path back to the original root with finitely many incident off-path forward branches at each ancestor. Induction from the original root along this path, using the multiplied Schur identity and finite boundary values, makes every parent-side cavity value real; consequently the full diagonal at the vertex is real. Fubini gives zero a.c. part of each full diagonal spectral measure simultaneously almost surely, since the density is the boundary imaginary part divided by $\pi$ at almost every energy. The vertex vectors span the Hilbert space; the a.c. projection vanishes. Conditioning on the positive-probability survival event preserves the assertion.

## References

1. [Arras and Bordenave, Existence of absolutely continuous spectrum for Galton–Watson random trees](https://arxiv.org/abs/2105.10177).
2. [Becker and Oltman, Quantum percolation conjecture on regular trees](https://arxiv.org/abs/2609.38017).
3. [Bordiga, Cipolloni and Salvi, Sharp threshold for the emergence of absolutely continuous spectrum in Galton–Watson trees](https://arxiv.org/abs/2612.26946).
4. [Salez, Quelques conséquences de la convergence locale faible pour les graphes aléatoires](https://theses.hal.science/tel-00637130).
