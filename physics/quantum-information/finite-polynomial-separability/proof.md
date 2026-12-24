# When finite polynomial inequalities characterize quantum separability

**Felix Dongting Fei**  
December 17, 2026

**Concurrent work.** [Lluis Eriksson, AIRR v1](https://airr.science/papers/ARR-2026-30ZBNX9DRY8YW9BY/versions/v1/), Theorems 1–2, gives the same bipartite dichotomy and fixed finite necessary multi-copy witness obstruction. Our proof was publicly available by December 18, 2026, 00:39:57 UTC ([fixed version](https://github.com/felixfei-research/Research/blob/735eca52d3fca7bf2aca922e17e0525fa29aa1f5/physics/quantum-information/finite-polynomial-separability/proof.pdf)); the AIRR version record is dated December 18 at 13:16:16 UTC, not evidence of absolute earlier or later public priority. Additional scope here is the multipartite classification and open missed-state neighborhoods, including all fixed-cut separable interiors. The shared bipartite conclusion is not counted again as an independent first result.

**Abstract.** For finite-dimensional complex quantum systems we classify when full separability is described by one finite conjunction of weak polynomial inequalities in the state, without auxiliary variables. In the bipartite setting this holds exactly when \((m-1)(n-1)\leq2\), and it fails whenever at least three local factors are nontrivial. The same classification holds for homogeneous local-unitary invariant tests of the unnormalized cone. In the negative cases, every fixed list of individually necessary tests misses open sets of entangled states with strictly positive partial transposes, even near any prescribed pure product state. In the multipartite case the missed states can also lie in the interior of every fixed-cut separable set. The obstruction does not exclude finite Boolean semialgebraic descriptions, numerical processing of polynomial coordinates, or countable criteria.

Part I gives the classification and the shared bipartite obstruction. Part II records the full three-qubit proof, including its fixed-cut promise and quantitative arc statement. Part III combines the crossing families to give open misses near pure product states. Part IV compares finite necessary tests with the semialgebraic and countable results of Fraser and coauthors. Equation and section numbers are local to each part unless another part is named.

## Part I: Finite polynomial tests for separability: a common obstruction in 2 by 4 and 3 by 3

**Abstract.** Over complex local Hilbert spaces, a finite conjunction of weak polynomial inequalities in a state itself characterizes bipartite separability exactly in the cases $(m-1)(n-1)\le 2$. The same classification holds for finite homogeneous local-unitary invariant tests of the unnormalized cone. In both minimal negative cases we use a single face modeled by degree-four moments on the two-sphere. At the mean of seven cube vertices there are only four independent quartics vanishing to second order. An explicit supporting quartic and two families of curves on the sphere give opposite local requirements on any finite polynomial list. We realize these requirements on actual density matrices, not just on a formal tangent cone. Together with the three-qubit obstruction, recalled below, this classifies the two conjectures of Chen and Đoković in all finite dimensions.

### 1. The classification

Work on the real vector space of Hermitian operators on $\bigotimes_{i=1}^k\mathbb C^{d_i}$, or on its trace-one affine hyperplane. The normalized fully separable set $S$ is the convex hull of unit product projectors, and $K S=\mathbb R_{\ge0} S$. By a polynomial we mean a real polynomial in real coordinates, with no auxiliary variables.

**Theorem.** The following are equivalent.

1. $S$ is basic closed in the trace-one hyperplane, i.e. it is given by one finite list of simultaneous inequalities $p_j\ge0$.
2. Such a list is exact on the promise that the input is a density matrix.
3. $K S$ is defined by a finite conjunction of weak inequalities for homogeneous local-unitary invariant polynomials.
4. After deleting one-dimensional factors there are zero or one factors, or there are two of sizes $m,n$ with $(m-1)(n-1)\le2$.

Conditions 1 and 3 are the properties in [1, Definition 1 and Conjectures 4, 5]. Each of 1 and 3 implies 2. The positive cases and the dimension reductions are given in Section 5. Sections 2–4 are the common bipartite obstruction. This does not preclude Boolean combinations (indeed $S$ is semialgebraic), auxiliary variables, or infinite families of inequalities.

### 2. One section of both bipartite problems

Let $\Omega=\{(x,y,z):x^2+y^2+z^2=3\}$, $V$ the real functions on $\Omega$ given by polynomials of degree at most four, and
$$
\mathcal M=\operatorname{conv}\{\operatorname{ev}_v:v\in\Omega\}\ \subset\ \{\ell\in V^*:\ell(1)=1\}.
$$
This is a compact convex set in finite dimension. By separation, an $\ell$ in the displayed hyperplane is in $\mathcal M$ iff $\ell(F)\ge0$ for all $F\in V$ nonnegative on $\Omega$: subtract the minimum from a separating polynomial.

Let $X,Y,Z$ be the Pauli matrices and set
$$
P(v)=\tfrac12(I+(xX+yY+zZ)/\sqrt3),\qquad
T(\ell)=\ell\big(P(v)^{\otimes4}\big),
$$
applying $\ell$ entrywise by complex linear extension. Each $P(v)$ is a pure qubit projector, and all such projectors occur. $T$ is real-linear and trace preserving in the sense $\operatorname{Tr}T(\ell)=\ell(1)$. It is injective: testing against tensor products of $I,X,Y,Z$ recovers every monomial moment up to degree four with a nonzero scale. Every $T(\ell)$ is Hermitian and supported on $W=\operatorname{Sym}^4\mathbb C^2$ since these linear properties hold pointwise.

For $r=1,2$ identify
$$
B_r=\operatorname{Sym}^{r}\mathbb C^2\otimes\operatorname{Sym}^{4-r}\mathbb C^2
$$
with $\mathbb C^{r+1}\otimes\mathbb C^{5-r}$ by orthonormal local bases, e.g. the normalized symmetric weight vectors. We have $W\subset B_r$. Restricting $T(\ell)$ to $B_r$ loses nothing; denote the restriction by $T_r(\ell)$. Then
$$
T_r(\ell)\in S_{r+1,5-r}\quad\Longleftrightarrow\quad \ell\in\mathcal M
\qquad(\ell(1)=1). \tag{1}
$$
The implication from right to left follows by grouping four identical qubits. Conversely in any positive product-projector decomposition of a matrix supported on $W$, every vector in a positive-weight summand is in $W$: take the trace against the orthogonal complement projector. If a unit vector in $W$ is product across the two groups, then across any pair of qubits from opposite groups the reduced state is $\rho_i\otimes\rho_j$. Its swap expectation is $\operatorname{Tr}(\rho_i\rho_j)=1$ by symmetry. Cauchy–Schwarz and $\operatorname{Tr}(\rho_i^2),\operatorname{Tr}(\rho_j^2)\le1$ force both to be the same pure state. All qubits therefore have the same pure marginal, and successive Schmidt factorizations give $u^{\otimes4}$ up to phase. Injectivity of $T$ now proves (1). The underlying symmetric-state facts are classical [2,3].

### 3. Four supporting coordinates at seven points

Let $o=(1,1,1)$ and $\Lambda$ be the average of evaluations at the seven vertices of $\{\pm1\}^3$ other than $o$. Importantly, $T(\Lambda)$ is positive definite on $W$: any five distinct qubit lines have fourth powers spanning $W$. Indeed, a linear functional annihilating those powers is a homogeneous binary quartic with five distinct projective roots and must vanish identically, hence the functional is zero by the monomial coefficients. Thus **all sufficiently small perturbations of $\Lambda$ with mass one map to physical density matrices** in either bipartite space, though supported on the five-dimensional subspace $W$.

Write
$$
q_1=x^2-1,\qquad q_2=y^2-1,\qquad q_3=z^2-1=-q_1-q_2,
\qquad H=(1+x)(1+y)(1+z)(x+y+z-1).
$$
A function on the smooth sphere has a double zero at a point if its value and both tangential first derivatives vanish there.

**Lemma 1.** The functions in $V$ with double zeros at all seven vertices form exactly
$$
\operatorname{span}\{q_1^2,\ q_1q_2,\ q_2^2,\ H\}. \tag{2}
$$
In particular, if $F\ge0$ on $\Omega$ and $\Lambda(F)=0$, then
$$
F=a q_1^2+b q_1q_2+c q_2^2+dH,\qquad d=F(o)/16\ge0 .
\tag{3}
$$

**Proof.** Reduce squares using $x^2=1+q_1$, $y^2=1+q_2$, $z^2=1-q_1-q_2$. Every $F$ is a squarefree multilinear part plus $q_1 L_1+q_2 L_2$ with each $L_i$ squarefree multilinear of degree at most two, plus a homogeneous quadratic in $q_1,q_2$. Squarefree monomials on the eight vertices form the orthogonal sign-character basis. The reduction is unique: restriction to the vertices determines the multilinear part, differentiation there in the local coordinates $q_1,q_2$ then determines $L_1,L_2$, and the homogeneous quadratic is determined on an open set. The local coordinates are valid by the signed square-root parametrization.

$H(o)=16$, and $H$ has double zeros at the seven others: two factors vanish even at a vertex with exactly one minus sign. Subtract $F(o)H/16$ from a function having those double zeros. Its multilinear part now vanishes on all eight vertices. Each $L_i$ vanishes at the seven by differentiation, hence at the eighth too: its $xyz$ character coefficient is zero, so it cannot be supported on a singleton. This proves (2). Nonnegativity with zero mean forces double zeros, proving (3). $\square$

For real $t,s$ let $D_{t,s}\in V^*$ assign to the four ordered functions of (2) the values
$$
(1,\ t,\ t^2,\ -t+s).
\tag{4}
$$
Set it equal to zero on $1,x,y,z,xy,xz,yz$ and their multiples by $q_1$ or $q_2$. This defines it uniquely: in the preceding basis $H$ replaces $xyz$, since its restriction to the cube has nonzero $xyz$ coefficient. In particular $D_{t,s}(1)=0$, and the direction depends polynomially on $t,s$.

**Lemma 2.** For all nonnegative $F$ as in (3),
$$
D_{t,s}(F)\ge0\quad\text{if }s\ge0,\quad\text{or if }-1<t<0\text{ and }-t+s\ge t(1+t). \tag{5}
$$
On the other hand, for $1<t<2$ the function
$$
F_t=H+q_1q_2+(q_2-tq_1)^2
\tag{6}
$$
is nonnegative on $\Omega$, with $\Lambda(F_t)=0$ and $D_{t,s}(F_t)=s$.

**Proof.** Follow a curve with $(q_1,q_2,q_3)=w(1,t,-1-t)$ by taking the signed square roots of $1+q_i$ near $w=0$. At a vertex with negative coordinates $i,j$ only, $H/w^2$ tends to $-c_i c_j$ where $(c_1,c_2,c_3)=(1,t,-1-t)$: the two vanishing factors have linear terms $-wc_i/2,-wc_j/2$, and the other factors tend to $2,-2$. Nonnegativity of $F/w^2$ at the limits from $(-,-,+)$ and $(+,-,-)$ yields
$$
a+bt+ct^2+d(-t)\ge0,\qquad a+bt+ct^2+d\,t(1+t)\ge0.
$$
Since $d\ge0$, (5) follows.

For (6), use
$$
H+q_1q_2=(1+x)(1+y)(x+z)(y+z)
\tag{7}
$$
and its permutations. This is nonnegative when $q_1,q_2$ have the same weak sign. Indeed, if both are nonnegative then $|x|,|y|\ge1\ge|z|$, so $(1+x)(x+z)$ and $(1+y)(y+z)$ are nonnegative. If both are nonpositive then $|x|,|y|\le1\le|z|$ and $(x+z)(y+z)\ge0$. If $q_1q_2<0$, then $q_3$ shares a weak sign with one of them. In the case $q_1q_3\ge0$, (7) permuted gives
$$
H+q_1q_2\ \ge\ q_1(q_2-q_3)=q_1^2+2q_1q_2\ \ge\ -q_2^2.
$$
In the other case the bound is $-q_1^2$. For opposite signs and $t>1$, $(q_2-tq_1)^2\ge\max(q_1^2,q_2^2)$. Thus $F_t\ge0$. Its evaluations follow directly from (4). $\square$

### 4. Returning to actual states; the polynomial contradiction

Let $J$ be normalized surface integration on $\Omega$. It is strictly positive on every nonzero nonnegative $F\in V$. Form the polynomial family
$$
\ell_{t,s,\epsilon,\eta}=\Lambda+\eta\big[D_{t,s}+\epsilon(J-\Lambda)\big].
\tag{8}
$$
Its mass is one. For each fixed $t,s,\epsilon$ all sufficiently small $\eta>0$ yield genuine states by Section 3.

* **Inside.** Whenever (5) applies, for every fixed $\epsilon>0$ all sufficiently small $\eta>0$ give $\ell_{t,s,\epsilon,\eta}\in\mathcal M$. Otherwise take $\eta_j\downarrow0$ and nonnegative separating functions $G_j$ of unit norm in $V$ with $\ell_{t,s,\epsilon,\eta_j}(G_j)<0$. Pass to a convergent subsequence with unit limit $G\ge0$. Then $\Lambda(G)=0$. Since $\Lambda(G_j)\ge0$, the perturbation direction has negative value on each $G_j$, hence nonpositive value at $G$. This contradicts (5) and $\epsilon J(G)>0$.
* **Outside.** For $1<t<2$ and any fixed $s<0$, take $0<\epsilon<-s/J(F_t)$. Then (8) evaluated at (6) is $\eta(s+\epsilon J(F_t))<0$ for every $\eta>0$. In particular for all sufficiently small $\eta>0$ the states are entangled by (1).

Consequently, in the order **fix $t$, choose sufficiently small nonzero $s$, then sufficiently small positive $\epsilon$, then sufficiently small positive $\eta$**, both signs of $s$ give separability for $-1<t<0$ (the second inequality in (5) is strict at $s=0$). For $1<t<2$ only the positive sign gives separability. This conclusion is not an inference that tangent cones preserve basic closedness.

Fix either bipartite system and suppose a finite list $p_j\ge0$ works on physical states. Substitute $T_r(\ell_{t,s,\epsilon,\eta})$ into that same list, dropping identically zero polynomials. In each remaining polynomial take the least power of $\eta$ with nonzero coefficient polynomial, then in that coefficient the least power of $\epsilon$, and then the least power of $s$. Write the resulting term as
$$
\eta^{a_j}\epsilon^{b_j}s^{c_j}A_j(t),\qquad A_j\not\equiv0.
$$
For any fixed $t$ avoiding the finite union of roots of the $A_j$, the sign in the stated order of smallness is exactly $\operatorname{sgn}(s^{c_j}A_j(t))$: first fix $s$ so the leading coefficient in $s$ controls its polynomial, then $\epsilon$, then $\eta$. At each step bounds may depend on earlier choices and may be made common to the finite list.

Choose such a $t$ in $(-1,0)$. Both signs must pass, so every $c_j$ is even. Choose such a $t$ in $(1,2)$. Positive $s$ must pass, so every $A_j(t)>0$. Negative $s$ now passes all tests too, contradicting the outside case. The empty list also fails. This proves failure of condition 2 simultaneously in the two minimal bipartite dimensions. In fact for any fixed finite collection of necessary tests, at every slope in $(1,2)$ except possibly finitely many, the indicated exterior perturbations in that order of smallness pass the collection.

### 5. Dimension reductions and the three-qubit case

In bipartite dimensions, assume $m\le n$ by swapping factors. With $m,n\ge2$, the negative region consists of $m=2,n\ge4$ and $m,n\ge3$. Embed the indicated minimal pair by local isometries. These preserve and reflect separability: local compression recovers the original state, taking each product term to a nonnegative multiple of a product projector or to zero. Thus a list valid on density matrices in the larger system would pull back by a linear substitution to a forbidden list. Adding parties in fixed pure states also preserves and reflects full separability, by partial trace. One-dimensional parties do not change the question.

With no more than one nontrivial party all positive semidefinite operators are separable. With two nontrivial parties in $2\times2$ or $2\times3$, the PPT theorem [4] characterizes separability by positivity of $\rho$ and a partial transpose $\rho^\Gamma$. For a Hermitian operator $A$ positivity is equivalent to nonnegativity of all nonleading coefficients of $\det(uI+A)$: the real spectrum shows necessity, and the polynomial then has no positive root. These are homogeneous invariant polynomials when $A=\rho$ or $\rho^\Gamma$; on the transposed factor local unitary conjugation becomes conjugation by the complex conjugate unitary. This gives conditions 1 and 3, including the zero operator in the cone.

For three or more nontrivial parties the preceding reductions leave only $2\times2\times2$. For completeness we include the short separate obstruction from the three-qubit argument in Part II [5]; grouping that example alone does **not** prove either bipartite case.

In lexicographic order $000,\ldots,111$, take the real symmetric matrix $R(a,b)$ with all diagonal entries $1/8$, upper antidiagonal entries $(a,a,b,0)/8$, and other entries zero except for the transpose. It is a density matrix for $|a|,|b|\le1$ by the four complementary pairs. Full separability is equivalent to
$$
\exists\, C\in[0,1]:\quad a^2\le C,\qquad b^2\le4C(1-C).
\tag{9}
$$
Indeed the four rescaled real antidiagonal entries for a pure product state are
$$
\lambda\,(\cos(\alpha+\beta),\cos(\alpha-\beta),
\cos(\gamma+\beta),\cos(\gamma-\beta)),
$$
where $\theta_i$ are the arguments of the local upper off-diagonal entries (arbitrary for zero entries), $\lambda$ is eight times the product of their moduli (so $0\le\lambda\le1$), and $(\alpha,\beta,\gamma)=(\theta_1+\theta_2,\theta_3,\theta_1-\theta_2)$. The origin is the midpoint of opposite tuples with $\lambda=1$ by adding $\pi$ to $\alpha,\gamma$. Conversely any such tuple with $\lambda=1$ is realized with equal local amplitudes in modulus and suitable phases. Averaging the projector over all even-parity local $Z$ flips leaves just diagonal and complementary pairs (their bit differences are orthogonal modulo two to all even strings). Averaging also with its conjugate makes it real. Both operations preserve full separability.

Thus take an expectation over unscaled cosine tuples. Then $a=E(\cos\alpha\cos\beta)$ and $b/2=E(\cos\gamma\cos\beta)=-E(\sin\gamma\sin\beta)$. With $C=E\cos^2\beta$ and $D=E\cos^2\gamma$, Cauchy–Schwarz gives $a^2\le C$ and $b^2/4\le\min(CD,(1-C)(1-D))\le C(1-C)$, comparing $D$ with $1-C$. Conversely choose $\cos\beta=\sqrt C$ with $\beta\in[0,\pi/2]$, $\alpha=0$, $\gamma=\beta-\pi/2$. The tuple is $(\sqrt C,\sqrt C,2\sqrt{C(1-C)},0)$. Shifting $\alpha,\gamma$ independently by $\pi$ and mixing the four choices gives the entire rectangle in (9).

For $0<u<1$ put $a=2u/(1+u^2)$ and $b=4u(1-u^2)/(1+u^2)^2+s=2a\sqrt{1-a^2}+s$. By maximizing $4C(1-C)$ over $[a^2,1]$, both signs of sufficiently small nonzero $s$ give full separability for $0<u<\sqrt2-1$; only negative $s$ does for $\sqrt2-1<u<1$. Both signs give physical states on both open intervals. After positive denominator clearing, a finite polynomial list on $R(a,b)$ is impossible by the same leading-power argument in $s$ alone: avoid finitely many zeros in $u$, force all leading powers even on the first interval, and contradict the second. This proves the theorem. $\square$

### 6. Relation to prior work

The symmetric-state representation [2,3] and the use of double zeros to study the gap between nonnegative polynomials and sums of squares [6] are not novelty claims. The point here is the explicit seven-vertex support calculation, the switch in (5)–(6), and how this excludes an arbitrary finite conjunction on **actual states**. Failure of a sum-of-squares relaxation alone would not do this. Fawzi [7] treats precisely the same negative bipartite dimensions for a different property: existence of a finite semidefinite lift. A general conjunction of polynomial inequalities need not have such a lift, so that theorem does not supply the required conclusion. Conversely, the obstruction here is to the conjunction, not a proof against lifts. Failure of a **single** test as in [8] does not rule out a finite list. The three-qubit formula in Section 5 also follows from [9]; the associated four-coordinate correlation body was already identified as non-basic in [10]. Neither fact alone identifies a non-basic bipartite separable section.

### Sources

1. L. Chen and D. Ž. Đoković, [Dimensions, lengths and separability in finite-dimensional quantum systems](https://arxiv.org/pdf/1206.3775v4#page=3), §II, pp. 2–3, Definition 1, Corollary 3, Conjectures 4 and 5 and the paragraph immediately following them.
2. J.-Y. Chen, Z. Ji, N. Yu and B. Zeng, [Dichotomy of entanglement depth for symmetric states](https://arxiv.org/pdf/1603.03245#page=2), p. 2, pure and mixed symmetric-support argument.
3. F. Bohnet-Waldraff, D. Braun and O. Giraud, [Entanglement and the truncated moment problem](https://arxiv.org/pdf/1704.02277#page=2), §II.A, equations (2)–(7), pp. 2–3.
4. M. Horodecki, P. Horodecki and R. Horodecki, [Separability of mixed states: necessary and sufficient conditions](https://arxiv.org/pdf/quant-ph/9605038#page=8), Theorem 3.
5. Part II of this paper, Sections 2–4. The shorter argument used in this part is reproduced in Section 5.
6. G. Blekherman, G. G. Smith and M. Velasco, [Sums of squares and varieties of minimal degree](https://arxiv.org/pdf/1308.0751#page=8), Procedure 3.3 and Remark 3.4.
7. H. Fawzi, [The set of separable states has no finite semidefinite representation except in dimension 3 by 2](https://arxiv.org/pdf/1905.02575#page=3), Theorem 1 and §5.
8. The Omega Institute, [No single polynomial inequality characterizes separability in every dimension](https://the-omega-institute.github.io/trureturing-mdbook/Problems/kruger-werner-2005-single-polynomial-separability-refutation.html), qubit–qutrit obstruction.
9. L. Chen, K. H. Han and S.-H. Kye, [Separability criterion for three-qubit states with a four dimensional norm](https://arxiv.org/pdf/1705.05557v2#page=17), Theorems 3.2 and 4.2, Corollary 4.3.
10. T. P. Le, C. Meroni, B. Sturmfels, R. F. Werner and T. Ziegler, [Quantum Correlations in the Minimal Scenario](https://quantum-journal.org/papers/q-2023-03-16-947/pdf/#page=6), Theorem 1, p. 6 and Fig. 11.

## Part II: Full separability is not basic closed: a three-qubit counterexample to Chen and Đoković

**Abstract.** No finite conjunction of weak polynomial inequalities in the entries of a density matrix characterizes full separability when at least three local dimensions are nontrivial. The conclusion remains true on inputs promised to be separable across every bipartition and positive definite after every partial transpose, including the identity. The proof identifies an affine section of the fully separable states with the familiar four-coordinate quantum correlation body and gives a direct two-variable obstruction. A single rational arc passes from the interior of the section to its boundary. We also bound the number of arc parameters where a finite list of necessary tests can detect arbitrarily close exterior states along the chosen transverse direction.

### 1. Statement and scope

Let $H'$ be the real affine space of trace-one Hermitian operators on a tensor product of finite-dimensional complex Hilbert spaces. Write $S$ for the convex hull of the normalized pure product projectors, i.e. the **fully** separable states. Use real polynomial functions on $H'$; equivalently use real and imaginary parts of matrix entries. A basic closed description is a single finite conjunction $f_j(\rho)\geq 0$ with no auxiliary variables. Equality constraints can be written as pairs of weak inequalities.

**Theorem.** If at least three factors have dimension at least two, then $S$ is not basic closed in $H'$. In fact, no such list is exact even when tested only on states separable across each bipartition and strictly positive under every partial transpose.

This supplies the multipartite counterexample to the universal assertions of Chen and Đoković [1, Definition 1 and Conjectures 4 and 5]. Conjecture 4 asks for basic closedness in $H'$. Conjecture 5 asks for a finite set of homogeneous, local-unitary invariant polynomial inequalities defining the separable cone. Restricting any such cone description to trace one gives the forbidden description. The second failure is a consequence, not an independent obstruction. The theorem makes no claim about the analogous basic closedness question for two parties, in particular $2\times4$ or $3\times3$. Grouping qubits would change the question.

### 2. Real equidiagonal X-states

In lexicographic order $000,001,\ldots,111$, put
$$
R(c)=\frac18\left(I_8+\sum_{j=1}^4 c_j(E_{j,9-j}+E_{9-j,j})\right),
\qquad c\in\mathbb R^4.
$$
Here $E_{ij}$ are matrix units with one-based indices. The trace is one, and in complementary pairs of basis vectors the eigenvalues are $(1\pm c_j)/8$. Every partial transpose permutes the four real complementary-pair couplings: it exchanges the row and column bits in the chosen positions. Thus all partial transposes are positive definite whenever $\max_j |c_j|<1$.

Moreover every $R(c)$ with $\max_j |c_j|\leq1$ is separable across every fixed bipartition. For any choice of the singled-out qubit, split the two-qubit side into the two orthogonal subspaces spanned by complementary pairs of binary strings. Each resulting block, apart from scale, is a two-qubit matrix with diagonal one and two real anti-diagonal couplings $u,v\in[-1,1]$. At the four corners of the square these are $I_4\pm X\otimes X$ or $I_4\pm Y\otimes Y$, where $X,Y$ are Pauli matrices. Each is diagonal and nonnegative in a product eigenbasis. Convexity, followed by summing the blocks, proves the assertion for this cut. The decomposition may depend on the cut.

#### The correlation-body identification

The condition $R(c)\in S$ is equivalent to $c$ lying in the convex hull of
$$
v(\alpha,\beta,\gamma)=
(\cos(\alpha+\beta),\cos(\alpha-\beta),
 \cos(\gamma+\beta),\cos(\gamma-\beta)).
\tag{1}
$$

Indeed, for a normalized product vector with local amplitudes $(u_k,v_k)$, write $u_k\overline{v_k}=r_k e^{i\theta_k}$, where $0\leq r_k\leq 1/2$. Eight times the real parts of the four upper anti-diagonal entries of its projector equal
$$
8r_1 r_2 r_3\,v(\theta_1+\theta_2,\theta_3,\theta_1-\theta_2).
$$
Zero amplitudes cause no problem since the corresponding phase is arbitrary. The coefficient lies in $[0,1]$ and the origin is in the hull, by shifting both $\alpha$ and $\gamma$ by $\pi$. Taking convex combinations proves necessity.

Conversely any three angles in (1) can be realized by solving the displayed linear relations for the $\theta_k$ and taking all local factors $(1,e^{-i\theta_k})/\sqrt2$. Average the projector over the four local sign changes $Z^{s_1}\otimes Z^{s_2}\otimes Z^{s_3}$ with $s_k\in\{0,1\}$ and $\sum_k s_k$ even, where $Z=\mathrm{diag}(1,-1)$. Only the diagonal and complementary pairs survive: the bitwise difference must be orthogonal modulo two to every even string, hence $000$ or $111$. Averaging the result with its complex conjugate gives exactly $R(v(\alpha,\beta,\gamma))$. Both averages preserve full separability, since they are mixtures of product projectors. This proves sufficiency.

After negating the second and third angles inside the cosines in (1), the four angles sum to zero; conversely the three free parameters realize every such quadruple modulo $2\pi$ (choose representatives summing to zero). Thus this four-dimensional affine section is exactly the minimal quantum correlation body of Le, Meroni, Sturmfels, Werner and Ziegler [2, Theorem 1(b)]. They already identified **that body** as non-basic [2, p. 6 and Fig. 11]. It is important here that this is a section of $S$, not merely a projection. The phase expression also has older separability antecedents [3,4]. For completeness, we prove the obstruction directly on a two-dimensional subspace.

### 3. The planar section and its exact criterion

Set $c=(a,a,b,0)$ and $K=\{(a,b):R(a,a,b,0)\in S\}$, with the tuple understood in the argument of $R$. We claim that
$$
(a,b)\in K\ \Longleftrightarrow\
\exists\,C\in[0,1]:\quad a^2\le C,\qquad b^2\le 4 C(1-C).
\tag{2}
$$

Take a finite convex combination in (1), viewed as an expectation. Then
$$
a=\mathbb E(\cos\alpha\cos\beta),\qquad
b/2=\mathbb E(\cos\gamma\cos\beta)=-\mathbb E(\sin\gamma\sin\beta).
$$
With $C=\mathbb E\cos^2\beta$ and $D=\mathbb E\cos^2\gamma$, Cauchy–Schwarz gives
$$
a^2\le C,\qquad b^2/4\le\min\{CD,(1-C)(1-D)\}\le C(1-C).
$$
The last inequality uses the first term if $D\le 1-C$, the second otherwise. Conversely take $\beta\in[0,\pi/2]$ with $\cos\beta=\sqrt C$, put $\alpha=0$ and $\gamma=\beta-\pi/2$. Formula (1) gives $(\sqrt C,\sqrt C,2\sqrt{C(1-C)},0)$. Shifting $\alpha$ and $\gamma$ independently by $\pi$ gives all sign choices for the first pair and the third entry. Their convex hull is the required rectangle, including the cases where it degenerates. This proves (2).

Maximizing $C(1-C)$ on $[a^2,1]$ yields
$$
K=\{2a^2\le1,\ b^2\le1\}\ \cup\
  \{b^2\le4a^2(1-a^2)\}.
\tag{3}
$$
Indeed the maximizing $C$ is $1/2$ if $a^2\le 1/2$ and $a^2$ if $1/2<a^2\le1$; $|a|>1$ is impossible. The second piece in (3) adds nothing to the first when $2a^2\le1$.

**Independent check from the literature.** In Chen, Han and Kye [5, p. 2], both diagonal four-vectors of our state have all entries $1/8$ and its upper anti-diagonal vector is $(a,a,b,0)/8$. Thus $\Delta_\rho=1/8$ and Theorem 3.2 (the dual-norm form of Theorem 2.1) reduces separability to $\|(a,a,b,0)\|_X'\le1$. For $a,b>0$, the triangle with sides $a,a,b$ is acute exactly when $b<\sqrt2\,a$. In this case their Theorem 4.2 gives
$$
\frac{2a^2 b}{\sqrt{(2a+b)b^2(2a-b)}}=
\frac{2a^2}{\sqrt{4a^2-b^2}}.
$$
In the right, obtuse or non-triangular case it gives $\max(a,b)$. Signs can be replaced by absolute values, and zero sides are covered by Corollary 4.3. This agrees with (3). The separability formula itself is not claimed as new.

### 4. A rational arc and the finite-conjunction obstruction

For $0<a<1$ set $B(a)=2a\sqrt{1-a^2}$. The portion of the graph with $0<a<1/\sqrt2$ is **interior in the plane** by the first piece of (3): $B(a)<1$. For $1/\sqrt2<a<1$ the graph is the upper boundary: small negative vertical increments stay in $K$ and small positive ones leave $K$. At every point of these two open arcs, all small vertical perturbations meet the strict positivity and bipartition promises of Section 2. We do not need the transition point $B(1/\sqrt2)=1$ to meet the strict promise.

Use the rational parametrization
$$
A(u)=\frac{2u}{1+u^2},\qquad
B_u=\frac{4u(1-u^2)}{(1+u^2)^2},\qquad 0<u<1.
$$
Here $B_u=B(A(u))$, $A$ is strictly increasing, and $A(\sqrt2-1)=1/\sqrt2$.

Consider any finite list of polynomial inequalities necessary on the promised fully separable states. Restrict to the plane by $p_j(a,b)=f_j(R(a,a,b,0))$. Discard identically zero restrictions: they cannot reject any point of the plane. For each remaining $p_j$ of total degree $d_j$, write
$$
(1+u^2)^{2d_j}p_j(A(u),B_u+t)=
 t^{m_j}\bigl(q_j(u)+t\,h_j(u,t)\bigr),
\tag{4}
$$
where $q_j$ is a nonzero polynomial and $m_j\ge0$ is the first exponent with a nonzero coefficient polynomial. The left side is polynomial, of degree at most $4d_j$ in $u$, by clearing the common denominator $(1+u^2)^2$ in each coordinate. It cannot vanish identically: varying $u$ and $t$ covers $(0,1)\times\mathbb R$ in the $(a,b)$ plane. In particular $\deg q_j\le4d_j$.

Choose a parameter in $(0,\sqrt2-1)$ avoiding every zero of every $q_j$. At this point both signs of sufficiently small nonzero $t$ must pass all tests. By (4), **every $m_j$ is even**, including the possible zero order. At any parameter in $(\sqrt2-1,1)$ also avoiding those zeros, small negative $t$ must pass all tests. Since the orders are even and the clearing factors are positive, all $q_j$ are positive there. Finiteness now gives a common interval of small positive $t$ passing every test. These states are not fully separable and still meet all promises. This is the contradiction.

In particular, for any such finite list, outside at most $4\sum_j d_j$ parameters of the boundary arc, every point has an outward vertical interval of undetected states. An empty remaining list passes everything and gives the same conclusion. Formula (3) therefore uses the minimum possible number of basic closed pieces for this plane: two. The argument uses no claim about interior in the ambient state space.

### 5. Larger systems and what the obstruction does not say

Reorder the parties to put three nontrivial ones first. Embed each qubit into the first two computational basis vectors of its local space. Let $V$ be the product isometry, $P=VV^*$, and $N=d_1d_2d_3$. Use the trace-one affine map
$$
R\ \longmapsto\ \frac{8VRV^*+I_N-P}{N}
  \ \otimes\ \bigotimes_{k>3}\frac{I_{d_k}}{d_k}.
\tag{5}
$$
The complement $I_N-P$ is a sum of computational product projectors. Full separability is preserved; conversely partial trace over the extra parties and local compression by $V^*$ recover $(8/N)R$, so it is reflected as well. On the strict part of the slice every partial transpose in the enlarged system is positive definite: the isometries are real coordinate inclusions and the complement supplies the identity off the image. Any bipartition either induces a cut of the three distinguished parties or keeps them together. Section 2 and the product form of the added factors give separability across that bipartition in either case. Pulling back a proposed list by (5) would contradict Section 4. This proves the theorem.

Nothing here excludes Boolean combinations, infinitely many witnesses, or auxiliary variables. For example (2) itself is a tiny semidefinite lift: require both
$$
\begin{pmatrix}1&a\\a&C\end{pmatrix}\succeq0,\qquad
\begin{pmatrix}2C&b\\b&2(1-C)\end{pmatrix}\succeq0
$$
for some real $C$. This is a different representation question from Fawzi's nonexistence result for finite semidefinite lifts of the full bipartite separable set in the non-PPT-exact dimensions [6]. An invariant semialgebraic model of the orbit space, as in [7, Appendix A], also does not imply one conjunction of polynomial tests. Finally, failure of a single inequality on a qubit–qutrit family [8] does not by itself rule out a finite conjunction: a quadrant already distinguishes these questions.

### References and source locations

1. L. Chen and D. Ž. Đoković, [Dimensions, lengths and separability in finite-dimensional quantum systems](https://arxiv.org/pdf/1206.3775v4#page=3), pp. 1–3, especially Definition 1 on p. 2 and Conjectures 4 and 5 on p. 3. [Journal DOI](https://doi.org/10.1063/1.4790405).
2. T. P. Le, C. Meroni, B. Sturmfels, R. F. Werner and T. Ziegler, [Quantum Correlations in the Minimal Scenario](https://quantum-journal.org/papers/q-2023-03-16-947/pdf/#page=6), Quantum 7, 947 (2023), Theorem 1(b), (d), (e), p. 6; [Fig. 11 and its caption](https://quantum-journal.org/papers/q-2023-03-16-947/pdf/#page=17), p. 17.
3. O. Gühne, [Entanglement criteria and full separability of multi-qubit quantum states](https://arxiv.org/pdf/1009.3782v2#page=5), pp. 5–6, Eqs. (8)–(12).
4. K. H. Han and S.-H. Kye, [Separability of three qubit Greenberger-Horne-Zeilinger diagonal states](https://arxiv.org/pdf/1608.01908v2#page=9), Eq. (3), p. 4; product sign averaging, p. 5; Theorem 4.3, p. 9.
5. L. Chen, K. H. Han and S.-H. Kye, [Separability criterion for three-qubit states with a four dimensional norm](https://arxiv.org/pdf/1705.05557v2#page=2), X-ordering and $\Delta_\rho$, p. 2; Theorem 2.1, p. 4; [Theorem 3.2](https://arxiv.org/pdf/1705.05557v2#page=11), p. 11; [Theorem 4.2 and Corollary 4.3](https://arxiv.org/pdf/1705.05557v2#page=17), p. 17.
6. H. Fawzi, [The set of separable states has no finite semidefinite representation except in dimension $3\times 2$](https://arxiv.org/pdf/1905.02575#page=3), Theorem 1; [journal article](https://doi.org/10.1007/s00220-021-04163-2).
7. T. C. Fraser, V. Blakaj, R. Rubboli, F. Huber and M. Fanizza, [Complete entanglement detection using polynomial invariants](https://arxiv.org/pdf/2606.16712v1#page=25), Appendix A, Theorem 15 and Corollary 16, pp. 24–25.
8. The Omega Institute, [No single polynomial inequality characterizes bipartite separability](https://github.com/the-omega-institute/trureturing/blob/421806efbc64ae57be75f35f051c07e8327d8b36/Blueprint/D5/S3/Quantum/Information/SeparabilitySinglePolynomialRefutation.md), fixed repository snapshot, Definition 1.3 and the affine qubit–qutrit example.

## Part III: Open sets of strictly PPT entangled states missed by every finite polynomial list

The proof uses the physical crossing families from Part I, Sections 2–5. We mix with a generic separable interior point after embedding in the target dimension and fixing the crossing parameters. This avoids forced polynomial identities on a lower-dimensional section and includes strict positivity in the same argument.

### Theorem

Use the trace-one real affine space of Hermitian matrices on finite-dimensional complex tensor products; all interiors, neighborhoods and open balls are in this full affine space. Delete trivial factors. Assume either two parties of sizes $m,n$ with $(m-1)(n-1)>2$, or at least three parties. Write $S$ for the fully separable states.

Fix **any pure product projector** $\pi$, any open neighborhood $U$ of $\pi$, and any finite list of real polynomials $p_j$ nonnegative on $U\cap\operatorname{int} S$. There exists a nonempty open ball in $U$ on which simultaneously:

* $\rho$ and every partial transpose of $\rho$ are positive definite;
* $\rho\notin S$;
* $p_j(\rho)>0$ for every $p_j$ not identically zero on the trace-one hyperplane (the others vanish there).

With at least three parties the ball may also be required to lie in the interior of the separable set for **each fixed bipartition**. Here the failure is of full separability, not a claim of genuine multipartite entanglement.

Thus a finite conjunction cannot be exact even up to a Lebesgue-null exceptional set in the indicated open promise region near a pure product state: any negative test value on an interior separable state would already give an open set of errors there. The ball depends on the tests and neighborhood; no uniform error volume is claimed.

### Proof

The compact set $S$ has nonempty interior. In dimension $d$ take the unit projectors on the coordinate vectors and the normalized sums $e_i+e_j$ and $e_i+\mathrm i e_j$ for $i<j$. They span the Hermitian matrices over the reals. Their tensor products give a full-dimensional simplex in the trace-one space. Every point of $\operatorname{int} S$ is positive definite and strictly positive after every partial transpose: each partial transpose is an invertible affine map preserving $S$, and $S$ lies in the positive semidefinite cone. Also each such point is interior to every bipartition-separable set.

#### 1. A reference state and a crossing in the target dimension

First prove the assertion in any open neighborhood $U_0$ of a fixed separable reference $\sigma$, to be specified. In either case below the constructions are made **in the target dimension** by fixed local coordinate isometries and, if necessary, tensoring with fixed pure ancillary parties. These embeddings preserve and reflect full separability by local compression and partial trace.

**Bipartite case.** Embed the $2\times4$ or $3\times3$ example as in Part I. Take $\sigma$ to be the embedded $T_r(\Lambda)$ and $A$ the embedded $T_r(\ell_{t,s,\epsilon,\eta})$ of Part I, (8). The following statements use the order: fix $t$, choose sufficiently small nonzero $s$ of the indicated sign, then sufficiently small positive $\epsilon$, then sufficiently small positive $\eta$. Bounds at each step can depend on all previous choices. $A$ is physical and in $U_0$ because it tends to $\sigma$ as $\eta\to0$ with previous choices fixed. For $-1<t<0$ both signs of $s$ give $A\in S$; for $1<t<2$ positive $s$ gives $A\in S$ and negative $s$ gives $A\notin S$.

**Multipartite case.** Use the embedded three-qubit $R(a,b)$ of Part I, Section 5 with
$$
a=\frac{2t}{1+t^2},\qquad b=\frac{4t(1-t^2)}{(1+t^2)^2}-s,\qquad t_0=\sqrt2-1 .
$$
Take $\sigma$ at $(t,s)=(t_0,0)$; it is fully separable by Part I, (9). Take open subintervals of $(0,t_0)$ and $(t_0,1)$ sufficiently close to $t_0$ that for fixed $t$ in either interval all small $s$ give $A\in U_0$. The same sign conclusions as above hold on the first and second interval respectively, now with no $\epsilon,\eta$. Both signs give density matrices. All these $A$ are separable for every fixed bipartition: on a $1|2$ split of the three qubits, the two-qubit side splits into the two subspaces spanned by complementary binary strings. Each block up to scale is $I_4$ with two real antidiagonal couplings in $[-1,1]$. At the four corners these are $I_4\pm X\otimes X$ or $I_4\pm Y\otimes Y$ for Pauli $X,Y$, diagonal and nonnegative in product bases. Use convexity and sum the blocks. A cut leaving the three qubits together is automatic because the added parties are in product states.

#### 2. Mixing and strict simultaneous signs

Assume the list is nonnegative on $U_0\cap\operatorname{int}S$. Enlarge it by the leading principal minors of $\rho$ and of all its partial transposes in fixed product bases. These are polynomials positive on $\operatorname{int}S$. Discard only polynomials identically zero on the **full** trace-one hyperplane. Call the remaining list $g_1,\ldots,g_N$. Choose $R\in\operatorname{int}S$ avoiding all their zero sets, possible since a finite product of nonzero polynomials is nonzero and cannot vanish on an open set.

After fixing the crossing parameters form
$$
B=(1-\tau)A+\tau R,\qquad 0<\tau<1 .
$$
For all sufficiently small $\tau>0$, $B$ remains in $U_0$. When $A\in S$, $B\in\operatorname{int}S$ by convexity and the interior ball at $R$. When $A\notin S$, it remains outside $S$ for sufficiently small $\tau$ by closedness, with no uniform bound in the previous parameters needed. In the multipartite case $B$ is interior to each bipartition-separable set by the same convexity argument.

Substitute $B$ in each $g_j$ and clear any denominators by positive powers of $1+t^2$. The resulting polynomials are all nonzero because substitution of $\tau=1$ gives $g_j(R)\ne0$ times the clearing factor. Take successively the coefficient of the least power with nonidentically zero coefficient, first in $\tau$, then in $\eta,\epsilon$ if present, finally in $s$. This gives leading terms
$$
\tau^{a_j}\eta^{b_j}\epsilon^{c_j}s^{d_j}Q_j(t),\qquad Q_j\not\equiv0,
$$
omitting absent variables. Away from the finitely many roots the actual sign is $\operatorname{sgn}(s^{d_j}Q_j(t))$ in the prescribed order of smallness, with $\tau$ chosen last. Indeed fix $s$ to control the innermost coefficient, next $\epsilon$, next $\eta$, last $\tau$, taking common bounds for the finite list at each step.

Choose a nonexceptional $t$ in the first interval. Both signs of $s$ give interior separable $B$, hence all $d_j$ must be even. Choose now a nonexceptional $t$ in the second interval. Positive $s$ forces $Q_j(t)>0$ for every $j$. Thus for a sufficiently small negative $s$ and subsequent positive parameters in order, the nonseparable $B$ passes **all** remaining tests strictly. In particular it and all its partial transposes are positive definite by Sylvester's criterion. The strict inequalities, membership in $U_0$, nonmembership in $S$ and the additional multipartite interior conditions persist on an open ball. This proves the assertion near $\sigma$.

#### 3. Moving the reference to any pure product neighborhood

Choose a product basis vector of positive expectation against $\sigma$ (the diagonal sums to one), and local unitaries sending it to a unit product vector for $\pi$. Follow by local invertible filters acting as identity on each target line and as a positive scalar $\delta$ on its orthogonal complement. Write $L$ for the product of these local maps, including the unitaries, and
$$
\Phi_L(\rho)=L\rho L^*/\operatorname{Tr}(L\rho L^*).
$$
As $\delta\downarrow0$, $\Phi_L(\sigma)\to\pi$ because the surviving diagonal coefficient is strictly positive. Fix $\delta>0$ giving $\Phi_L(\sigma)\in U$, and an open neighborhood $U_0$ of $\sigma$ with positive denominator mapped into $U$. The normalized filter and its inverse $\Phi_{L^{-1}}$ are mutually inverse on their positive-denominator domains, preserve and reflect full and fixed-cut separability, and preserve strict PPT by congruence with the transposed parties' local factors complex conjugated.

Pull each $p_j$ back by $\Phi_L$, multiplying by the denominator to its degree. The result is polynomial and nonnegative on $U_0\cap\operatorname{int} S$. No nonzero restriction to the trace-one hyperplane becomes identically zero: the map takes an open domain onto an open domain. Applying Steps 1–2 and mapping the resulting open ball forward gives an open set with every required property; take a ball inside it. $\square$

### Scope

The open ball is an obstruction even to using all three signs of each of finitely many individually necessary polynomial tests. On that ball the sign pattern agrees with a generic point of $U\cap\operatorname{int}S$: this latter open set is nonempty by mixing $\pi$ with an interior separable state, and a finite union of proper polynomial zero sets cannot cover it. The result does not preclude processing actual numerical values or using a Boolean formula whose individual predicates are not themselves necessary for separability. The comparison in Part IV uses only the classification in Part I, not this strengthening.

Existence of symmetric four-qubit PPT entanglement itself is much older; see [J. Tura et al., arXiv:1203.3711](https://arxiv.org/abs/1203.3711). The claim here concerns open sets missed by any given finite polynomial list, not the first existence of PPT entanglement.

## Part IV: What semialgebraicity does and does not give for polynomial entanglement witnesses

This comparison uses the bipartite classification in Part I, independently of its strict-PPT strengthening.

The comparison is with T. C. Fraser, V. Blakaj, R. Rubboli, F. Huber and M. Fanizza, [*Complete entanglement detection using polynomial invariants*, arXiv:2606.16712v1](https://arxiv.org/abs/2606.16712v1). Page numbers below refer to that version.

### Which claim changes?

[Section 3.4, p. 16, (68)](https://arxiv.org/pdf/2606.16712v1#page=16) fixes the form of a witness test: a Hermitian observable on finitely many copies gives the real polynomial
$$
p_W(\rho)=\operatorname{Tr}(W\rho^{\otimes\ell}),
$$
which must be nonnegative on separable states. Under the completeness convention of [Corollary 4, p. 5, (11)](https://arxiv.org/pdf/2606.16712v1#page=5), every entangled state must violate at least one test. Neither the definition nor that countable criterion is the issue.

The inference at issue is in [§4, Discussion, p. 18, the paragraph beginning “Fortunately” before the third discussion point](https://arxiv.org/pdf/2606.16712v1#page=18), and again in the [opening of Appendix A, p. 23](https://arxiv.org/pdf/2606.16712v1#page=23). There, ordinary semialgebraicity and the corresponding orbit-space description are used to infer existence of a finite complete family of polynomial witnesses, including a local-unitary invariant family. The discussion singles out dimensions $3\times3$ and $2\times4$.

This inference is false in the simultaneous-test sense above. For fixed $m,n$ such a family would give, on physical inputs,
$$
\rho\in S_{m,n}\quad\Longleftrightarrow\quad
p_{W_1}(\rho)\ge0\ \wedge\ \cdots\ \wedge\ p_{W_k}(\rho)\ge0.
$$
The main theorem excludes this for $(m-1)(n-1)>2$, even with arbitrary real polynomials and no invariance or homogeneity requirement. Different copy numbers for the different tests are already allowed. Even arbitrary Boolean postprocessing of the **pass/fail bits** of finitely many bona fide necessary tests cannot make them complete: all separable states have the all-pass pattern, and some entangled state has that same pattern.

### What remains intact?

1. **Countably many fixed tests.** [Corollary 4, (11)](https://arxiv.org/pdf/2606.16712v1#page=5) and [Corollary 12](https://arxiv.org/pdf/2606.16712v1#page=17) quantify over an unbounded index. The finite obstruction has no bearing on the countable criterion. It rules out any finite complete subfamily in the negative dimensions.
2. **A witness for each state.** The construction at [§3.4, (69)–(70), and the following paragraph](https://arxiv.org/pdf/2606.16712v1#page=16) permits the auxiliary operator and copy number to depend on the entangled state being detected. Existence separately for each state does not imply a finite universal list.
3. **Finite polynomial coordinates and Boolean descriptions.** [Appendix A, Theorem 15 and Corollary 16, pp. 24–25](https://arxiv.org/pdf/2606.16712v1#page=25) give a semialgebraic orbit model. Pulling its defining Boolean formula back by the invariant coordinate map gives a finite Boolean combination of polynomial predicates. Individual predicates in such a formula need not each be necessary for separability. This conclusion, and the use of finitely many invariant polynomial **values** with further processing, remain compatible with the classification in Part I. The obstruction is not to finite tomography or to semialgebraicity.

In short, a finite Boolean formula in invariant polynomial coordinates is not the same as a finite family of individually valid witness inequalities detecting every entangled state by a violation.

