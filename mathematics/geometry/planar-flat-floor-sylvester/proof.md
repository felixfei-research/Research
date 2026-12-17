# Sharp lower bound and a square-bound counterexample for the planar flat-floor Sylvester problem

**Felix Dongting Fei**  
December 17, 2026

**Abstract.** For a compact convex planar body with a nondegenerate segment as its exact intersection with a supporting line, adjoin that segment to the convex hull of \(m\) independent uniform points. The probability that every sampled point lies on the resulting boundary is at least \(2^m/[m!(m+1)!]\), with equality precisely for triangles based on the segment when \(m\geq2\). Overhang is allowed. A rational pentagon exceeds the proposed square upper bound at \(m=3\) on the full class as printed in Marckert and Morin's Conjecture 1.8. This refutes the printed upper bound, not the upper bound restricted to subprisms.

Part I compares the two caps at a common cumulative mass and proves the lower bound by induction. Part II gives the exact rational counterexample. Equation numbers are local to each part. These statements are for the anchored problem with the floor adjoined.

## Part I: The triangle lower bound with an arbitrary planar floor

**Theorem.** Let $K$ be compact convex in the plane with positive area, supported by a line whose intersection with $K$ is the nondegenerate segment $AB$. Let $Q_m(K;AB)$ be the probability that $m$ independent uniform points all lie on the boundary of their convex hull with $AB$ adjoined. Then
$$
                   Q_m(K;AB)\ \ge\ t_m=\frac{2^m}{m!(m+1)!}.
$$
For every $m\ge2$, equality holds exactly for triangles with base $AB$. There is no restriction on overhang beyond the two ends of the floor. This proves the **lower** half of Marckert and Morin [1], Conjecture 1.8 as printed. It is not a statement about the iid problem without the floor.

### The width at equal mass

Normalize affinely to area one, $A=(0,0)$, $B=(1,0)$, $K$ above the floor. Write $[\ell(y),r(y)]$ for the horizontal section at height $y$ and $w=r-\ell$. The functions $\ell,-r$ are convex and are continuous including endpoints by compactness and convexity. The width is positive below the maximum height $H$. Put $C(z)=\int_0^z w(y)\,dy$, $z(c)=C^{-1}(c)$ and $W(c)=w(z(c))$.

The function $\sqrt{1-C(z)}$ is concave: the Minkowski interpolation of the two caps above heights $z_1,z_2$ is contained in the cap at the interpolated height, so apply planar Brunn–Minkowski. Its derivative in the interior is $-w(z)/(2\sqrt{1-C(z)})$. Consequently $W(c)/\sqrt{1-c}$ is nondecreasing, and
$$
 z(c)W(c)=\int_0^c\frac{W(c)}{W(s)}\,ds
      \ \ge\int_0^c\frac{\sqrt{1-c}}{\sqrt{1-s}}\,ds
      =2\sqrt{1-c}(1-\sqrt{1-c}).                                  \tag{1}
$$
If equality holds at every $0<c<1$, then $W(c)=\sqrt{1-c}$ since $W(0)=1$. Hence $w(z)=1-z/2$, $H=2$. As $r$ and $-\ell$ are both concave and have affine sum, both are affine, giving a triangle. Otherwise the inequality is strict on an open subinterval by continuity.

### Splitting at the highest point

Fix the unique highest sampled point $P=(\ell(z)+u w(z),z)$, $0<u<1$, and consider the part of $K$ below height $z$. The triangle $ABP$ leaves a left and a right cap, cut off respectively by $AP$ and $BP$; their exact supporting segments are $AP$ and $BP$. At height $0\le y\le z$ their intervals are
$$
 [\ell(y),yP_x/z]\quad\hbox{and}\quad
 [1+(P_x-1)y/z,r(y)] .
$$
Both contain the respective triangles cut out by replacing $\ell,r$ by their endpoint chords on $[0,z]$. Thus their areas $L,R$ satisfy
$$
       L\ge u z w(z)/2,\qquad R\ge (1-u)z w(z)/2.                  \tag{2}
$$
For any triangle with base $AB$ both (1) and (2) are equalities.

Success requires no other point in the central triangle and successful floor events separately in both caps. These conditions suffice as well: the outer chain of the left cap hull with $AP$ adjoined is a convex left boundary from $A$ to $P$, because those are its bottom and top and $AP$ is its right boundary; the right cap has the reverse description. The region between the two outer chains is convex, and is exactly the hull with $AB$ adjoined, since its boundary vertices belong to the combined sample and endpoints. All collinearities or height ties in question are null events.

The area element for $P$ is $dc\,du$. Assigning the highest index, then the remaining points to the two caps, gives for $m\ge1$
$$
 Q_m=m\int_0^1\!\int_0^1
 \sum_{k+j=m-1}\binom{m-1}{k}
          L^k R^j Q_k(K_L;AP) Q_j(K_R;BP)\,du\,dc,                \tag{3}
$$
where $Q_0=1$ and $K_L,K_R$ are the caps. The unconditioned powers of area already impose the highest-point restriction.

Now induct in (3), comparing each cap probability with the triangle probability at the same order. By (1)–(2), at each common $(c,u)$ both areas dominate their triangle counterparts, proving the comparison term by term. For a nontriangle the strict interval in (1) makes this comparison strict when $m\ge2$. The triangle value is due to Bárány, Rote, Steiger and Zhang [2], as recorded in [1, (1.7) in the preprint]; alternatively, setting $h(c)=\sqrt{1-c}(1-\sqrt{1-c})$ and integrating $u$ gives the triangle recurrence
$$
 t_m=\left(\int_0^1 h(c)^{m-1}\,dc\right)
        \sum_{k+j=m-1}t_k t_j
     = \frac{2m!(m-1)!}{(2m)!}\sum_{k+j=m-1}t_k t_j.
$$
Substitution of the displayed formula for $t_m$ reduces to Vandermonde's identity
$\sum_{k=0}^{m-1}\binom{m}{k}\binom{m}{k+1}=\binom{2m}{m-1}$.

[1] J.-F. Marckert and L. Morin, *The Sylvester question in $\mathbb R^d$: convex sets with a flat floor*, Electron. J. Probab. **31** (2026), article 114. [Journal, p. 7](https://projecteuclid.org/journals/electronic-journal-of-probability/volume-31/issue-none/The-Sylvester-question-in-Rd--convex-sets-with-a/10.1214/26-EJP1563.pdf#page=7); [author preprint](https://arxiv.org/pdf/2411.08456v2), Definitions 1.1–1.3 and Conjecture 1.8. The authors already prove the two-point minimum and their Section 3 gives a recursive split by lowering a graph in the subprism setting. Here splitting by horizontal height works for arbitrary overhangs, and (1) compares the two cap areas at the same cumulative mass.

[2] I. Bárány, G. Rote, W. Steiger and C.-H. Zhang, *A central limit theorem for convex chains in the square*, Discrete Comput. Geom. **23** (2000), 35–50. [DOI](https://doi.org/10.1007/s004549910003).

## Part II: A five-vertex counterexample to the printed flat-floor upper bound

**Claim.** There is a compact convex planar set \(K\) of area one whose intersection with \(y=0\) is exactly \([0,1]\times\{0\}\), with \(K\subset\{y\geq 0\}\), for which
\[
 Q_K(3)\ \geq\ \frac{1644157209101}{7881787089701}
 \ >\ \frac{1043}{5000}\ >\ \frac5{36}.
\]
Here \(Q_K(m)\) is the probability that all \(m\) independent uniform sample points lie on the boundary of their convex hull with the floor adjoined. Thus the upper inequality in Marckert–Morin's Conjecture 1.8 fails at \(m=3\) on the class written in that conjecture.

### The printed statement

The journal version [1], §1.1, PDF p. 7, states \(t_n\leq Q_K(n)\leq q_n\) for every \(n\geq 3\) and \(K\in\operatorname{CCSF}([0,1])\). Its Definitions 1.1–1.3 distinguish this class of unit-area sets with the specified floor from the narrower class \(\operatorname{SubPrism}([0,1])\): the latter may not extend past the floor's horizontal endpoints. The same quantifier appears in author preprint v2 [2], §1.1, PDF p. 5. The square value is \(q_3=\binom{6}{3}/(3!4!)=5/36\) in the journal's Proposition 3.4, equation (3.9). Theorem 1.5 gives the square upper bound for two random points only in the narrower subprism class; Theorem 1.7 already shows that the two-point supremum in the broader class is one. Our example concerns three random points, the first order in Conjecture 1.8.

### An elementary three-point lower estimate

Let \(S=[0,1]^2\). Take a compact convex \(P\subset S\) of positive area \(A\) with floor \(F_e=[0,e]\times\{0\}\), where \(0<e\leq 1\). Use the same definition of \(Q_P\) with this floor before normalization. Let \(U,V\) be independent uniform points of \(P\), and let \(|\cdot|\) denote area. Conditional on the other two sample points, any designated third point hits their hull with \(F_e\) with probability equal to the area of that hull divided by \(A\). Failure of the three-point event requires at least one such hit: a point outside the hull of all the others and the floor is a vertex of the full hull. Consequently a union bound gives
\[
  Q_P(3)\ \geq\ 1-\frac3A\,\mathbb E|\operatorname{conv}(F_e,U,V)|.
\]
No disjointness of the three hit events is needed.

Put \(C=\operatorname{conv}(0,U,V)\). The hull \(\operatorname{conv}(F_e,U,V)\) is contained in \(C+([0,e]\times\{0\})\), since the latter is convex and contains all the generators. Every nonempty horizontal slice of \(C\) lengthens by exactly \(e\) under this sum, and the vertical projection has length at most one. Thus
\[
 |\operatorname{conv}(F_e,U,V)|\leq |C|+e.
\]
Writing \(U=(X,Y)\) and \(V=(X',Y')\), all coordinates are nonnegative, so
\[
 \mathbb E|C|
   =\tfrac12\mathbb E|XY'-X'Y|
   \leq \mathbb E X\,\mathbb E Y
   \leq \frac1{4A^2}.
\]
For the last inequality, each coordinate integral over \(P\) is at most its integral \(1/2\) over \(S\), and the probability density on \(P\) is \(1/A\). It follows that
\[
 Q_P(3)\ \geq\ 1-\frac3A\left(e+\frac1{4A^2}\right).                 \tag{1}
\]

### The explicit normalized counterexample

Take \(e=1/100\) and
\[
 P=\operatorname{conv}\{(0,0),(e,0),(1,e),(1,1),(0,1)\}.
\]
Exactly a right triangle with legs \(e\) and \(1-e\) has been removed from \(S\), up to its boundary. Thus \(A=1-e(1-e)/2=19901/20000\). The linear map \(T(x,y)=(x/e,ey/A)\) sends the floor onto \([0,1]\times\{0\}\), multiplies area by \(1/A\), and preserves the event and uniform sampling. Hence \(K=T(P)\) lies in \(\operatorname{CCSF}([0,1])\) and \(Q_K(3)=Q_P(3)\). The lower bound in (1) is exactly \(1644157209101/7881787089701\). This is a bound, not a claimed exact probability. Its gap over \(5/36\) is \(19780724079131/283744335229236>0\). The same construction also works for every \(0<e\leq 1/100\), since \(A\geq 19901/20000\) and the loss in (1) cannot increase when \(A\) increases or \(e\) decreases.

The top edge of \(P\) is parallel to its floor and has length \(1\), whereas the floor has length \(e\). This ratio is preserved by every invertible affine map. A subprism cannot contain a floor-parallel segment longer than its floor. Thus the example is outside the subprism class even after affine changes taking the designated floor to a floor. The counterexample does not address an upper inequality restricted to subprisms. The lower half is proved in Part I. Neither result settles the unanchored Sylvester problem.

### References

1. J.-F. Marckert and L. Morin, *The Sylvester question in \(\mathbb R^d\): convex sets with a flat floor*, Electron. J. Probab. **31** (2026), article 114, 1–27, DOI [10.1214/26-EJP1563](https://doi.org/10.1214/26-EJP1563). [Journal PDF, p. 7](https://projecteuclid.org/journals/electronic-journal-of-probability/volume-31/issue-none/The-Sylvester-question-in-Rd--convex-sets-with-a/10.1214/26-EJP1563.pdf#page=7).
2. The same authors, [arXiv:2411.08456v2, PDF p. 5](https://arxiv.org/pdf/2411.08456v2#page=5), revised 31 August 2026.

