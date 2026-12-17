# The Sharp Frobenius Radius for Absolute Separability under Positive Perturbations

Felix Dongting Fei · December 17, 2026

[PDF](absolute-separability.pdf) · [LaTeX](absolute-separability.tex) · [Cite](citation.bib)

[Mergen’s formulation](https://www.gokhanmergen.com/agentic-information-theory/problems/absolute-separability-vs-appt.html) identifies a sharp Frobenius radius for positive perturbations of the identity as a consequence of a stronger proposed witness inequality. We prove the radius and classify equality directly for every finite bipartite dimension.

All arguments are analytic. Write \(\|\cdot\|_F\) for the Hilbert–Schmidt norm, \(\|\cdot\|_1\) for the trace norm, and use unnormalized traces throughout.

## 1. Result

On \(\mathbb C^m\otimes\mathbb C^n\), \(2\le m\le n<\infty\), let \(W=W^*\) be block-positive: its quadratic form is nonnegative on every product vector. Denote the positive and negative parts by \(W_+\) and \(W_-\), both positive semidefinite. Then
\[
                  \boxed{\ \|W_-\|_F^2\le\frac{m-1}{2m}(\operatorname{Tr}W)^2.\ }       \tag{1}
\]
Apart from zero, equality holds exactly for positive multiples of the partial transpose of a maximally entangled rank-one projector of Schmidt rank \(m\).

Equivalently, the largest \(r\) such that \(I+X\) is absolutely separable for **every** positive semidefinite \(X\) with \(\|X\|_F\le r\) is
\[
                                   r_m=\sqrt{\frac{2m}{m-1}}.                         \tag{2}
\]
There is no rank restriction on \(X\). This is also the largest positive-perturbation radius for absolute PPT. At \(\|X\|_F=r_m\), contact with the boundary of the ordinary separable cone occurs exactly when \(X\) is \(2/(m-1)\) times the projector onto the antisymmetric subspace of an \(m\times m\) block, up to local unitaries. Thus the **absolute** separability cone has just its global unitary orbit as contact on this positive sphere.

Here absolute means that every global unitary conjugate has the stated property. This is not a ball allowing signed errors, not the largest purity of an absolutely separable density matrix, and not the all-spectrum APPT conjecture. In spectral terms it gives, for \(\beta=\lambda_{\min}>0\), the sufficient condition \(\sum_i(\lambda_i-\beta)^2\le 2m\beta^2/(m-1)\). It does not assert that each individual direction is sharp.

The main mechanism is a marginal-product lower bound for block-positive operators coupled to a two-dimensional compression of every off-diagonal block. The former is already enough in square dimension with a short entropy argument, but by itself loses the required smaller-dimension constant for rectangles. The compression controls this loss, uniformly in the larger dimension.

## 2. Preliminaries and a marginal-product lower bound

In any orthonormal basis of the first factor write \(W=(W_{ij})\), \(p_i=\operatorname{Tr}W_{ii}\). We use the elementary estimate
\[
               W_{ii}\succeq0,\qquad \|W_{ij}\|_1\le\sqrt{p_i p_j}.                    \tag{3}
\]
In any orthonormal basis of the other factor, each diagonal entry of \(W_{ij}\) has absolute value at most the geometric mean of the corresponding diagonal entries of \(W_{ii},W_{jj}\), by product positivity. Sum and use Cauchy–Schwarz in a basis diagonalizing a trace-norm dual unitary. This proves (3), also after arbitrary local compression. In particular trace zero forces zero; assume trace one from now on. Also \(\|W\|_F^2\le1\) by summing squared block norms.

Write \(\sigma=\operatorname{Tr}_B W,\ \tau=\operatorname{Tr}_A W\); both are states. We claim
\[
          W+\sigma\otimes I\succeq0,\qquad
          W+D\succeq0,\qquad D=\sqrt{\sigma}\otimes\sqrt{\tau}.                        \tag{4}
\]
For the first, given \(v\) with coefficient matrix \(V\), average product projectors of \(Vg\otimes\bar g\) with \(g\) a standard circular complex Gaussian column. By the fourth moment this gives \(|v\rangle\langle v|+VV^*\otimes I\), which paired with \(W\) gives the assertion.

For the second we first prove a covariance bound:
\[
 |\operatorname{Tr}W(X\otimes Y)|
    \le \|\sigma^{1/4}X\sigma^{1/4}\|_F\,
        \|\tau^{1/4}Y\tau^{1/4}\|_F .                                                 \tag{5}
\]
By (3) in marginal eigenbases \(W\) is supported on the tensor product of the two supports. Restrict there throughout the proof of (5) and of the second assertion of (4). The positive map \(\Phi(X)=\operatorname{Tr}_A[W(X\otimes I)]\) satisfies \(\Phi(I)=\tau,\ \operatorname{Tr}\Phi(X)=\operatorname{Tr}\sigma X\). Hence \(\Psi(X)=\tau^{-1/2}\Phi(X)\tau^{-1/2}\) is positive unital, and \(\operatorname{Tr}\tau\Psi(X)=\operatorname{Tr}\sigma X\).

Use the standard weighted positive-map interpolation argument on
\[
       T_z(X)=\tau^{z/2}\Psi(\sigma^{-z/2}X\sigma^{-z/2})\tau^{z/2}.
\]
On \(\Re z=0\) this is contractive in operator norm, since a positive unital map contracts that norm: on unitaries its value is a compression of the diagonal spectral representation by the isometry whose entries are square roots of the images of the spectral projections, and every contraction is an average of two unitaries. On \(\Re z=1\) it is trace-norm contractive since \(T_1\) is positive trace preserving, by duality with its positive unital adjoint. Imaginary powers just multiply on both sides by unitaries. Thus \(T_{1/2}\) is Frobenius contractive. Explicitly, for Frobenius-unit \(U|C|,V|B|\) in polar form apply three-lines to \(\operatorname{Tr}|B|^{2(1-z)} V^* T_z(U|C|^{2z})\), taking powers to be zero on kernels. The scalar function has boundary modulus at most one and is bounded on the strip. This gives the required midpoint bound and then (5) by pairing with \(\tau^{1/4}Y\tau^{1/4}\).

Take a Schmidt representation \((\sigma^{1/4}\otimes\tau^{1/4})v=\sum_i d_i a_i\otimes b_i\) with \(d_i\ge0\). Average product projectors of
\[
 \left(\sum_i\sqrt{d_i}g_i\sigma^{-1/4}a_i\right)\otimes
 \left(\sum_i\sqrt{d_i}\bar g_i\tau^{-1/4}b_i\right).
\]
The average is \(|v\rangle\langle v|+X\otimes Y\), where \(\sigma^{1/4}X\sigma^{1/4}=\sum d_i|a_i\rangle\langle a_i|\) and similarly for \(Y\) on \(b_i\). By (5) the product term costs at most \(\sum d_i^2=\langle v,Dv\rangle\). This completes (4).

Define
\[
 s^2=\|W_-\|_F^2,\quad d=1-\|W\|_F^2,\quad u=\operatorname{Tr}DW,
 \quad R=\operatorname{Tr}\sigma^2,\quad T=\operatorname{Tr}\tau^2.
\]
Pair (4) with \(W_-\). Since \(2W_-=|W|-W\) and \(\|D\|_F=1\),
\[
 2s^2\le \operatorname{Tr}D|W|-u\le\sqrt{1-d}-u\le 1-d/2-u.                            \tag{6}
\]
For example in square dimension \(n=m\), \(u\ge1/m\) already: in the joint marginal eigenbasis the diagonal entries of \(W\) are probabilities with marginals \(p_i,q_j\), and \(u\) is the expectation of \(\sqrt{p_iq_j}\). Jensen applied to the logarithm gives \(\log u\ge-\tfrac12(H(p)+H(q))\ge-\log m\), omitting zero probabilities. We will not need this special case.

## 3. A one-sided estimate

Use an eigenbasis of \(\sigma\), so its eigenvalues are \(p_i\). From (4), with a unitary sign of \(W\) (arbitrary sign on its kernel) whose blocks are contractions, we have
\[
 \begin{split}
 2s^2 &\le \operatorname{Tr}(\sigma\otimes I)|W|-R
   \le \sum_i p_i\sum_j\|W_{ij}\|_1-R\\
 &\le \left(\sum_i p_i^{3/2}\right)\left(\sum_i\sqrt{p_i}\right)-R.
 \end{split}
\]
The product of sums minus one equals
\[
 \sum_{i<j}\sqrt{p_i p_j}(\sqrt{p_i}-\sqrt{p_j})^2
 \le \tfrac14\sum_{i<j}(p_i-p_j)^2=\tfrac m4(R-1/m).
\]
The inequality is strict unless all \(p_i\) are equal. This proves (1) when \(m\le4\), and equality there requires \(\sigma=I/m\) and \(\|W\|_1=m\).

## 4. Conditional purity deficits

We now give estimates that will cover **all** \(m\ge5\) at once. Write \(W_{ii}=p_i\rho_i\), with \(\rho_i\) a state (chosen arbitrarily on zero rows), and \(r_i=\operatorname{Tr}\rho_i^2\). Put
\[
 L=\sum p_i^2(1-r_i),\qquad S=\sum p_i(1-r_i),\qquad
 t_i=[1-\sqrt{2r_i}]_+,\qquad B=\sum p_i(1-p_i)t_i.
\]
The diagonal blocks alone give \(d\ge L\) by (3). Moreover
\[
 u=\sum_i\sqrt{p_i}\operatorname{Tr}\sqrt{\tau}\,W_{ii}
       \ \ge\ \sum_i p_i^2\operatorname{Tr}\rho_i^{3/2}
       \ \ge\ \sum_i p_i^2 r_i^{3/4}=:R-Z.                                           \tag{7}
\]
Indeed \(\tau\succeq W_{ii}\), the square root is operator monotone, and the \(\ell^{3/2}\) norm of the eigenvalues of a state dominates their \(\ell^2\) norm. Swapping the two factors in the same estimate and using \(r^{3/4}\ge r\) on \([0,1]\) gives
\[
                                     T-u\le d.                                        \tag{8}
\]

The two key estimates are
\[
                 d\ge \tfrac23(S+R-T)-\tfrac13 L,\qquad d\ge L+B.                     \tag{9}
\]
To prove them fix \(i\ne j\) with \(p_i p_j>0\). Let \(A=W_{ij}/\sqrt{p_i p_j}\), \(\mu=\|A\|_\mathrm{op}\), \(h_{ij}=\operatorname{Tr}\rho_i\rho_j\). Take \(\Pi\) to project onto the span of a left and corresponding right singular vector for \(\mu\); \(\operatorname{rank}\Pi\le2\). Applying (3) on this compression,
\[
 \mu\le\|\Pi A\Pi\|_1
      \le\sqrt{(\operatorname{Tr}\Pi\rho_i)(\operatorname{Tr}\Pi\rho_j)}
      \le\frac12\operatorname{Tr}\Pi(\rho_i+\rho_j)
      \le\sqrt{(r_i+r_j+2h_{ij})/2}.
\]
By (3) also \(\|A\|_1\le1\), so \(\|A\|_F^2\le\min(\mu,\mu^2+(1-\mu)^2)\). The first bound for \(\mu\le1/2\) and the second above it give
\[
 1-\|A\|_F^2\ge\tfrac23(1-\mu^2)\ge\tfrac13(2-r_i-r_j-2h_{ij}).
\]
Multiply by \(p_i p_j\), sum over ordered distinct pairs and add \(L\); the sum of \(p_i p_j h_{ij}\) over those pairs is \(T-R+L\). This proves the first estimate in (9). For the second, \(\operatorname{Tr}\Pi\rho_i\le\min(1,\sqrt{2r_i})=1-t_i\), hence \(\|A\|_F^2\le\mu\le 1-(t_i+t_j)/2\). Summing in the same manner proves (9).

## 5. Closing the rectangular estimate

Write \(v=1/m,\ V=R-v,\ \delta=v-u\). We prove \(d\ge2\delta\) for \(m\ge5\). If not, (7)–(8) give \(Z\ge V+\delta\) and \(R-T>V-\delta\). Consequently (9) implies
\[
                  4\delta>S+V-L/2,\qquad 2\delta>L+B .
\]
Add \(5/4\) times the second to the first. Then
\[
                         (13/2) Z>(15/2)V+S+(3/4)L+(5/4)B .
\]
Equivalently, putting \(K=15/2,\ t(r)=[1-\sqrt{2r}]_+\) and
\[
 b(r)=1-r+(5/4)t(r),\qquad
 f(r)=7/4-(3/4)r-(5/4)t(r)+(13/2) r^{3/4},
\]
we have
\[
                         \sum_i [b(r_i)p_i+f(r_i)p_i^2]<K/m .                         \tag{10}
\]

For every \(0\le r\le1\),
\[
                              f(r)\ge (5/6)(3-b(r))^2.                               \tag{11}
\]
Here is an elementary check. Set \(x=r^{1/4}\). For \(x\ge2^{-1/4}\), 96 times the difference in (11) factors as
\[
 8(1-x)\{10(x^7+x^6+x^5+x^4)+59x^3-19(x^2+x+1)\}.
\]
The braces are positive at \(0.84\) and increase after division by \(x^3\). For \(0\le x\le2^{-1/4}<0.841\), the same difference times 96 is
\[
 3-30\sqrt2 x^2+624x^3-442x^4-200\sqrt2 x^6-80x^8
       \ \ge\ 3+x^2[g(x)-42.45],
 \qquad g(x)=x(624-442x-283x^3-80x^5).
\]
The polynomial \(g\) is concave and is nonnegative on \([0,0.25]\), where \(3-42.45x^2>0\). On \([0.25,0.841]\) both endpoint values exceed 42, which suffices. All terminating decimals here are rational bounds.

Since \(0\le b(r)\le9/4\), (11) gives \(5b(r)+2\sqrt{K f(r)}\ge2K\). Hence \(mb(r)+2\sqrt{K f(r)}\ge2K\) for \(m\ge5\). Completing a square yields, for every \(p\ge0\),
\[
                        b(r)p+f(r)p^2\ge (2K/m)p-K/m^2 .
\]
Summing over the \(m\) rows, including zero rows, contradicts (10). This proves \(d\ge2\delta\); (6) now proves (1). Equality for \(m\ge5\) requires \(d=0\), since \(\sqrt{1-d}<1-d/2\) for \(d>0\).

## 6. Equality

We detail the reductions so the result does not require any unpublished equality theorem.

For \(m\le4\), §3 requires \(\sigma=I/m\), \(\|W\|_1=m\). In the convention \(J(\Phi)=\sum E_{ij}\otimes\Phi(E_{ij})\), the matrix \(mW\) is the Choi matrix of a positive trace-preserving map. Its induced trace norm is one by the duality argument in §2, and the completely bounded trace norm is \(m\): a normalized maximally entangled input gives \(W\), while an arbitrary amplified rank-one dyad between unit vectors expands by Schmidt decompositions into terms with sum of absolute coefficients at most \(m\), each of trace norm at most one after applying the map. Extend by singular-value decomposition. By [Puzzuoli, Corollary 8 and Theorem 3](https://arxiv.org/pdf/1710.03281v2), the map is transpose followed by a reversible channel \(X\mapsto U(X\otimes\omega)U^*\), with \(U\) an isometry and \(\omega\) a state. Therefore \(W\) is, up to the output isometry, the tensor product of the normalized flip \(F_m/m\) and \(\omega\), where \(F_m(a\otimes b)=b\otimes a\). Its squared negative-part Frobenius norm is \((m-1)\operatorname{Tr}\omega^2/(2m)\); equality forces \(\omega\) pure.

For \(m\ge5\), \(d=0\) means equality termwise in \(\|W_{ij}\|_F\le\|W_{ij}\|_1\le\sqrt{p_i p_j}\) in the marginal eigenbasis. Each positive row has \(W_{ii}=p_i|u_i\rangle\langle u_i|\), and each off-diagonal block between positive rows is rank one. If it is \(\sqrt{p_i p_j}|a\rangle\langle b|\) with unit \(a,b\), product positivity implies
\[
              |\langle y,a\rangle\langle b,y\rangle|
                   \le|\langle y,u_i\rangle\langle u_j,y\rangle|
\]
for every \(y\). On \(u_i^\perp\) and on \(u_j^\perp\) the left side vanishes identically. A vector space over \(\mathbb C\) is not a union of two proper linear subspaces, so each of \(u_i,u_j\) is parallel to \(a\) or \(b\). If \(u_i,u_j\) are parallel, taking \(y\) near their orthogonal complement forces both \(a,b\) parallel to them (the right side vanishes quadratically), contrary to \(\operatorname{Tr}W_{ij}=0\). Thus \(a,b\) have the two indicated directions in some order, and \(u_i\perp u_j\).

All pairs have one common orientation, with phases absorbed into the \(u_i\). Indeed for \(y\) with \(\langle y,u_i\rangle=e^{i\theta_i}\) on the positive rows, the conditional positive matrix after dividing row and column by \(\sqrt{p_i}\) has diagonal one and off-diagonal entries of modulus one, so has rank one. At phases zero this makes the constant phases a diagonal coboundary. Around any triangle the phase-dependent product must always equal one, forcing the three orientation signs in \(e^{\pm i(\theta_i-\theta_j)}\) to agree. For at most two rows the conclusion is immediate. Thus \(W\) is a pure projector with Schmidt weights \(p_i\) or its partial transpose, up to local unitaries. Only the second can give equality in (1); its squared negative norm is \(\sum_{i<j}p_i p_j=(1-R)/2\), forcing all \(p_i=1/m\). Conversely the normalized flip on an \(m\times m\) block attains (1).

## 7. Radius, contacts and scope of the claim

The closed separable cone is dual to block positivity (its trace-one section is a convex hull of a compact set). Thus (1) implies (2) by
\[
                  \operatorname{Tr}W(I+X)\ge1-\|W_-\|_F\|X\|_F
\]
for all trace-one block-positive \(W\). The hypothesis on \(X\) is invariant under every global unitary, so the conclusion is absolute. Equality for some witness forces the classified \(W\) and \(X\) a positive multiple of \(W_-\). Conversely \(X=2P_\mathrm{anti}/(m-1)\) on the indicated block has norm \(r_m\) and vanishing pairing with that flip after adding the identity. Enlarging this \(X\) by any factor \(>1\) gives a non-PPT example since the flip witness is a partial transpose of a positive operator. Finally the minimum pairing over trace-one block-positive witnesses and global unitaries is attained by compactness, using (3). Strict positivity of the minimum is the interior condition, giving precisely the absolute contact orbit asserted above.

**Comparison.** The APPT benchmark already follows from [Hildebrand, Lemma 1 and Corollary 1](https://arxiv.org/pdf/quant-ph/0502170): a pure partial transpose has negative magnitudes \(s_i s_j\) for \(i<j\), with Schmidt coefficients \(s_i\), so their squared sum is \((1-\sum s_i^4)/2\le(m-1)/(2m)\). [Gurvits–Barnum, Theorem 4 and the following discussion](https://arxiv.org/pdf/quant-ph/0204159) give the sharp square-system projector threshold on the same spectral ray as the antisymmetric example, rank \(m(m-1)/2\), coefficient \(2/(m-1)\), and its contact after rescaling with their **signed** separable ball. Their positive-map norm technique and that ray are prior; the signed ball is different from (2). The interpolation in §2 is the standard method of Beigi and [Müller-Hermes–Reeb, proof of Theorem 2, in particular (7)](https://arxiv.org/pdf/1512.06117); the Gaussian pairing after the weighted Schmidt change is how we use it. [Song–Chen, Lemma 8 and Theorems 10–11](https://arxiv.org/pdf/2508.11308) discuss full Frobenius and negativity bounds and decomposable equality cases. [Mergen, Agentic Information Theory, Claim 1 and Claim 6(c)](https://www.gokhanmergen.com/agentic-information-theory/problems/absolute-separability-vs-appt.html) gives the elementary block estimate and **already formulates the targeted radius and negative-part bound as consequences** of the conjectural stronger inequality \(\|W_-\|_F^2\le (m-1)\|W_+\|_F^2/(m+1)\). We prove these trace-normalized consequences directly, **not** that stronger ratio. [Kocupyr, Theorems 3.2–3.4 and 5.1](https://hexagonmath.org/pdf/2612.02322v1) reports APPT purity and PPT ratio extensions, a boundary criterion and two-qutrit results; [Trần, Theorem C](https://arxiv.org/pdf/2611.01492v1) is a linear head-tail condition. These are different from a sharp all-direction positive Frobenius radius. The \(2\times n\) absolute-separability implication already follows from [Johnston's APPT equivalence, Theorem 1](https://arxiv.org/pdf/1309.2006) there. The intended contribution is the uniform theorem and the contact classification, not the endpoint examples, the general norm-saturation machinery, or an absolute-priority assertion.
