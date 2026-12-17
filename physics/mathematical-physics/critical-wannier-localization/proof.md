# Critical Wannier localization at full density and sparse topological obstructions

**Felix Dongting Fei**  
December 17, 2026

**Abstract.** Exponential localization and localization at the volume-critical moment detect different topology even at uniformly full centre density. For exponentially local projections with uniformly positive lower occupation, an exponential orthonormal basis of the original occupied space exists exactly when the uniform Roe class lies in the diagonal subgroup. At the critical moment, with uniform control of column tails, the criterion can instead discard topological charge supported at zero uniform density. The discarded class can be realized by a sparse subprojection of the original projection, without adding occupied bands. In dimension three the resulting test is whether deleting a zero-density set of sites makes the position-probe spectral-flow height bounded in oscillation on every remaining connected component. For stacks this reduces to sparse deletion of levels. Two explicit stacks have identical vanishing directional mean Hall markers but different cubic localization. A separate construction gives uniformly integrable quadratic tails for the obstructed stack at exactly one centre per site. The results apply both to finite-fibre lattices and, by an exact isometry of occupied spaces, to exponentially decaying continuum kernels.

## 1. Setting and results

Let \(P\) be a complex orthogonal projection on \(\ell^2(\mathbb Z^d;\mathbb C^m)\), \(m<\infty\), with \(\|P_{xy}\|\le C e^{-a|x-y|}\) for \(a>0\); alternatively let \(P\) act on \(L^2(\mathbb R^d)\) with jointly continuous kernel obeying the corresponding pointwise estimate. The distance can be Euclidean or the sup norm. Write \(\nu_P(Q)=\operatorname{Tr}(\chi_QP\chi_Q)\) and assume
\[
 \rho_*(P):=\liminf_{L\to\infty}\inf_b L^{-d}\nu_P(Q_L(b))>0,
 \qquad Q_L(b)=b+[0,L)^d .
 \tag{1}
\]
A list \(Z=(z_i)\) of reference centres is **uniformly full for \(P\)** if
\[
 \lim_{L\to\infty}\sup_b L^{-d}\big|\#(Z\cap Q_L(b))-\nu_P(Q_L(b))\big|=0 .
 \tag{2}
\]
The count includes multiplicities; the difference in (2), not either summand separately, must have the indicated uniform limit. In the lattice proofs one may use integer \(b,L\) and then allow real cubes; the boundary layers have order \(L^{d-1}\) and counts of centres in unit cubes are uniformly bounded by (2). Centres are free in all existence statements except where the construction explicitly places them. No translation relations, frames or added occupied bands are assumed.

Let \(A=C_u^*(\mathbb Z^d)\), \(D=\ell^\infty(\mathbb Z^d)\), and \(E:A\to D\) be the diagonal expectation. For a translation-invariant mean \(\mu\) let \(\tau_\mu=\mu E\). Use unnormalized matrix trace when a finite fibre is present. Put
\[
 \begin{split}
 J&=\{a\in A:\tau_\mu(a^*a)=0\text{ for every invariant mean }\mu\},\\
 o(P)&=[P]\bmod \operatorname{im}K_0(D),\\
 o_{\mathrm{bulk}}(P)&=[P]\bmod
       \big(\operatorname{im}K_0(D)+\operatorname{im}K_0(J)\big).
 \end{split}
 \tag{3}
\]
Write \(\mathcal O_d=K_0(A)/\operatorname{im}K_0(D)\). Both classes in (3) live in the indicated quotients of \(K_0(A)\); for the continuum they use the finite-cell reduction in §2.2. No exhaustiveness assertion about the traces \(\tau_\mu\) is needed. In (3) “bulk” means removal of the ideal of zero *uniform* density, not evaluation of volume-averaged Hall markers. We say a set \(S\subset\mathbb Z^d\) has zero uniform upper density if \(\sup_b L^{-d}\#(S\cap Q_L(b))\to0\), and likewise for an exponentially local projection using \(\nu\) instead of \(\#\).

Let \(w\ge1\) be finite, nondecreasing and doubling at infinity, \(v(r)=\max\{w(r),1+r^d\}\), and \(I_v=\int_1^\infty r^{d-1}/v(r)\,dr\). Define
\[
 \begin{split}
 M_w&=\sup_i\int w(|x-z_i|)\|\psi_i(x)\|^2\,dx,\\
 \mathsf L_s&:\quad R^s\sup_i\|\mathbf1_{|x-z_i|>R}\psi_i\|^2\longrightarrow0,\\
 \mathsf U_s&:\quad \sup_i\int_{|x-z_i|>R}|x-z_i|^s\|\psi_i(x)\|^2\,dx\longrightarrow0 .
 \end{split}
 \tag{4}
\]
The physical integrals are sums on the lattice. Exponential localization is a uniform column moment for a positive exponential weight. The volume-critical spatial moment in this paper is \(s=d\). A bare uniform moment of order \(d\) does not by itself assert either tail condition. In particular in \(d=3\), \(\mathsf U_2\) and \(\mathsf U_3\) are distinct conditions. A Riesz basis means complete with a uniform strictly positive synthesis lower bound and a finite upper bound.

**Theorem A (exponential and full-density localization).** Under (1), a complete exponential orthonormal basis of the original range exists exactly when \(o(P)=0\). The necessity does not require (1), and any such basis has (2).

For each of the weights above and under (1), the following are equivalent:
1. There is a complete Riesz basis on a list satisfying (2), with \(M_w<\infty\) and \(\mathsf L_d\).
2. There is a complete orthonormal basis on a list satisfying (2), with \(M_w<\infty\) and \(\mathsf U_d\).
3. If \(I_v<\infty\), then \(o(P)=0\); if \(I_v=\infty\), then \(o_{\mathrm{bulk}}(P)=0\).

Under (1) and independently of the weight, \(o_{\mathrm{bulk}}(P)=0\) is equivalent to each of the following:
- An exponentially local projection \(q\), possibly in a different finite fibre or in a separate finite-cell representation, has zero uniform upper density and \(o(q)=o(P)\).
- There is such a representative inside \(P\): \(q\le P\) with zero uniform upper density, and \(P-q\) has a complete exponential orthonormal basis.
- \(P\) has an exponential orthonormal **system** (not necessarily complete) on a list satisfying (2).

The second bullet is a statement about the original occupied space; it does not add an occupied band. An empty ambient fibre can be used when comparing lattice classes. The series divergence in the proof completes the system without changing its chosen labels. It does not give a sufficient condition for an arbitrary prescribed full-density list.

**Theorem B (sparse cuts and layer charge in dimension three).** Let \(h_P:\mathbb Z^3\to\mathbb Z\) be the height of the translated position probe, defined in §6 by (H.1), (H.7) and (H.10), modulo bounded integer functions; for continuum \(P\) use the lattice representation in §2.2. This representative gives the same height class modulo bounded integer functions for each choice of the finite-cell reduction, by the equivalence in §2.2 and the isomorphism in §6.2. Then \(o_{\mathrm{bulk}}(P)=0\) if and only if some set \(S\subset\mathbb Z^3\) of zero uniform upper density has the following property: the oscillations \(\sup_{x,y\in C}|h_P(x)-h_P(y)|\) are bounded by a common constant on all nearest-neighbour connected components \(C\) of \(\mathbb Z^3\setminus S\).

If \(P\) is a direct sum of uniformly exponential planar lattice projections \(p_n\) over layer levels \(n\in\mathbb Z\), with their planar flux indices \(\kappa_n=-\operatorname{ind}(p_n U p_n|_{\operatorname{Ran}p_n})\), where \(U(x)=(x_1-a_1+i(x_2-a_2))/|x-a|\) and \(a=(1/2,1/2)\), let \(H(0)=0,\ H(n)-H(n-1)=\kappa_n\) for \(n\in\mathbb Z\). Then the same criterion is equivalent to **deletion of a set of levels** \(B\subset\mathbb Z\) of zero uniform upper density so that \(H\) has uniformly bounded oscillation on every remaining interval of adjacent levels. Equivalently, there is \(C_0<\infty\) such that
\[
 \lim_{L\to\infty}L^{-1}\sup_{|I|=L} {\cal N}_{C_0}(I)=0,
 \tag{5}
\]
where \(I\) ranges over intervals of integers and \({\cal N}_{C_0}(I)\) is the maximum number of mutually disjoint subintervals of \(I\) on each of which \(H\) has oscillation \(>C_0\). Unlike the basis statements, these algebraic tests for \(o_{\mathrm{bulk}}=0\) alone do not need (1). Exponential localization under (1) is instead equivalent to bounded oscillation of \(h_P\) without removing sites. Equivalently, all the accumulated slab charges must be bounded, uniformly over the slab endpoints.

**Theorem C (quadratic moments for Chern stacks).** Take any three analytic periodic planar rank-one projections \(h_+,h_-,h_0\) of Chern charge \(+1,-1,0\) in a common finite fibre. Let \(p_n=h_{c_n}\) for arbitrary \(c_n\in\{+1,-1,0\}\), and \(P=\bigoplus_n p_n\). Set
\[
 \beta_k=2^{-k}\sup_{j\in\mathbb Z}
       \left|\sum_{n=j}^{j+2^k-1}c_n\right|.
 \tag{6}
\]
If \(\sum_{k\ge0}\beta_k<\infty\), \(P\) has a complete orthonormal basis with exactly one centre at each \(\mathbb Z^3\) site and with \(\mathsf U_2\). The basis can be chosen translation-covariant in the two planar directions; the construction does not give a three-dimensional Bloch basis. This is a sufficient Dini condition on the uniform charge discrepancy, not a necessary condition or a classification for arbitrary three-dimensional \(P\). There are stacks in this class for which the sparse-cut condition in Theorem B fails; in particular the cubic and quadratic statements at full density cannot be identified.

### What the comparison uses

Sections 2 and 3 give the local isometries, uniform trace counts and cancellation needed for the exponential theorem, in the original range. Section 4 starts with the columns of a putative basis. A truncation may lose states even when every column is nearly unchanged, so completeness requires a separate argument. Section 5 connects the two alternatives to the coarse class modulo the zero-density ideal. In §6 the suspension construction gives an explicit probe of the resulting topological class and turns it into a geometric test. Section 7 proves the quadratic construction for the layer class. The exact tests in §8 have the same directional mean Hall data and the same diagonal trace, but not the same critical tails. No theorem asserts that a bounded bare quadratic or cubic moment resolves the unrestricted three-dimensional problem.

## 2. Local equivalences and exact finite-cell reduction

### 2.1. Local equivalence and uniform counting

Throughout the lattice arguments write \(p=P\) for a lattice input, or \(p\) for the lattice representative constructed below in the continuum case. The lattice position operators multiply by the corresponding coordinates.

Write \(e\) for a diagonal projection in a finite matrix algebra over \(D\); it may have variable rank at the sites. By a sitewise change of orbital coordinates we can take it diagonal at every site. For exponentially local \(p\) the following are equivalent without the lower bound (1): an exponential Wannier basis of its range; a partial isometry in a finite rectangular matrix over \(A\) with final projection \(p\) and initial projection some such \(e\). To see the first implication, after rounding centres, choose one column per basis vector in an enlarged finite fibre. Bounded multiplicities follow since each vector has squared mass at least \(1/2\) in its fixed-radius lattice ball, and Bessel's inequality bounds the total mass of vectors with one rounded centre by the finite dimension of that ball. The resulting synthesis matrix has exponential entry bounds and the indicated initial and final projections, so in particular \(o(p)=0\). The Schur test makes its finite-band truncations converge in operator norm.

Conversely let \(V^*V=e,\,VV^*=p\) with \(V\) in the norm-closed rectangular Roe algebra. Approximate \(V\) in norm by a finite-propagation matrix \(T\) and put \(b=pTe\). Take the error so small that \(b^*b+(1-e)\) is invertible and \(bb^*\) is invertible on \(p\)'s range. Then
\[
\widetilde V=b\bigl(b^*b+(1-e)\bigr)^{-1/2}
\tag{E.1}
\]
is an exact equivalence of the same projections. It has exponential matrix decay. Here and below the following elementary functional-calculus argument suffices. A self-adjoint exponentially local \(H\) has \(\|e^{s\ell}He^{-s\ell}-H\|\le C_H s\) in Schur norm for every bounded 1-Lipschitz real \(\ell\) and small \(s\), since \(|e^{s(\ell(x)-\ell(y))}-1|\le s|x-y|e^{s|x-y|}\). A resolvent on a fixed compact contour at positive distance from the spectrum obeys a uniform bound after this conjugation by the norm perturbation estimate. Taking \(\ell\) to be the distance from one site capped at \(|x-y|\) gives exponential block bounds, and contour integration gives the same for an analytic function on a neighborhood of the spectrum. This proves the assertion for (E.1), and the columns on the diagonal support of \(e\) are the required basis. The truncation, projection and polar step has precedents; it is not the topological sufficiency argument.

We also use a count comparison valid for every finite matrix \(V\) in the Roe algebra. A fixed finite-propagation approximation \(T\) of \(V\) satisfies
\[
\left|\operatorname{Tr}\chi_Q (TT^*)\chi_Q-\operatorname{Tr}\chi_Q (T^*T)\chi_Q\right|
\le C_T L^{d-1}.
\tag{E.2}
\]
Here the two copies of \(\chi_Q\) act on the appropriate fibres, which may have different finite dimensions. Expand the traces in squared Hilbert–Schmidt norms of blocks. Terms with both indices inside cancel and every term left joins sites across the boundary within the propagation of \(T\); the sum at a boundary site is bounded by a fixed fibre dimension times \(\|T\|^2\). Replacing \(T\) by \(V\) costs at most \(C\|T-V\||Q|\) when \(\|T-V\|\le1\). For \(V\) therefore the difference in (E.2), divided by \(L^d\), tends to zero uniformly in the cube's translation. For exponential \(V\), directly summing the exponential bounds at distances from the boundary improves this to \(O_V(L^{d-1})\), using the sum of \((1+r)^d e^{-a' r}\) over \(r\ge0\). This argument works for rectangular matrices with one infinite fibre when each block has rank \(\le m\) from the other, fixed finite fibre and its Hilbert–Schmidt norm is at most \(\sqrt m\) times its operator norm.

### 2.2. The continuum bridge

Let \(B_n=n+[0,1)^d\), \(n\in\mathbb Z^d\), put \(\mathcal H_n=L^2(B_n)\), and write \(E_n\) for the cell projection. The blocks \(T_{nm}=E_nTE_m\) are viewed as operators \(\mathcal H_m\to\mathcal H_n\). By the kernel assumption in §1, each \(P_{nm}\) is Hilbert–Schmidt, and
\[
\|P_{nm}\|\le C_1 e^{-\mu|n-m|},\qquad C_1=C e^{\mu\sqrt d}.
\tag{C.1}
\]
Moreover \(P_{nn}=(PE_n)^*(PE_n)|_{\mathcal H_n}\) is positive with uniformly bounded trace:
\[
\operatorname{Tr}_{\mathcal H_n}P_{nn}
=\|PE_n\|_{\mathfrak S_2}^2
=\int_{B_n}dy\int_{\mathbb R^d}dx\,|P(x,y)|^2
\le C^2\int_{\mathbb R^d} e^{-2\mu |x|}\,dx=:C_2 .
\tag{C.2}
\]
No comparison of kernel oscillations from cell to cell is required.

Fix \(0<\eta<\mu\). For block operators we use the norm
\[
\|T\|_\eta=
\max\left\{\sup_n\sum_m e^{\eta |n-m|}\|T_{nm}\|,
              \sup_m\sum_n e^{\eta |n-m|}\|T_{nm}\|\right\}.
\tag{C.3}
\]
The finite-norm matrices form a unital involutive Banach algebra: weighted row and column sums of products are bounded by products of the respective suprema, using \(|n-m|\le|n-k|+|k-m|\). The matrix composition agrees with bounded operator composition by Schur's estimate and absolute convergence at each block. Completeness follows from convergence in each block for a Cauchy sequence and Fatou's inequality for each row and column. Its norm controls the ordinary operator norm, and taking adjoints exchanges the two suprema. Thus a normally convergent power series in (C.3) is also normally convergent as an operator on \(L^2\). In particular, (C.1) gives \(\|P\|_\eta<\infty\).

For \(0<\theta<1\), let \(Q_n\) be a projection whose range contains all eigenspaces of \(P_{nn}\) for eigenvalues \(>\theta\). By (C.2) they have total dimension at most \(C_2/\theta\). Enlarge each \(Q_n\) **only within its cell Hilbert space** to the same finite rank \(N=\max(1,\lceil C_2/\theta\rceil)\). This is possible because every \(\mathcal H_n\) is infinite-dimensional. \(I-Q_n\) is understood as the complementary projection in \(\mathcal H_n\). Then
\[
\|(I-Q_n)E_nP\|^2
=\|(I-Q_n)P_{nn}(I-Q_n)\|\le\theta .
\tag{C.4}
\]
Indeed, \((I-Q_n)\mathcal H_n\) is contained in the spectral subspace of \(P_{nn}\) for \([0,\theta]\); the arbitrary enlargement does not need to commute with \(P_{nn}\). The identity in (C.4) uses \(P^2=P\). For \(Q=\bigoplus_n Q_n\), (C.1) and (C.4) give
\[
\|((I-Q)P)_{nm}\|\le\min\{\sqrt\theta,C_1 e^{-\mu|n-m|}\}.
\tag{C.5}
\]
Both weighted sums in (C.3) are bounded by the same scalar sum on displacements. This sum tends to zero as \(\theta\downarrow0\), by domination by \(C_1 e^{-(\mu-\eta)|n-m|}\). In particular \(\|(I-Q)P\|_\eta\to0\), not merely a cellwise or strong limit.

Write \(B=P(I-Q)P\) and \(A=I-B=PQP+(I-P)\). For small enough \(\theta\), \(\|B\|_\eta<1/2\), by (C.5) and submultiplicativity. On \(L^2\), \(A\ge I/2\). In (C.3) we can form the binomial series
\[
A^{-1/2}=\sum_{k=0}^\infty 4^{-k}\binom{2k}{k}B^k .
\tag{C.6}
\]
The series converges absolutely in (C.3) and agrees with the positive inverse square root by spectral calculus. Indeed \(\|B\|_\eta<1/2\) controls each term by a geometric majorant, and the scalar binomial series represents \((1-z)^{-1/2}\) on the spectrum. Define
\[
V=QPA^{-1/2},\qquad \Pi=VV^* .
\tag{C.7}
\]
Since \(P\) commutes with \(A\) and \(PQP=PA\), \(V^*V=P\); hence \(\Pi\) is an orthogonal projection and \(\Pi\le Q\). Thus \(V\) restricts to an exact unitary from \(\operatorname{Ran}P\) onto \(\operatorname{Ran}\Pi\). The operators \(V,V^*,\Pi\) have finite norm (C.3). The same estimates give \(\|V-P\|_\eta\to0\), and then \(\|\Pi-P\|_\eta\to0\), as \(\theta\downarrow0\). For example \(V-P=(Q-I)P+QP(A^{-1/2}-I)\); use (C.5) and (C.6) on the two terms. No claim of attaining the same localization exponent for a final Wannier basis is needed.

Choose an orthonormal identification \(J_n:\mathbb C^N\to\operatorname{Ran}Q_n\) and write \(J=\bigoplus_n J_n\). This is an isometry from \(\ell^2(\mathbb Z^d)\otimes\mathbb C^N\) onto \(\operatorname{Ran}Q\). Set
\[
p=J^*\Pi J,\qquad T=V^*J .
\tag{C.8}
\]
Then \(p\) is an orthogonal projection in the **finite-orbital** lattice Hilbert space, and
\[
T^*T=p,\qquad TT^*=P .
\tag{C.9}
\]
Consequently this procedure neither adds states to the represented occupied subspace nor removes any. The operator norm of each block of \(p\) is at most \(\|\Pi\|_\eta e^{-\eta|n-m|}\). The only role of the arbitrary \(Q_n\) padding is to give a common ambient lattice fibre; their additional vectors are not declared occupied.

An exponential block map such as \(T\) or \(T^*\) conjugates boundedly by the square root of any common centred doubling weight: on cells \(n,m\) with centre \(z\), the ratio \(g(|n-z|)/g(|m-z|)\) is bounded by \(D_g\,g(|n-m|)\) for \(g\ge1\) nondecreasing doubling, with a fixed additional constant for cell diameters. This follows from \(g(r+s)\le D_g\max(g(r),g(s))\). The growth in \(|n-m|\) is polynomial, absorbed by exponential Schur sums. The same argument works for a sufficiently small exponential weight. To transfer \(\mathsf L_s\) or \(\mathsf U_s\), split the input at radius \(R/2\) from the same centre. The far part is controlled by the bounded map on the required norm, the near-to-far part by \(O(e^{-bR})\) in the relevant norm by Schur, with polynomial weights handled by decreasing \(b>0\). This holds for every fixed \(s>0\) and preserves the zero-liminf variant of \(\mathsf L_s\) by doubling the radii of an admissible subsequence. Rounding centres or shifting each to a fixed cell offset changes distances uniformly by a bounded amount. Therefore it preserves the stated weight and tail bounds, and changes the count in a cube by at most a boundary-order term when the unit counts are uniformly bounded.

More generally, if \(q\le p\) is an exponentially local subprojection, \(TqT^*\le P\) is block-exponential, and the two local traces differ by \(O(L^{d-1})\) uniformly in cubes. Indeed \(Tq\) is a partial isometry with initial projection \(q\) and final projection \(TqT^*\); the traces for unions of cells are sums of the squared Hilbert–Schmidt norms of its blocks, with respectively the input or output cells in the set. These sums differ only at crossings, whose number at each displacement is bounded by the surface-order estimate times a polynomial in the displacement. Bounded local trace handles partial cells. Jointly continuous pointwise exponential kernels for \(TqT^*\) follow by sandwiching it with \(P\): use the \(L^2\) kernel columns \(P(\cdot,x)\) on the two sides of the block-exponential operator and sum the exponentially bounded cell contributions. The kernel columns vary continuously in \(L^2\) by the original continuous kernel and dominated convergence locally. The same argument applies to complementary subprojections. Thus (1), (2), and zero uniformly averaged density transfer. Different choices of reduction in these unit cells are related by the exponential rectangular equivalence \(T_2^*T_1\), so they define the same \(K_0(A)\) class; zero-density representatives are transferred by the same trace comparison. To interpret a separate lattice representative as a continuum projection if desired, use the smooth compact cell orbitals of §8.3.

### 2.3. Counting labels

One may now work on the finite-fibre lattice. For fixed \(R\) an elementary block means the positions or labels in a cube of side \(R\). If a Riesz synthesis \(A_Z\) in \(\operatorname{Ran}P\) has squared lower and upper bounds \(\alpha,\beta>0\), respectively, and a common fixed-radius ball about each centre contains at least \(\alpha/2\) squared norm of its column, all unit-cube counts are uniformly bounded. Indeed \(A_Z A_Z^*\le\beta P\), so the mass of columns centred in a unit cube, on the enlargement of that cube by the fixed radius, is bounded by \(\beta\) times its local projection trace. The hypothesis holds if \(\liminf_{R\to\infty} R^d\sup_i\|\mathbf1_{|x-z_i|>R}\psi_i\|^2=0\), in particular with \(\mathsf L_d\), and for exponential systems. The local trace bound is immediate on the lattice and follows from (C.2) on the continuum. A list satisfying (2) has bounded unit counts even without a given family of vectors, by covering each unit cube by a translate of one fixed sufficiently large cube.

## 3. An exponential basis without adding occupied bands

First the signed diagonal class has a positive diagonal representative under (1). Let \(o(p)=0\). Since \(K_0(D)=\ell^\infty(\mathbb Z^d,\mathbb Z)\) by fibrewise rank, write \([p]=[e_+]-[e_-]\) for diagonal projections with rank difference \(f(x)\). Equality in the Grothendieck group gives a stable partial isometry between \(p\oplus e_-\oplus r\) and \(e_+\oplus r\) for some finite matrix projection \(r\). Apply (E.2) to this equivalence, canceling the same local trace of \(r\) on each side, to obtain
\[
\sup_b L^{-d}\left|\nu_p(Q_L(b))-\sum_{x\in Q_L(b)} f(x)\right|\ \longrightarrow\ 0 .
\tag{E.3}
\]
Hence for every sufficiently large integer \(L\), the sum of \(f\) on each of the disjoint \(L\)-cubes based at \(L\mathbb Z^d\) is positive and bounded above by \(\|f\|_\infty L^d\). Take a diagonal \(e\) whose rank in each such cube equals this sum, placed in arbitrary available atomic slots of a finite ambient fibre. On every cube the projections \(e_+\) and \(e_-\oplus e\) have equal rank; their blockwise isometries form a bounded finite-propagation equivalence. Thus \([p]=[e]\). This argument uses uniform positive bulk occupancy, not an ordering inferred from a single trace.

Next the original range already contains two free atomic slots **per sufficiently large cube**, as localized *submodules*. Choose \(L_0,c>0\) from (1). In every large cube place two small \(L_0\)-cubes at fixed offsets inside it, such that the distance of any two distinct chosen small cubes across the whole grid is at least \(R\), with \(R\to\infty\) as \(L\to\infty\). For example use the two first-coordinate positions at approximately \(L/4,3L/4\) and the midpoints in all other coordinates. In each small cube a site orbital \(\delta_j\) has \(\langle\delta_j,p\delta_j\rangle\ge c/(mL_0^d)>0\). Put \(T_0\delta_{y,r}=p\delta_j/\|p\delta_j\|\) for the two choices \(r=1,2\) in the cube of \(y\in L\mathbb Z^d\). For distinct selected orbitals the Gram entry is bounded by \(C'e^{-a|x_i-x_j|}\), since \(p^2=p\); on the diagonal it is 1. The sum of the tails over sites at distance at least \(R\) tends to zero uniformly; consequently for large \(L\) the Gram differs from \(I\) by less than \(1/2\) in norm. \(T_0(T_0^*T_0)^{-1/2}\) is an isometry into the original range, exponentially local relative to cube labels by the same calculus as (E.1). The cube diameters are fixed once \(L\) is chosen.

Regroup each \(L\)-cube into one fibre over the coarse lattice \(L\mathbb Z^d\), identified with \(\mathbb Z^d\). This is a matrix isomorphism on the bounded-propagation closures, since \(L\) is fixed. Identify the scalar uniform Roe algebra of the coarse lattice with \(A\); its topological stable rank is two by [LW, Remark 2.5]. Write the range module of the regrouped \(p\) as \(A^2\oplus E\) using the isometry just constructed, with \(E\) a finitely generated projective module. The regrouped \(p,e\) still have equal \(K_0\) class. We use the following cancellation statement, rather than assuming cancellation for the whole Roe algebra (which is false).

**Cancellation lemma.** In a unital \(C^*\)-algebra \(A\) of topological stable rank at most \(s\), suppose finitely generated Hilbert projective \(A\)-modules \(P_0,Q_0\) have the same \(K_0\) class and \(P_0\) contains \(A^s\) as an orthogonal summand. Then \(P_0\simeq Q_0\) as Hilbert \(A\)-modules. Indeed, the group-completion relation gives \(P_0\oplus A^N\simeq Q_0\oplus A^N\) for some \(N\): add the complementary projection of the original common auxiliary module to make it free. If \(N\ge1\), let \(v\) be the image in \(P_0\oplus A^N\) of the last unit of \(Q_0\oplus A^N\). It is a column with \(v^*v=1\). Its first \(s\) coordinates in the distinguished summand can be perturbed arbitrarily little to a column \(a\) with \(a^*a\) invertible (the definition of stable rank). Interpolate linearly in a ball of radius \(<1/4\) about \(v\) and normalize at every point by multiplying on the right by the inverse square root of the Gram. With the perturbed first \(s\) coordinates fixed before normalization, scale all other coordinates to zero; their Gram is positive and \(a^*a\) is bounded below throughout. The resulting normalized column in \(A^s\) is orthogonal to the last unit of \(P_0\oplus A^N\); rotate it into that unit by the cosine-sine path. Thus the projections of the two isometric copies of \(A\) are connected by a norm-continuous path inside the endomorphism algebra of \(P_0\oplus A^N\). A finite partition with consecutive projections at distance \(<1\) yields a unitary identifying them by the usual close-projection polar formula. Its action on their orthogonal complements cancels one copy of \(A\). Repeating cancels all \(N\). The fixed summand \(A^s\) remains in \(P_0\) at every cancellation.

Use the lemma with \(s=2\) on the coarse lattice. The resulting Hilbert-module equivalence is represented by a rectangular Roe partial isometry between \(p\) and \(e\), hence gives the actual exponential basis by (E.1), after undoing the regrouping. No occupied bands were added, and no specific centres were assumed. The necessity statement follows from §2.1. For a basis, (E.2) gives the uniform count relation (2), whether or not (1) holds. Section 2.2 transfers these results to the continuum.

## 4. From column tails to an exponential system, and then to a basis

Here \(A_Z\) is the synthesis of the given Riesz family and \(a_i\) its columns. Use the rounded lattice positions, with bounded unit counts by §2.3, and use the sup norm for the block estimates. Equivalent norms preserve all the tail conditions. Write \(v\) for the weight of §1 and define
\[
                         \mathcal S_Z = \sum_i v(|z_i|)^{-1}.
                         \tag{L.1}
\]
Consider first any such family, not necessarily complete. If \(\mathsf L_d\) holds, or just its zero-liminf variant holds, it admits an exponential orthonormal replacement **system** at its given centres (not just the rounded ones, by bounded displacement). For a complete Riesz family with \(M_w<\infty\) and the full limit \(\mathsf L_d\), there is a complete exponential replacement if \(\mathcal S_Z<\infty\). Conversely, if \(\mathcal S_Z=\infty\), an exponential orthonormal system on the list can be completed to an orthonormal basis with finite \(M_w\) and \(\mathsf U_d\) on that list. For finite \(\mathcal S_Z\), an exponential basis itself meets both conditions. We prove the statements separately to distinguish the different uses of completeness. The continuum reductions and shifts described in §2 preserve them.

### 4.1. Truncation and the lower singular bound

For \(R>0\) let \(A_R\) be the sharp truncation of \(A_Z\) to \(|x-z_i|\le R\). Write
\[
      t(R)=\sup_i\|\mathbf1_{\{|x-z_i|>R\}}a_i\|^2,\qquad
      h(R)=(R^d t(R))^{1/2}.
\]
Here \(R\) can run along an admissible sequence tending to infinity with \(h(R)\to0\). We do **not** assume \(\|A_R-A_Z\|\to0\).

Tile both spaces using cubes of side \(R\), with integer block indices. For any set \(F\) of labels in a cube of side \(LR\), \(L\ge1\), with label projection \(E_F\), the unit count and the Hilbert–Schmidt estimate give
\[
            \|(A_R-A_Z)E_F\|\le C L^{d/2} h(R).                         \tag{L.2}
\]
In particular each individual block-column of \(A_R\) has norm bounded uniformly for such \(R\), and only a bounded number of block offsets occur. The Schur bound for block matrices gives \(\|A_R\|\le C\). The Gram matrix \(G_R=A_R^*A_R\) is block-banded, with offsets of sup norm at most two.

For a fixed large integer \(L\), form the block diagonal compression of \(G_R\) to a tiling by cubes of \(L\) elementary blocks per edge. By (L.2) every such compression is at least \((\sqrt\alpha-C L^{d/2}h(R))^2 I\) once the expression before squaring is positive. Average these compressed matrices over the \(L^d\) translations by elementary blocks modulo \(L\). For two elementary blocks at allowed offset, the fraction of tilings separating them is at most \(2d/L\), by counting coordinate cuts. Hence the average differs from \(G_R\) by at most \(C'/L\) in operator norm, by the block Schur estimate with the fixed number of offsets. Take \(L\) large first and \(R\) then sufficiently large. We get
\[
                       c I\le G_R\le C I                             \tag{L.3}
\]
with constants independent of \(R\). This step uses the original Riesz lower bound, not orthogonality.

Next \(\|(1-p)A_R\|\to0\). On one elementary input block this follows from (L.2) and \(pA_Z=A_Z\). Truncate \(p\) to bandwidth \(R\), at an exponentially small operator error by Schur. Multiplication by one minus this truncated matrix gives a bounded number of block offsets and still a uniformly small norm on each input block. The block Schur estimate and \(\|A_R\|\le C\) prove the assertion. Therefore with
\[
                     B_R=pA_R,\qquad H_R=B_R^*B_R ,
\]
(L.3) holds also for \(H_R\) with adjusted constants.

### 4.2. Polar normalization

The matrix \(U_R=B_R H_R^{-1/2}\) is an isometry into the range of \(p\). For each fixed large admissible \(R\) it has exponentially localized columns at the specified centres. Here are details. Matrix entries of \(B_R,H_R\) have uniform exponential bounds at fixed \(R\), by finite propagation of \(A_R\), bounded counts and exponential decay of \(p\). Choose \(M\) above the upper bound in (L.3) adjusted for \(H_R\); let \(D_R=1-H_R/M\). Its operator norm is strictly below one. For any bounded 1-Lipschitz function \(f\) on positions, conjugation by \(e^{a f}\) changes \(D_R\) in norm by \(o(1)\) as \(a\downarrow0\), uniformly over \(f\): apply Schur to the entry bound with extra factor \(e^{a|x-y|}-1\). The conjugates of \(B_R\) (physical and label multipliers on the two sides) have uniformly bounded norms as well. Thus the conjugated binomial series for \(H_R^{-1/2}\) converges in operator norm uniformly over \(f\) for a sufficiently small positive \(a\). Taking \(f(x)=\min(|x-z_i|,N)\), applying to the coordinate label \(i\) and sending \(N\to\infty\) proves the exponential column bound for \(U_R\). These estimates also give exponential locality of the projection onto its range for each fixed \(R\). This is the claimed replacement as a system.

### 4.3. The missing-state estimate for a finite reciprocal series

Now assume the full limit in \(\mathsf L_d\) and completeness of \(A_Z\). We prove that \(\mathcal S_Z<\infty\) forces \(U_R\) to be onto \(\operatorname{Ran}p\) for all sufficiently large dyadic \(R\). This does not follow merely from strong convergence of the approximants.

Define the orthogonal projection
\[
                          D(R)=p-B_R H_R^{-1}B_R^* .
\]
It projects onto the missing part of the range. We need two uniform estimates:
\[
       \|D(2R)-D(R)\|=o(1),\qquad \|[X_j,D(R)]\|\le C R.               \tag{L.4}
\]
For the first, \(A_{2R}-A_R\) has norm \(O(h(R))\) on each elementary input block of side \(R\) by the column tail estimate and has bounded block width. Thus the same bound holds globally. Use the uniform upper and lower bounds for the two scales and the inverse difference formula. For the commutator estimate, on a pair of neighboring blocks subtract the same block-origin coordinate on both sides of \(X_j A_R-A_R X_j\); the remaining coordinates have norms \(O(R)\) there, so the block Schur estimate gives norm \(O(R)\). The commutator of \(p\) is bounded by exponential decay. Use the product rule and \([X_j,H_R^{-1}]=-H_R^{-1}[X_j,H_R]H_R^{-1}\). These identities are valid by norm differentiation under coordinate phase conjugation (or the exponential bounds at each fixed scale); they give preservation of the coordinate domains.

Suppose \(D(R_0)\ne0\) at a sufficiently large dyadic radius, so that all subsequent differences in (L.4) have norm at most \(1/4\). Take a unit vector \(\varphi_{R_0}\) in its range with finite coordinate second moments, by projecting a coordinate vector and normalizing. Recursively set
\[
          \varphi_{2R}=D(2R)\varphi_R/\|D(2R)\varphi_R\|.
\]
The denominator is at least \(3/4\). Writing \(m_R=\sum_{j=1}^d\|X_j\varphi_R\|\), we have
\(m_{2R}\le(4/3)(m_R+C R)\) by (L.4). The recursion after division by \(2R\) has contraction factor \(2/3\). Consequently \(m_R\le C_0 R\) along this ray of dyadic scales, with a fixed finite \(C_0\). This controls the actual distance from the original origin, without choosing a new origin at each scale.

Since \(B_R^*\varphi_R=0\), the coefficients of \(A_Z^*\varphi_R\) at labels \(|z_i|\le K R\) have combined norm at most \(C_K h(R)\) by (L.2), using \(p\varphi_R=\varphi_R\). Fix \(K>2\). For the other coefficients split \(\varphi_R\) at physical radius \(KR/2\). The outside component contributes at most \(2\sqrt{\beta}C_0/K\). At a far label, the inside part sees only distances \(>|z_i|/2\), up to an immaterial endpoint. The column mass there is bounded by both \(C M_w/w(|z_i|)\) and \(C/(1+|z_i|^d)\), by doubling and the full tail limit. Thus the combined norm of these inside contributions is at most
\[
                   C'\left(\sum_{|z_i|>KR}\frac1{v(|z_i|)}\right)^{1/2}.
\]
When \(\mathcal S_Z<\infty\) this tends to zero. Sending dyadic \(R\) to infinity and then \(K\) to infinity contradicts \(\|A_Z^*\varphi_R\|\ge\sqrt\alpha\) on \(\operatorname{Ran}p\), which follows from completeness and the lower Riesz bound. Thus the missing projection is zero for large dyadic radii, proving a complete replacement in the finite-series case.

### 4.4. Completing the system when the reciprocal series diverges

When \(\mathcal S_Z<\infty\) the stated exponential basis suffices. For \(\mathcal S_Z=\infty\), let \((e_i)\) be an exponential orthonormal system at the specified centres. The construction uses successive exact two-vector rotations between remote packets and a residual.

First choose a nondecreasing doubling \(l(r)\to\infty\) so slowly that
\[
                    W=vl,\qquad \sum_i 1/W(|z_i|)=\infty.             \tag{L.5}
\]
Indeed successively choose annuli \([R_j,R_{j+1})\), \(R_1\ge1,\ R_{j+1}\ge2R_j\), of reciprocal \(v\)-sum at least one. This is possible by local finiteness. Set \(l=j\) on each such annulus and one before the first. The new sum dominates a harmonic series and \(l\) is doubling. Uniform \(W\)-moments imply \(\mathsf U_d\) by division by \(l(R)\), as well as finite \(M_w\).

For the synthesis \(E\) of the given system and \(\|f\|_{W,z}=\|\sqrt{W(|\,\cdot-z|)}f\|_2\), exponential localization and the Schur estimate give
\[
       \left\|\sum c_i e_i\right\|_{W,0}
                      \le C_E\Big(\sum W(|z_i|)|c_i|^2\Big)^{1/2}.
\]
The projection \(p-EE^*\) has exponential off-diagonal decay by convolution and bounded unit counts. Its range has an orthonormal basis \(f_j\) with \(B_j=\|f_j\|_{W,0}<\infty\) individually, by Gram–Schmidt on its projected coordinate vectors. If there are none we are done. Otherwise partition the labels into one chain for each \(j\), with (L.5) divergent on every chain. This is possible by distributing disjoint finite blocks of reciprocal sum at least one to the first \(n\) chains at round \(n\), or to all if fewer, then assigning any leftovers.

Fix a chain and order by nondecreasing radius \(|z_i|\). Start with \(r_0=f_j\). With chain-local indices set
\[
 \begin{split}
  a_i&=\eta_j W(|z_i|)^{-1/2},\qquad b_i=\sqrt{1-a_i^2},\\
  \psi_i&=b_i e_i+a_i r_{i-1},\qquad r_i=-a_i e_i+b_i r_{i-1}.
 \end{split}                                                       \tag{L.6}
\]
The new vector and residual are exact orthonormal rotations. Each earlier index \(k<i\) has \(W(|z_k|)\le W(|z_i|)\). Before step \(i\) the residual is a unit combination of \(f_j\) and earlier packets. By the displayed Schur estimate and the maximum version of doubling,
\[
           \|r_{i-1}\|_{W,z_i}
             \le C_W (B_j+C_E+1)\sqrt{W(|z_i|)} .
\]
Choose a fixed \(0<\eta_j\le1/2\) per chain so that \(\eta_j C_W(B_j+C_E+1)\le1\). Then all released vectors have a common bound in their centred \(W\)-norm. Since \(\sum a_i^2=\infty\) on each chain, every tail product of the \(b_i\)'s tends to zero. The unreleased component of every fixed original vector \(f_j\) or \(e_i\) in the rotations up to step \(N\) lies in the last residual with amplitude tending to zero by this product. Completeness follows chain by chain. The resulting family uses exactly the original labels, has finite \(M_w\), and has \(\mathsf U_d\).

## 5. The topology omitted by a full-count localized system

### 5.1. The zero-density ideal and a positive representative

For a nonnegative lattice function \(f\in\ell^\infty\),
\[
\sup_\mu\mu(f)=\limsup_{L\to\infty}\sup_b |Q_L|^{-1}\sum_{x\in Q_L(b)} f(x).
\tag{J.1}
\]
The inequality from left to right follows from shift invariance by taking the mean of the function formed by local cube averages. For the other inequality take nearly maximizing cubes along a sequence and a weak-* limit of their means; their relative boundary goes to zero, so the limit is invariant. The trace property of \(\mu E\) follows on finite shift sums from invariance, and then extends in norm. The ideals null for these traces intersect to give (3). Thus a projection in a finite matrix over \(A\) belongs to the corresponding matrix ideal over \(J\) exactly when it has zero uniformly averaged density. The ordinary box trace is not assumed to approach a common value for nonzero density.

The ideal \(J\) has an approximate identity of diagonal projections \(\chi_S\), over all zero-uniform-upper-density sets \(S\) directed by inclusion. Here are details both for approximation and for the use of \(K_0(J)\). The gauge torus acts on \(A\) by multiplying \(xy\) entries by \(\exp(i(x-y)\cdot\theta)\). The action is norm-continuous by density of finite bands and preserves \(J\). Multivariate Fejér approximants to \(a\in J\) thus belong to \(J\), have finite propagation and tend in norm to \(a\). If \(a\in J\) and \(f_k=E(aS_{-k})\) is a diagonal coefficient, then \(|f_k|^2\le E((aS_{-k})^*(aS_{-k}))\) by the conditional-expectation inequality. Every mean of \(|f_k|^2\) is zero. By (J.1), for every \(\eta>0\) the set \(\{|f_k|>\eta\}\) has zero uniform upper density. A finite-band approximant can be approximated by retaining only these large coefficients; all retained matrix entries have both endpoints in the union of finitely many such sets and their finite translates. The latter set still has zero uniform upper density. A fixed such truncation is unchanged under left and right compression by \(\chi_S\) for any larger \(S\). This proves the approximate identity claim. Exactly the same argument works after finite matrix amplification.

It follows that \(K_0(J)\) is generated by differences of projections in finite matrices over \(J\). One can see this directly using unitization: represent a class by the difference of unitization projections of equal scalar rank; pad and conjugate the scalar matrices to the same projection if needed. Approximate their nonscalar parts by compression to the common diagonal approximate unit, which also commutes with the scalar parts. The resulting operators are close to projections and can be corrected by gapped spectral projection. The same scalar-rank background outside the approximate unit cancels in \(K\)-theory and only the two compressed projections in matrices over \(J\) remain. Those projections can be chosen exponentially local: approximate each self-adjoint projection by a self-adjoint finite-band Fejér matrix in the ideal within \(1/4\) in norm, then take the spectral projection above \(1/2\). That projection remains in the ideal (the defining cut vanishes at 0), is homotopic to the input, and is exponential by the weighted resolvent bound of §2.1.

We need an additional step ensuring the representative fits inside a sparse set of atomic orbitals. If \(q\) is an exponential projection of zero uniformly averaged density, choose a small fixed \(\delta>0\) and \(S=\{x:\operatorname{tr}q_{xx}\ge\delta\}\). This set has zero uniform upper density by (J.1). On the complement, the operator norm of each row of \(q\) is at most \(\sqrt{\delta}\), because \(q^2=q\), while all blocks independently satisfy the exponential bound. Consequently \((1-\chi_S)q\) tends to zero in an exponential weighted Schur norm as \(\delta\downarrow0\): dominate the row and column sums by the sum of \(\min(\sqrt\delta,C e^{-a|x-y|})e^{b|x-y|}\), \(0<b<a\). The compression map \(\chi_S q(1-q(1-\chi_S)q)^{-1/2}\) (with identity on the enlarged ambient space) is then an exact exponential equivalence to a projection \(\widetilde q\le \chi_S I_m\). This is the same compression mechanism as §2.2, now using an occupied subset of the lattice rather than a subspace within each continuum cell.

If \(o_{\rm bulk}(P)=0\), write modulo diagonal \(o(P)=[q_+]-[q_-]\) for exponential trace-zero projections as above. Compress \(q_-\) to \(\widetilde q_-\le e\), where \(e=\chi_S I_m\) is diagonal and sparse. Then \(q_+\oplus(e-\widetilde q_-)\) is one exponential zero-density projection representing \(o(P)\) modulo diagonal, since \([e]\) vanishes there. Conversely such a representative lies in the image of \(K_0(J)\). This verifies the first bullet of Theorem A. The conversion of the signed \(K\)-class to a **positive**, spatially sparse representative is needed; a general ambient \(K_0\) relation would not justify it.

### 5.2. Realization inside the given occupied space

Suppose \(q\) is one exponential zero-density representative with \(o(q)=o(P)\). In the lattice case compress it as in §2 to \(\widetilde q\le \chi_S I_{m_q}\). We show that the **whole** atomic space on \(S\) with this bounded multiplicity embeds exponentially into the given occupied projection \(P\). By (1) a fixed cube of side \(L_0\), wherever placed, contains some site orbital \(e_j\) with \(\|Pe_j\|\ge c_0>0\). Choose an integer separation \(R_0\) so large that the Gram of any normalized \(Pe_j\) with sites separated by at least \(R_0\) differs from the identity by less than \(1/2\), using the Schur estimate of §3. In each cube of a sufficiently coarse fixed grid of side \(L\), place small \(L_0\)-cubes on a fixed spaced grid, with a margin of \(R_0\) from the coarse cube boundary. This furnishes at least \(c_1 L^d\) mutually separated chosen packets in each coarse cube, with \(c_1>0\) independent of large \(L\). Uniform zero upper density of \(S\) ensures \(m_q\#(S\cap Q_L(b))<c_1 L^d\) in every cube for large enough \(L\). Assign its finitely many orbital slots injectively to packets in the same cube. This uses no prior Wannier basis in \(P\). Polar-normalize the packet Gram, which has the uniform gap and exponential entries. The resulting isometry \(V\) into \(P\) is exponential from the atomic slots on \(S\), since their displacement from the packet sites is bounded at fixed \(L\). Extend \(V\) by zero off those slots. The projected range
\[
q_P=V\widetilde q V^*\le P
\tag{J.2}
\]
is exponential with the same \(K_0\) class as \(q\); its trace density is still zero by the uniform crossing estimate (E.2), or traciality in (3). Thus \(P-q_P\) has strictly positive lower occupancy and \(o(P-q_P)=0\). Section 3 supplies a complete exponential basis of \(P-q_P\). Its centre counts differ from the traces of that projection by \(O(L^{d-1})\), uniformly, by the exponential synthesis and the two-sided trace identity across the boundary (E.2). Since \(q_P\) has zero uniform upper density, these are full-density centres for \(P\) in the sense of (2). Conversely any exponential orthonormal system of uniformly full density has an exponentially local range projection \(S_0\) with diagonal \(K_0\) class (the exponential synthesis implements it) and with the same asymptotic trace counts as its labels. \(P-S_0\) is then exponential, has zero uniformly averaged density, and represents \(o(P)\). This proves all bullet equivalences on the lattice. The continuum versions follow by (C.9) and §2.2, including the zero-density comparison for the subprojection. If a separate representative is desired on the continuum, it can be embedded by the smooth cell functions in §8.3.

### 5.3. The summable and nonsummable regimes

For any centre list satisfying (2), its upper counts in sufficiently large cubes are \(O(L^d)\), and its uniformly positive lower counts in sufficiently large cubes follow from (1). Thus
\[
\sum_{z_i\in Z}1/v(|z_i|)=\infty\quad\Longleftrightarrow\quad I_v=\infty .
\tag{J.3}
\]
For the nontrivial direction use sup-norm balls about a fixed origin, with \(c R^d\le\#B_R\le C R^d\) for large \(R\). At a fixed geometric ratio \(T>1\) with \(c T^d>2C\), each annulus \(R\le |z_i|\le TR\) has \(\gtrsim(TR)^d\) labels (set conventions at radii can be absorbed by a bounded enlargement). Together with the upper bound, decomposition into such annuli and fixed-ratio comparability by doubling gives (J.3); a finite region has bounded counts by (2).

If the basis in item 1 of Theorem A exists, §§4.1–4.2 upgrade at its actual listed centres to an exponential system in \(P\), so the preceding necessity gives \(o_{\rm bulk}(P)=0\). If \(I_v<\infty\), (J.3) and §4.3 force a complete exponential basis at that same list and hence \(o(P)=0\). Conversely if \(I_v<\infty\) and \(o(P)=0\), §3 gives an exponential basis, which has full density by trace crossing and meets all the required moments. If \(I_v=\infty\) and \(o_{\rm bulk}(P)=0\), the full-density exponential system just constructed has divergent reciprocal series by (J.3); §4.4 completes it, at that same list and same weight, to an orthonormal basis meeting \(\mathsf U_d\) and \(M_w\). Finally \(\mathsf U_d\) implies \(\mathsf L_d\). This proves the remaining statements of Theorem A.

## 6. Reading the obstruction from position in three dimensions

We first identify the height of the actual projection, then restrict its obstruction to the support of the invariant means. Let \(p\) be a finite-fibre lattice projection as above. The Pauli matrices \(\sigma_1,\sigma_2,\sigma_3\) act only in the probe. For \(t\in\mathbb R^3\), define
\[
 F_t(x)=\frac{(x-t)\cdot\sigma}{\sqrt{1+|x-t|^2}},\qquad
 B_p(t)=(p\otimes I_2)F_t(p\otimes I_2)+(1-p\otimes I_2).
 \tag{H.1}
\]
Take a continuous nondecreasing \(g:[-1,1]\to[0,1]\) that is zero on \([-1,-1/2]\) and one on \([1/2,1]\). The determinant used below is that of \(\exp(2\pi i g(B_p(t)))\); the rank estimate in §6.3 shows it is an ordinary Fredholm determinant. The exponent \(i\) denotes the imaginary unit. In particular we do not assume that \(B_p(t)\) is invertible at the probe centre.

### 6.1. Suspension, descended Bott module and the diagonal edge

Let \(\Gamma=\mathbb Z^d\), \(X=\beta\Gamma\), the Stone–Čech compactification of the discrete lattice, and
\[
\Omega_d=(X\times\mathbb R^d)/\{(\omega,t)\sim(\omega+n,t-n):n\in\Gamma\}.
\tag{H.2}
\]
The projection \(\Omega_d\to\mathbb R^d/\Gamma\) has compact zero-dimensional fibre \(X\). Let \(Y_{d-1}\) be the inverse image of the \((d-1)\)-skeleton of the usual cubical torus cell structure. The open complement is \(X\times(0,1)^d\). The crossed-product identification \(A=C(X)\rtimes_r\Gamma\) sends \(a(\omega)\) to lattice multiplication and group elements to the shifts \(S_n\). A finite-band matrix is exactly a finite sum of diagonal times shift terms.

The Euclidean equivariant dual Bott element in \(KK^\Gamma_d(\mathbb C,C_0(\mathbb R^d))\) is multiplication by bounded Clifford position on \(C_0(\mathbb R^d;\mathbb S)\), where \(\mathbb S\) is the complex spinor space (graded in even dimension). With the sign convention suitable for (H.1), use multiplication by \(c(-t)/\sqrt{1+|t|^2}\). It is equivariant modulo compact endomorphisms and is inverse to the correspondingly oriented Euclidean Dirac element under the Kasparov product. This is the Euclidean Dirac–dual-Dirac/Bott theorem for the translation action [Kas, §6; Barlak, §1, Proposition 1.4 and the discussion preceding §2]. Tensor with \(C(X)\), descend, and apply the proper/free action Morita equivalence
\[
C_0(X\times\mathbb R^d)\rtimes_r\Gamma\ \sim_M\ C(\Omega_d).
\]
One obtains an isomorphism
\[
\mathcal B_d:K_0(A)\ \longrightarrow\ K^{d\bmod 2}(\Omega_d).
\tag{H.3}
\]
This use of \(KK\) can be made at separable coefficient stages: take the directed family of unital invariant subalgebras of \(C(X)\) generated by countably many clopen projections. Their union is dense, since any bounded lattice function is uniformly approximable by finite-range functions. Crossed products, the suspension algebras and \(K\)-groups pass to these directed limits. The stages have metrizable zero-dimensional spectra, and the dual-Bott and quotient identifications are natural. At no point is there an assumption that the matrix \(p\) defines a continuous finite-dimensional Bloch projection on a torus.

For clarity, the fibre of the proper-action imprimitivity module at \([\omega,t]\) is \(\ell^2(\Gamma)\) along the orbit \((\omega+x,t-x)\). On it the coefficient \(a\in C(X)\) acts by \(a(\omega+x)\) and \(n\in\Gamma\) acts by \(S_n\psi(x)=\psi(x-n)\). A coefficient of the proper-action algebra \(b\) is similarly \(b(\omega+x,t-x)\); these formulas are covariant and exhibit the regular imprimitivity representation. In the descent of the multiplication Bott module the operator is therefore multiplication by \(c(x-t)/\sqrt{1+|x-t|^2}\). A matrix \(p\) acts by its orbit representation \(p_\omega\), identical to the original \(p\) at the principal point \(\omega=0\). The product with \([p]\) is compression to \(p_\omega\) on this module, since the commutator with the Bott operator is compact. For \(d=3\), using Pauli matrices and extending by the degenerate \(+1\) operator on the complement gives exactly \(B_{p_\omega}(t)\) in (H.1). The choice of sign in Bott periodicity would only change the overall orientation of the invariant.

We identify the diagonal subgroup in (H.3), without an extension assumption about the graded groups of \(K_0(A)\). Represent the same dual Bott multiplication using
\[
F^c_t(x)=\frac{c_{\rm Cl}(x+c-t)}{\max(r,|x+c-t|)},\quad
c=(1/2,\ldots,1/2),\quad 0<r<1/2 ,
\tag{H.4}
\]
where \(c_{\rm Cl}\) denotes Clifford multiplication and \(c\) is the specified site offset. The change from bounded position is an equivariant \(KK\)-homotopy: it is a norm-continuous deformation with the same limits in each direction at spatial infinity and with translation differences vanishing there. For a diagonal projection \(e\), (H.4) commutes with its orbit representation. In the fundamental cell, every summand but \(x=0\) is an exact Clifford involution and contributes a degenerate cycle; the \(x=0\) summand, with coefficient \(e(\omega)\), is the compactly supported Bott class in the ball of radius \(r\) about \(c\). Thus \(\mathcal B_d(\operatorname{im}K_0(D))\) is exactly the image of
\[
K^{d\bmod 2}_c(X\times(0,1)^d)\ \longrightarrow\ K^{d\bmod 2}(\Omega_d).
\tag{H.5}
\]
To see equality, not just inclusion, Bott periodicity identifies the source of (H.5) with \(K^0(X)\), every element of which is the difference of classes of locally constant finite-fibre projections by fibre rank; the coefficient classes just described run over all of it. The restriction exact sequence of \(Y_{d-1}\) now shows in every dimension that \(o(p)=0\) precisely when \(\mathcal B_d([p])|_{Y_{d-1}}=0\). This is a common suspension obstruction for all \(d\), not a claim of a new computation of the uniform Roe \(K\)-groups.

### 6.2. The odd determinant and an integer-height isomorphism

Let \(d=3\). For a compact space \(Z\), the determinant of a matrix unitary defines a map \(K^1(Z)\to C(Z,S^1)/\exp(2\pi i C(Z,\mathbb R))\). It is onto by scalar unitaries. Its kernel on \(\Omega_3\) is exactly the subgroup (H.5). In one direction, if the determinant has a continuous logarithm, choose a finite matrix representative and multiply by a null-homotopic diagonal correction to make its determinant identically 1. The resulting \(SU(N)\)-valued map is null-homotopic on \(Y_2\): this space has covering dimension at most 2 (a compact bundle with zero-dimensional fibre over a two-dimensional finite skeleton), and \(SU(N)\) is 2-connected. One proof of the null-homotopy is to refine a sufficiently small finite cover by one of order at most three, approximate the map through its at-most-two-dimensional nerve using contractible target balls, and then use \(\pi_0=\pi_1=\pi_2=0\) to contract the nerve map. Equivalently work at the metrizable coefficient stages of §6.1, where the covering-dimension inequality for perfect maps with zero-dimensional fibres applies; finite-matrix unitaries and scalar logarithms can be approximated there. Hence the class is in (H.5). Conversely the representatives in (H.4) for diagonal classes have determinant 1 pointwise: the two spin eigenvalues at each occupied site are opposite, and one can use a switch with \(g(-\lambda)=1-g(\lambda)\). This multiplies the two scalar eigenphases to 1 even when both eigenvalues vanish. Arbitrary switches with the stated plateaux are homotopic to this one. Consequently there is an exact identification
\[
\mathcal O_3 \ \xrightarrow{\cong}\ C(\Omega_3,S^1)/\exp(2\pi i C(\Omega_3,\mathbb R)).
\tag{H.6}
\]

Here is a concrete description of the group on the right, avoiding a choice of splitting of an abstract \(K\)-group. For any \(u\in C(\Omega_3,S^1)\), choose a bounded continuous real logarithm \(\ell(\omega)\) of \(u([\omega,0])\), in units of \(2\pi\). Such a logarithm exists on the zero-dimensional compact transversal by a finite clopen partition and branch choices. Lift the leaf function \(t\mapsto u([0,t])\) to a continuous real \(\theta(t)\) with \(\theta(0)=\ell(0)\), and put
\[
h(x)=\theta(x)-\ell(x),\qquad x\in\mathbb Z^3 .
\tag{H.7}
\]
These are integers since \([0,x]=[x,0]\). The increments of \(\theta\) along any unit cube edge, and indeed to any point in that cube from its lower vertex, are uniformly bounded. To see this, the function \((\omega,s)\mapsto u([\omega,s])\) on \(X\times[0,1]^3\) is uniformly continuous in \(s\), uniformly in \(\omega\), by compactness; subdivide any straight unit-cube segment into a bounded number of pieces on which the image lies in an arc admitting a bounded local branch. Since \(\ell\) is bounded, \(h\) is integer Lipschitz on the nearest-neighbour graph. The choice of lift or of transversal logarithm changes \(h\) by a bounded integer function.

If \(u\) has a global real logarithm, \(h\) is bounded. Conversely if \(h\) is bounded, extend the bounded lattice function \(h\) continuously to \(X\) and start with the transversal logarithm \(\ell+h\). Lift the function on \(X\times[0,1]^3\) from it using the straight contraction of the cube to zero and the covering homotopy property of \(\mathbb R\to S^1\). The lifted face values glue: they agree on all principal points by the original leaf lift \(\theta\), and hence agree everywhere by the density of principal points. This gives a global log on \(\Omega_3\). Conversely every integer Lipschitz \(h\) arises in (H.7): interpolate \(h\) multilinearly on the unit cubes and take its exponential. On the cube of \(x\) the interpolation minus \(h(x)\) is a linear combination of the uniformly bounded lattice functions \(h(x+v)-h(x)\), \(v\in\{0,1\}^3\). These extend continuously to \(X\). Exponentiation makes the cell faces glue, first on principal points and then on all of \(X\); the transversal log can be taken to be 0. This proves the integer-height isomorphism. It describes a position-dependent invariant, not the directional average of a local marker.

### 6.3. Determinants and spectral flow of the original position probe

We verify the analytic ingredients that make (H.6) and (H.7) a usable test on \(p\). The regular representations \(p_\omega\) are strongly-* continuous in \(\omega\) and satisfy the same exponential bound as in the first paragraph of §1, since the shifted coefficient functions extend continuously to \(X\), with their sup norms unchanged. Strong continuity follows first on finitely supported vectors by approximation in a common finite band and then on all vectors by uniform boundedness. For \(t\) in \([0,1]^3\), \(F_t^2-I\) is a uniformly compact diagonal field. Also \([F_t,p_\omega\otimes I_2]\) is uniformly approximable in norm by finitely supported matrices in both indices and is norm continuous in \((\omega,t)\). Indeed first truncate \(p_\omega\) to a fixed band uniformly by the Schur test. In this band \(F_t(x)-F_t(y)\) tends to zero uniformly as \(x,y\) leave larger boxes, by the derivative bound of the bounded position map. Then truncate to a box, where each coefficient is continuous.

With \(p_\omega\otimes I_2\) abbreviated \(p'\), \(B=p'F_tp'+1-p'\) is self-adjoint, \(\|B\|\le1\), and
\[
B^2-1=p'(F_t^2-1)p'-p'F_t(1-p')F_tp'.
\tag{H.8}
\]
The second term is compact since \((1-p')F_tp'=(1-p')[F_t,p']p'\). The field \(B^2-1\) is norm-continuous compact; multiplication of a norm-continuous compact field by strongly-* continuous uniformly bounded fields is norm-continuous. By uniform compact approximability on the fundamental cell there exists \(N_p<\infty\) with \(\operatorname{rank}\mathbf 1_{[-1/2,1/2]}(B)\le N_p\) everywhere: on this spectral subspace the defect \(1-B^2\) is at least \(3/4\), which cannot hold on a subspace larger than the rank of a finite-rank approximation of error \(<1/2\). Integer covariance extends the bound to all positions. In particular \(B\) is Fredholm. With \(u(\lambda)=\exp(2\pi i g(\lambda))\), \(u(B)-1\) is a continuous compact field: write it as \((B^2-1)j(B)\) with \(j\) continuous because \(u\) is identically 1 near \(\pm1\). Its rank is at most \(N_p\), so norm continuity implies trace-norm continuity of differences by rank \(\le2N_p\). The Fredholm determinant is continuous and glues because the orbit changes are by shift conjugation. It is precisely the determinant in (H.6) of \(\mathcal B_3([p])\). In detail, \(u(B)\) is the usual exponential representative of the odd self-adjoint Fredholm \(K\)-class, homotopic to \(\exp(\pi i(B+1))\) by interpolating the switches. This gives identity plus a compact endomorphism of the Hilbert bundle, with unitary transition maps. In this Hilbert bundle the transitions are norm continuous (the lattice shifts are locally constant). One may trivialize it by [Kuiper] for the norm-unitary group, and uniformly approximate \(u(B)-1\) by finite matrix compressions followed by polar normalization. The finite determinants are homotopic to the Fredholm determinant: choose the compressions uniformly close in trace norm using the compactness of the trace-norm image, and use a straight-line invertible homotopy and polar normalization in \(1+\mathfrak S_1\). Thus the gluing does not prescribe any choice of finite eigenvector bases.

By (H.6) and (H.7), \(o(p)=0\) if and only if the leaf lift \(\theta_p\) of this scalar phase is bounded modulo a constant. In particular,
\[
    o(p)=0\quad\Longleftrightarrow\quad
    \sup_{t\in\mathbb R^3}|\theta_p(t)-\theta_p(0)|<\infty.
\]
This is a test in the original lattice position representation. There is an equivalent spectral-flow description with a uniform error on arbitrary paths. Set
\[
s(t)=\operatorname{Tr}\bigl(g(B_p(t))-\mathbf 1_{[0,\infty)}(B_p(t))\bigr).
\tag{H.9}
\]
The difference is supported in the fixed middle spectral window, so \(|s(t)|\le N_p\) and \(\exp(2\pi i s(t))=\det U_p(t)\). For a continuous path \(t=t(r)\) between \(a,b\), subdivide into intervals with a common local finite spectral cut \(\pm\varepsilon\), \(0<\varepsilon<1/2\), off the spectrum. On such an interval the trace of \(g\) on the finite window is continuous, the outside contribution to (H.9) is continuous, and the change in the number of nonnegative eigenvalues in the window is exactly the Phillips spectral-flow increment [Ph]. Summing the identities between lift changes, trace changes and local increments yields
\[
\operatorname{Sf}(B_p(t(r)))=\theta_p(b)-\theta_p(a)-s(b)+s(a).
\tag{H.10}
\]
This also verifies the endpoint convention for zero eigenvalues and path independence in \(\mathbb R^3\), without tracking individual degenerate eigenvalues. In particular the exponential obstruction is a boundedness test, not the demand that all finite-path flows be zero.

### 6.4. Vertical flow equals the slab charge

Take the layered projections of Theorem B. Fix \(t_\perp=(1/2,1/2)\). When \(t_3\ne n\), the restriction of the compressed part of \(B_p(t)\) to the \(n\)-th layer and its two spin components has matrix
\[
\begin{pmatrix}
(n-t_3)D & A^*\\
A & -(n-t_3)D
\end{pmatrix},\qquad
D=p_n(1+|X_\perp-t_\perp|^2+(n-t_3)^2)^{-1/2}p_n .
\tag{H.11}
\]
On \(\operatorname{Ran}p_n\), the quadratic form of \(D\) is strictly positive on nonzero vectors, although it need not have a positive uniform lower bound. If a pair lies in the kernel of (H.11), take the real parts of the two equations paired with its components. The two cross terms are the same, so subtraction proves that both positive quadratic forms vanish. Thus there is no zero eigenvector. The full \(B_p(t)\) is Fredholm by (H.8), so it is invertible whenever \(t_3\notin\mathbb Z\), for **every** \(t_\perp\). On a vertical segment only the layer \(t_3=n\) can contribute a crossing at that level. At this level \(A=p_n M p_n\) with \(M=(X_1-a_1+i(X_2-a_2))/\sqrt{1+|X_\perp-a|^2}\). The radial multiplier difference \(M-U\) is compact, so this \(A\) has the same Fredholm index as \(p_nUp_n\); the latter is Fredholm because commutation with the planar winding multiplier is compact by finite-band approximation. At the crossing, the kernel in the two spin components is \(\ker A\oplus\ker A^*\); the derivative restricted to it has blocks \(-D,+D\), nondegenerate on these finite-dimensional spaces. The crossing number is therefore \(\dim\ker A^*-\dim\ker A=\kappa_n\), including zero when the signature is zero. Differentiability and the finite-window reduction give this signature by first-order perturbation of the crossing matrix. The full operator is invertible at the crossing on the orthogonal complement of this finite kernel by Fredholmness.

Thus the flow from \((a,m+1/2)\) to \((a,n+1/2)\) is precisely \(\sum_{j=m+1}^{n}\kappa_j\). Horizontal motions at any fixed half-integer level are through invertible \(B_p\), hence have zero flow. Sampling endpoints at all such levels and all horizontal lattice positions captures boundedness of the lift: moving within a uniformly bounded distance has bounded lift variation by the compactness-in-the-fundamental-cell argument in §6.2. Formula (H.10) gives boundedness precisely when these slab sums are uniformly bounded. The slab sums are bounded if and only if \(o(p)=0\), giving the exponential-basis test by §3 under (1). Without the occupancy hypothesis, bounded sums still characterize \(o(p)=0\) for these layered projections, but do not characterize localized bases.

### 6.5. Suspending the support of the invariant means

Let \(X=\beta\mathbb Z^d\) as in §6.1, and let \(Y\subset X\) be the closure of the union of the supports of all translation-invariant probability measures on \(X\). It is a closed invariant zero-dimensional space. A diagonal \(f\in C(X)\) has \(\mu(|f|^2)=0\) for all \(\mu\) exactly when \(f|_Y=0\): a continuous nonnegative function of integral zero vanishes on the support of the measure, and conversely each measure gives full weight to its support. In particular a subset of the lattice has zero uniform upper density exactly when its clopen closure is disjoint from \(Y\), by (J.1). The Fejér argument of §5 gives \(J=C_0(X\setminus Y)\rtimes_r\mathbb Z^d\): for \(a\in J\), all its diagonal coefficients vanish on \(Y\), while every such finite-band sum and its norm limits belong to \(J\). Exactness of the amenable crossed product gives
\[
 A/J=C(Y)\rtimes_r\mathbb Z^d .
 \tag{J.4}
\]
This is an instance of the established geometric-ideal description, not a claim of a new theorem about general Roe ideals.

For any compact invariant transversal \(Z_0\subset X\), set
\(\Omega(Z_0)=(Z_0\times\mathbb R^d)/((\omega,t)\sim(\omega+n,t-n))\).
Write \(\Omega(Z_0)^{(d-1)}\) for the inverse image of the cubical \((d-1)\)-skeleton. The suspended Bott and diagonal-edge constructions of §6.1, apply to either \(X\) or \(Y\): restrict the coefficient algebra to \(C(Y)\) in the equivariant dual Bott product, and restrict the proper imprimitivity module to \(\Omega(Y)\). The diagonal-edge formula is unchanged, with compact support in \(Y\times(0,1)^d\). Here every bounded continuous integer class on \(Y\) extends to \(X\), since finitely many clopen parts of a closed subspace of a zero-dimensional compact space can be extended to a clopen partition; each part can first be covered by finitely many clopens that avoid the other parts. Therefore the diagonal subgroup in \(K_0(A/J)\) in this formula is exactly the image of \(K_0(D)\). By the six-term exact sequence of \(J\to A\to A/J\), the kernel of the quotient map on \(K_0\) is the image of \(K_0(J)\). Naturality of (H.3), the surjectivity just proved on diagonal classes, and the restriction exact sequence for the skeleton give
\[
 o_{\mathrm{bulk}}(P)=0
 \quad\Longleftrightarrow\quad
 {\cal B}_{d}([P])\big|_{\Omega(Y)^{(d-1)}}=0 .
 \tag{H.12}
\]
The class on the right is the restriction of the suspension class (H.3), not a list of its numerical pairings. This proof uses the same underlying suspension and ordinary \(K\)-theory in every dimension, without a graded splitting. Equivalently one may make the naturality argument at the separable coefficient stages described in §6.1 and pass to the directed limit.

### 6.6. From the restricted determinant to sparse cuts

Apply §6.2 to \(Y\): the determinant map from \(K^1(\Omega(Y))\) has kernel precisely the diagonal edge. That argument only uses a zero-dimensional transversal, the null-homotopy of special-unitary maps on a skeleton of dimension at most two, and the diagonal Bott representatives. These properties do not rely on density of principal points in \(Y\). The operator-valued field formed from the original \(p_\omega\) and the translated probe restricts to \(Y\); the determinant of the restricted class is the restriction of the scalar phase \(u\) of §6.3. In particular (H.12) asks for a continuous scalar logarithm on \(\Omega(Y)\).

Choose a continuous real logarithm \(\ell\) of the transversal phase \(u([\omega,0])\), in units of \(2\pi\), on \(X\) by finite clopen branch choices. Let \(g_j(\omega)\) be the integer obtained by lifting \(u([\omega,t e_j])\) along \(0\le t\le1\) with initial value \(\ell(\omega)\) and subtracting \(\ell(\omega+e_j)\) from the endpoint. The lift is continuous in \((\omega,t)\) by the covering homotopy property, so \(g_j\) is bounded continuous and integer-valued. On a principal lattice point \(x\), \(g_j(x)=h_P(x+e_j)-h_P(x)\) by (H.7). A global logarithm on \(\Omega(Y)\) restricts to \(\ell+r\) on its transversal with \(r\in C(Y,\mathbb Z)\), hence
\[
 g_j(\omega)=r(\omega+e_j)-r(\omega),\qquad \omega\in Y,\quad 1\le j\le3 .
 \tag{H.13}
\]
Conversely (H.13) suffices. Start with \(\ell+r\), lift the phase on \(Y\times[0,1]^3\) by contraction of the cube to its lower vertex, and compare opposing face values after translation. At the lower corner of each face the values agree by (H.13); on the connected face the two lifts of the same phase differ by a constant integer, so they agree throughout the face. They glue to a logarithm. This criterion does not replace the existence of one continuous \(r\) by a separate coboundary condition on each orbit.

Extend \(r\) to a bounded clopen integer function on \(X\). For each \(j\), \(g_j-(r(\,\cdot+e_j)-r)\) then vanishes on \(Y\). Its lattice support has zero uniform upper density, since the function is integer-valued and its nonzero set is clopen and disjoint from \(Y\). Remove the endpoints of all these exceptional nearest-neighbour edges. A finite union and finitely many translates preserve zero uniform upper density. On the remaining graph \(h_P-r\) is constant on each connected component, giving the common bound \(2\|r\|_\infty\) for the oscillation. Conversely if a set \(S\) as in Theorem B exists, pick one vertex \(x_C\) in each remaining component and take \(r(x)=h_P(x)-h_P(x_C)\) on it, and \(r(x)=0\) on \(S\). This is a bounded integer function on the lattice. The support of \(g_j-\Delta_jr\) is contained in \(S\cup(S-e_j)\). Its extension to \(X\) consequently vanishes on \(Y\), giving (H.13). This proves the spatial cut equivalence; it does not depend on the choice of bounded correction used to define the height.

### 6.7. Reduction to deleting levels for stacks

For an arbitrary stack in Theorem B, define \(H\) as there. The height \(h_P(x_1,x_2,n)\) differs from \(H(n)\) by a uniformly bounded function. Section 6.4 computed the vertical flow between half-integer levels as the slab charge. Horizontal flow at a half-integer level is zero for every path because the compressed probe is invertible there; its lift varies at most by the two bounded endpoint corrections in (H.10). Moving a bounded distance from these points to lattice positions also changes the lift by a uniformly bounded amount by §6.2. Use \(H\) in the cut test, absorbing this error in its oscillation constant.

Suppose a spatial set \(S\) cuts the height with bound \(C_0\). Fix a vertical line and an interval \(I\) of length \(L\). Each of the disjoint intervals counted by \(\mathcal N_{C_0}(I)\) must contain a deleted point on that line: otherwise all its consecutive vertices lie in one component of the remaining graph and have oscillation \(>C_0\). A cube with base \(L\times L\) and vertical interval \(I\) therefore contains at least \(L^2\mathcal N_{C_0}(I)\) deleted points. This proves (5) without assuming that a given vertical line has zero-density intersection with \(S\).

Conversely assume (5). Delete level 0 and process each half-line starting from 0 in its outward order. After the previous deletion, take the first endpoint where the interval consisting of all levels since that deletion would have oscillation \(>C_0\); delete that endpoint. Stop on the half-line if no such endpoint exists. Each new deletion has a witness interval of oscillation \(>C_0\), the one just tested. Witness intervals are disjoint, since each ends at its deletion and the next starts afterwards. In any test interval \(I\), all the witnesses of its deletions lie wholly inside \(I\) except at most one for each half-line. Thus the number of deletions inside \(I\) is at most \(\mathcal N_{C_0}(I)+3\), including level 0. This proves zero uniform upper density of the set \(B\) of deleted levels. Each remaining adjacent interval has oscillation at most \(C_0\), by the endpoint rule. The set \(S=\mathbb Z^2\times B\) is then a spatial sparse cut. This finishes Theorem B. For example, in a uniformly recurrent charge word with unbounded interval sums, each candidate threshold has one violating finite interval whose pattern recurs in every sufficiently long block. Partition into disjoint such blocks to see that (5) fails. The obstruction is not merely non-vanishing of a mean.

## 7. A quadratic basis by multiscale cancellation of layer windings

We prove Theorem C. Take the Fourier transform in the two lattice directions within each layer, with \(t\in\mathbb T^2\), using normalized Haar measure. On a disk about \(t=0\), fix smooth unit local sections \(b_c(t)\) of the three analytic lines. On the punctured torus fix unit sections \(s_c(t)\) that, on a smaller punctured disk, take the form
\[
 s_c(t)=e^{ic\varphi}\,b_c(t),\qquad t=(r\cos\varphi,r\sin\varphi).
 \tag{Q.1}
\]
If the winding convention is reversed, use \(-\varphi\) for all three. To obtain (Q.1), a line bundle is trivial on the punctured torus (which retracts to a one-dimensional complex). Compare a smooth exterior section to \(b_c\) on the overlap annulus. The ratio has degree \(c\) up to the common orientation, and after removal of \(e^{ic\varphi}\) it admits a smooth real argument on the annulus. Use a radial cutoff of that argument to make the ratio exactly \(e^{ic\varphi}\) near the inner boundary and use that formula inside. This is the usual clutching description for the three finite-rank planar models; no cancellation has taken place at this step.

Outside a disk of radius \(r_0>0\) in that smaller disk, use the sections \(s_{c_n}(t)\) separately, one in each layer. Inside, \(B(t)\delta_n=b_{c_n}(t)\) in the \(n\)-th fibre is a smooth isometry onto the occupied fibre on \(\ell^2(\mathbb Z;\mathbb C^m)\). We build an \(\ell^2(\mathbb Z)\)-unitary \(U(t)\) on the punctured disk, matching \(e^{ic_n\varphi}\) on the \(n\)-th diagonal near \(r_0\). The occupied frame is \(B(t)U(t)\) there.

Use nested dyadic partitions \({\cal P}_k=\{[2^k j,2^k(j+1))\cap\mathbb Z:j\in\mathbb Z\}\) and radii \(r_k=r_0\,4^{-k}\), \(k\ge0\). By the inner edge of annulus \(k\), \(r_k\le r\le r_{k-1}\), the loop \(U(t)\) will have the form
\[
 V_k\big( e^{i\varphi}\Pi_{k,+}+e^{-i\varphi}\Pi_{k,-}
                   +1-\Pi_{k,+}-\Pi_{k,-}\big).
 \tag{Q.2}
\]
Here \(V_k\) is constant in \(t\), unitary and block diagonal in \({\cal P}_k\); \(\Pi_{k,\pm}\) are orthogonal projections in the same blocks. On a block \(I\) only the sign of \(\sum_{I}c_n\) can be present, and its dimension is \(|\sum_I c_n|\). The maintained estimate is
\[
 \alpha_k:=\sup_n\|(\Pi_{k,+}+\Pi_{k,-})\delta_n\|^2\le 2\beta_k .
 \tag{Q.3}
\]
At \(k=0\) take \(V_0=1\) and the positive and negative coordinate spans. The loop then agrees with (Q.1), including the degree-zero coordinates.

We describe the two operations on a block \(I\in{\cal P}_k\). The previous loop already has the form (Q.2) at scale \(k-1\); both child blocks sit in \(I\).

1. **Cancel opposite phases.** Pair as many positive and negative active dimensions as possible by any fixed isometry between equal-dimensional subspaces. On each paired sum use the matrix, in these identified coordinates,
\[
 \begin{pmatrix}
   \cos s\,e^{i\varphi} &-\sin s\\
   \sin s &\cos s\,e^{-i\varphi}
 \end{pmatrix},
 \qquad 0\le s\le\pi/2 .
\]
The scalar entries act as multiples of the identity on each matched dimension. This is unitary; it interpolates the two phases to a constant rotation. Leave the unpaired phases and the previously inactive complement unchanged. At the end there is one residual phase \(e^{\pm i\varphi}\) on a subspace \(E\) of dimension \(a=|\sum_I c_n|\), multiplied on the left by a constant unitary. The entire change, and both derivatives with respect to \(s,\varphi\), act before \(V_{k-1}\) only on the old active subspace.

2. **Spread the residual phase.** If \(0<2a\le |I|\), take the span of \(2a\) columns of the discrete Fourier matrix on the coordinate space of \(I\); its projection has diagonal \(2a/|I|\) at every coordinate. Its intersection with \(E^\perp\) has dimension at least \(a\). Choose an \(a\)-dimensional subspace \(F\) in that intersection. Then \(E\perp F\) and \(\|\Pi_F\delta_n\|^2\le2a/|I|\) at every site. On the **right** of the loop left after step 1, multiply by a rotation \(R_s\) in \(E\oplus F\) using any fixed isometry \(E\to F\), from the identity to a quarter-turn interchanging \(E\) and \(F\). The endpoint loop is a new constant unitary times \(e^{\pm i\varphi}\) on \(F\) and the identity on \(F^\perp\), since \(R_{\pi/2}^* E=F\). During the rotation both derivatives with respect to \(s,\varphi\) are bounded on \(E\oplus F\) and vanish on its orthogonal complement, apart from the fixed left factors. If \(a=0\) no phase remains. If \(2a>|I|\), leave \(E\) in place; its leverage at any coordinate is at most \(1\le2a/|I|\).

Run the first operation in the outer half of the annulus and the second in the inner half, with smooth radial parameters constant near their endpoints and with first derivative \(O(1/r_{k-1})\). The construction is block diagonal through the annulus and matches the loops at the two edges. Step 2 proves (Q.3) on all blocks. For a column \(\delta_n\), the first operation gives squared derivative bounds proportional to \(\alpha_{k-1}\); the second gives bounds proportional to \(\alpha_{k-1}+2\beta_k\), since \(E\) is in the old active subspace and \(F\perp E\). The term with \(\varphi\)-derivative uses that \(R_s\) preserves \(E\oplus F\), even when it does not preserve \(E\). For fixed angle all transitions are unitary block by block. With the polar-coordinate gradient and \(r_{k-1}/r_k=4\), this proves
\[
 \int_{r_k<|t|<r_{k-1}}\|\nabla_t(U(t)\delta_n)\|^2\,dt
                       \le C(\alpha_{k-1}+\beta_k).
 \tag{Q.4}
\]
All constants are independent of the block sizes and the label, because the operations are orthogonal sums of the same two-dimensional rotations. Likewise the column is supported on layers \(m\) of the same block as \(n\), hence \(|m-n|\le2^k\) on that annulus. Therefore
\[
 \int_{r_k<|t|<r_{k-1}}\ \sum_m |m-n|^2 |U(t)_{mn}|^2\,dt
                      \le C\, 2^{2k} r_{k-1}^2 .
 \tag{Q.5}
\]
Both series over \(k\) converge, by (6), (Q.3) in (Q.4), and by the chosen radii in (Q.5). The tails of the series bound the inner-disk integrals uniformly in the labels. The local frame \(B(t)\) and its derivatives are bounded, do not change layer indices, and add \(O(r_K^2)\) to the horizontal derivative squared integral on the disk of radius \(r_K\). The exterior frame has a fixed uniform smooth bound. If \(f_n(t)\) denotes the full \(n\)-th occupied column in this gauge, then \(f_n\in H^1(\mathbb T^2;\ell^2(\mathbb Z;\mathbb C^m))\): integrate by parts away from the puncture and let the shrinking-circle boundary term tend to zero by \(\|f_n(t)\|=1\). Thus no unproved extension across the puncture is assumed.

For every planar label \(a'\in\mathbb Z^2\), take the inverse Fourier transform of \(e^{-ia'\cdot t} f_n(t)\) and use centre \((a',n)\). For almost every \(t\) the columns form a complete orthonormal basis of the occupied fibre (unitary before the isometry); consequently pointwise synthesis is a unitary from \(L^2(\mathbb T^2;\ell^2(\mathbb Z))\) onto the range of the Fourier transformed projection. The Fourier basis in the first factor proves orthonormality and completeness of the stated Wannier vectors. There is no asymptotic dimension loss in passing to infinitely many annuli. Plancherel, (Q.4), and (Q.5) give the uniform centered quadratic moment.

To verify \(\mathsf U_2\), each vertical weighted tail is uniformly small: on the exterior of the disk of radius \(r_K\) all \(|m-n|\le2^K\), and the rest is bounded by the tail in (Q.5). For the horizontal weighted tails, write \(g_{n,j}=\partial_{t_j}f_n\) in \(L^2\). Multiply \(g_{n,j}\) by a smooth cutoff zero near the puncture, equal to 1 outside the disk of radius \(r_K\). By (Q.4) and the \(B(t)\) derivative estimate these cutoffs approximate \(g_{n,j}\) in \(L^2\) uniformly in \(n\) as \(K\to\infty\). For fixed \(K\), these cutoff functions of the derivatives have uniformly bounded \(H^1\) norms: only finitely many annuli enter, with smooth radial interpolants, uniform derivative bounds on the finite-dimensional rotations, and matching edge phases; the outside sections are taken from a fixed finite collection. Their Fourier tails are thus uniformly small. Parseval gives the horizontal quadratic tails of the Wannier columns from the two Fourier tails of \(g_{n,j}\). Combining coordinate tails gives \(\mathsf U_2\) for the full displacement, for instance by using the sup norm and partitioning according to the largest coordinate. Under the lattice-to-continuum cell embedding the same tail condition holds with the centres moved by a fixed cell offset, by the estimate in §2.2. This proves Theorem C.

## 8. Exact stacks with the same three mean Hall markers

### 8.1. The planar projectors and the two diagnostics

On \(\mathbb T^2\) use the two-orbital Qi–Wu–Zhang vector
\[
 d(q)=(\sin q_1,\sin q_2,1+\cos q_1+\cos q_2),\qquad v(q)=d(q)/|d(q)| .
\]
The squared gap satisfies
\[
        |d|^2=1+2(1+\cos q_1)(1+\cos q_2)\ \ge\ 1 .
\]
Set \(h_+(q)=(1-v(q)\cdot\sigma)/2\), \(h_-(q)=h_+(q_1,-q_2)\), and \(h_0=\operatorname{diag}(1,0)\). These are analytic rank-one projections in the same fibre. Real positivity of the squared gap and compactness give a complex strip on which the square root uses a single analytic branch. Shifting the Fourier contours gives uniformly exponential matrix entries for all three projections.

The north-pole preimages of \(v\) have \((q_1,q_2)=(0,0),(\pi,0),(0,\pi)\), with orientation signs \(+,-,-\); \((\pi,\pi)\) goes to the south pole. Thus the degree is \(-1\). With Fourier phase \(e^{-ix\cdot q}\), \(X_i=i\partial_{q_i}\). The Pauli multiplication rule gives, for \(h=(1+s\,v\cdot\sigma)/2\), \(s\in\{-1,1\}\),
\[
 2\pi i\int_{\mathbb T^2}\operatorname{tr}\bigl(h[[X_1,h],[X_2,h]]h\bigr)
                  \frac{dq}{(2\pi)^2}
      =\frac{s}{4\pi}\int_{\mathbb T^2}
                      v\cdot(\partial_1 v\times\partial_2 v)\,dq
      =s\,\deg(v).
 \tag{X.1}
\]
Here coordinate commutators mean the corresponding multiplication matrices in Fourier space. The planar flux convention of Theorem B has the same sign, as shown by the flux calculation in Appendix A. Consequently the charges are \(+1,-1,0\), respectively.

For either stack below \(P=\bigoplus_n h_{c_n}\) has trace one at each spatial lattice site, since the Fourier diagonal of each layer averages its rank-one trace. The occupied projection is exactly that of the gapped, exponentially local bounded operator \(I-2P\) below zero. For each pair \(i<j\) consider the normalized moving-cube trace of \(2\pi i\,P[[X_i,P],[X_j,P]]P\). Since \([X_3,P]=0\), both vertical-pair markers vanish identically. Formula (X.1) makes the in-plane marker the charge \(c_n\) in layer \(n\), so its moving-cube mean is the mean of the layer charges in its vertical interval. Thus a uniform vanishing interval average means all three pairings vanish for every invariant mean. The height, by §6.4, instead registers the accumulated charge, with a bounded error independent of the direction or position of the endpoints.

### 8.2. Same density and Hall means, distinct cubic localization

**Sparse same-sign stack.** Let \(c_n=+1\) at \(2^j\), \(j\ge1\), and \(c_n=0\) otherwise, in the positive half of the vertical axis. Every interval of length \(L\) has \(O(1+\log L)\) exceptional levels, uniformly in its location. Hence all three uniform Hall averages are zero but partial sums are unbounded and no exponential basis exists. Deleting the exceptional levels leaves constant height on the remaining intervals. Thus the bulk class vanishes; for every \(w\) with the divergent integral \(I_v\), Theorem A gives a full-density basis with \(M_w<\infty\) and \(\mathsf U_3\), for example \(w=1+r^3\). This is a full limiting count statement and does not prescribe one label at each site for that cubic basis.

**Recurrent substitution stack.** Use the substitution
\[
           \varsigma(+)=+++-,\qquad \varsigma(-)=+--- .
 \tag{X.2}
\]
For a definite bilateral sequence, take the nested words \(\varsigma^j(-)\,|\,\varsigma^j(+)\) with the boundary between levels \(-1\) and \(0\). The left word is a suffix of the next left word and the right one a prefix of the next right word. This is the centre limit of the length \(4^{j+2}\) words \(\varsigma^{j+2}(+)\): the two central \(j+1\)-blocks are both \(\varsigma^{j+1}(+)\), whose last and first \(j\)-blocks at that boundary are \(\varsigma^j(-)\) and \(\varsigma^j(+)\). Every aligned \(j\)-tile of the bilateral sequence has length \(4^j\) and charge \(+2^j\) or \(-2^j\), by (X.2) and induction. A letter at any site can therefore be generated by its finite base-four address, starting on the positive side with \(+\), on the negative side with \(-\). Appendix B gives an exact replay.

Any interval of integer length \(L\) consists of at most four complete tiles of length \(4^{\lfloor\log_4 L\rfloor}\), together with at most six complete smaller tiles per successive scale from the two partial ends. Adding absolute charges gives at most \(10\sqrt L\), uniformly over the translated interval. This proves the zero uniform Hall means and gives \(\beta_k\le10\cdot2^{-k/2}\), so Theorem C constructs the full occupied orthonormal basis with \(\mathsf U_2\), at exactly one centre per site.

On the other hand every interval of length \(3\cdot4^j\) contains a complete \(j\)-tile together with its preceding vertex. The accumulated height changes by \(2^j\) in magnitude across that tile. Given any \(C_0\), choose \(j\) with \(2^j>C_0\) and partition arbitrarily long intervals into disjoint blocks of length \(3\cdot4^j\). Equation (5) fails for that threshold by a positive lower bound on the relative number of witnesses. Therefore \(o_{\rm bulk}(P)\ne0\). Theorems A–B rule out a full-density orthonormal basis with \(\mathsf U_3\), and even a full-density Riesz basis with \(\mathsf L_3\) (use \(w=1\)). They also rule out an exponential orthonormal basis. In contrast they do not exclude a full-density basis with a **bare bounded cubic moment** and no control of its uniform tails.

| Stack | Diagonal trace and directional mean Hall data | Exponential basis | \(\mathsf U_3\) basis at full count | \(\mathsf U_2\) basis at full count |
| --- | --- | --- | --- | --- |
| Powers-of-two positive layers | One per site, all three mean markers zero | No | Yes | Yes, since \(\mathsf U_3\) implies \(\mathsf U_2\) |
| Substitution layers | One per site, all three mean markers zero | No | No | Yes, with exactly one centre per site |

### 8.3. Exact continuum embedding and the need for lower occupancy

For the continuum realizations of both stacks, choose smooth normalized \(\phi_{n,j}\) within each cell, translations of finitely many disjoint radial shell-supported test functions about the same cell midpoint. They are orthonormal, including across different orbitals \(j\), and have the same cell midpoint as each first moment. The block isometric embedding \(J_0\delta_{n,j}=\phi_{n,j}\) gives \(P=J_0p J_0^*\) with a jointly continuous exponentially bounded kernel. Its range and density are exact images, and \(J_0^*X_iJ_0\) is lattice position plus the same cell offset for each orbital. The cellwise trace of the continuum \(P[[X_i,P],[X_j,P]]P\) equals that of the corresponding lattice expression: for commuting positions this is the commutator of the two compressed positions, since the terms \(PX_iX_jP-PX_jX_iP\) cancel. The identity can be verified in individual cell blocks using the kernel bounds and the finite moments of the cell shapes, without treating unbounded positions as bounded operators. The discarded partial cells in any cube contribute \(O(L^{d-1})\) by the uniform local bounds. The norm transfers of §2.2 preserve the limiting count condition, localization and the stated obstructions. This proves the same mean-marker and basis results in the continuum, without assuming a scalar differential realization.

For the distinct vacuum example take \(p=h_+\) on level zero and zero on every other level. Let \(b\) be the stack with \(h_+\) on all nonnegative levels and zero below. Both are exponential projections, and \(b=p+S_3 b S_3^*\) is an orthogonal sum, where \(S_3\) shifts one layer up. Hence \([p]=[b]-[S_3 b S_3^*]=0\) in the **uniform** ambient Roe algebra. Nonetheless every vector of its range is supported on the plane; restriction of a hypothetical 3D exponential Wannier basis to that plane gives an exponential planar basis with centres projected horizontally (the horizontal distance is no greater than the original one). The planar count bound follows from §2.3. This is impossible by the planar flux-index obstruction [Bols, Theorem 2.3]. For this example the intrinsic occupied plane, not the surrounding vacuum, carries the invariant. It is not a counterexample to Theorem A since (1) fails.

## 9. Relationship to prior work and limitations

**Locality and occupied-space stabilization.** The continuum-to-cell step is a compression built directly from a projection's local trace and its off-diagonal kernel. It is an exact unitary on the occupied spaces, not a finite-volume or Hamiltonian truncation. In two dimensions [MMP] describe the continuum Chern problem and prove a reverse localization implication; [Bols] gives the arbitrary-density planar lattice equivalence. [Lu–Stubbs](https://link.springer.com/article/10.1007/s00205-026-02242-z) upgrade algebraic localization in their continuum setting once an \(s>5/2\) basis exists, in the convention of weight \(\langle x-z\rangle^{2s}\). Localized partial isometries and ordinary Roe obstructions already appear in [Ludewig–Thiang](https://arxiv.org/pdf/2204.12895), especially Proposition 3.4 and Theorem 3.6, and [Rossi–Panati](https://arxiv.org/abs/2407.14235). Stable-rank cancellation is classical [Warfield](https://msp.org/pjm/1980/91-2/pjm-v91-n2-p20-s.pdf); the point of §3 is to realize its free summands inside the positively occupied space before canceling, rather than assuming cancellation for every projection or adding occupied bands. Similarly §4 concerns the uniform **squared column** tail, not a replacement justified solely by strong operator convergence. Finite-block lower-norm localization has precedents in [Lindner–Seidel, Proposition 6](https://arxiv.org/pdf/1401.1300) and [Špakula–Willett, Proposition 7.6](https://arxiv.org/pdf/1408.0678), and same-centre truncation and polar normalization in [Bols, §7]. The remote-packet rotation has antecedents in [Bourgain](https://doi.org/10.1016/0022-1236%2888%2990033-X). The use of a one-sided critical column bound, and the separate completeness test, should be distinguished from global norm-convergent truncation. No assertion is made about an exponential basis for every prescribed full-count list.

For continuum projections, [Rossi and Panati, Theorem 2.8](https://arxiv.org/abs/2407.14235) prove that sufficiently strong algebraic localization forces triviality in the ordinary Roe algebra. The uniform Roe classes and critical column-tail criteria here are different.

**The coarse invariant.** [Fanning–Aktas](https://arxiv.org/pdf/2609.06305v1), especially their low-rank computations and associated filtration, already compute stable uniform Roe groups for these lattices. The graded group is not a substitute for identifying the compressed position-probe determinant on a given projector. That identification uses the established dual Bott descent and records the actual diagonal edge and spectral flow. It differs from a finite-dimensional Bloch Chern computation in three directions, or from matching only the three directional volume averages. The spectral localizers of [Schulz-Baldes–Stoiber](https://arxiv.org/abs/2004.13092v2) concern in particular weak invariants and semifinite index pairings. Here the translated bounded operator is compressed with the given \(p\); the diagnostic is its *lift* through position space, not one numerical spectral signature.

A direct aperiodic precedent is Yuezhao Li, [*Robustness of Topological Phases on Aperiodic Lattices*](https://doi.org/10.1007/s11040-026-09547-1), Math. Phys. Anal. Geom. **29**, 16 (2026), §§3.2.1–3.2.3 and 4.1–4.2. Li constructs position spectral triples for ordinary Roe algebras of Delone sets and factors the groupoid strong index pairing through the real \(K\)-theory of the ordinary Roe algebra (Theorem 4.1). He discusses uniform Roe algebras separately in §3.2.3. For the product stacking map of §4.2, the stacked classes map to zero in ordinary Roe \(K\)-theory and have vanishing strong position pairing (Lemma 4.9 and Theorem 4.10). This is a precedent for position-space \(K\)-theory and for the distinction between strong and stacked weak classes. The observable and conclusions here are different: the translated compressed-probe determinant gives a height for a uniform Roe class modulo the diagonal, with a sparse-deletion equivalence and a separate construction of bases satisfying \(\mathsf U_2\).

**Geometric and trace-null ideals.** The geometric ideal framework is due to [Chen–Wang](https://www.sciencedirect.com/science/article/pii/S0022123604001132) and developed in [Wang–Zhang](https://arxiv.org/pdf/2301.04921), including Propositions 4.6 and 4.9. [Elliott–Li–Niu–Zhang, Remark 4.6](https://arxiv.org/pdf/2605.01053v2) use the ideal annihilated by all traces in the square-norm sense. It is \(J\) here: fixed nonzero diagonal-times-shift terms have zero trace by conjugation by lattice characters, and trace restrictions to the diagonal are exactly invariant means. Their strict-comparison theorem also provides an abstract subequivalence route when the trace inequalities are strict. Related ultrarank results of [Guo–Qian–Wang](https://arxiv.org/html/2611.34387v1) concern ghost and geometric ideals for coarse disjoint unions of finite spaces. We do not claim novelty for the ideal, its geometric quotient or strict comparison. The results here identify the obstruction to actual full-density bases under uniform critical tails, realize the omitted class *inside* the original projection, and give the spatial cut condition.

**Layer gauges and examples.** Opposite Chern winding cancellation in a periodic occupied bundle has a long history; see [Soluyanov–Vanderbilt](https://arxiv.org/abs/1201.5356). [Becker–Tao–Yang](https://arxiv.org/abs/2505.01999) and [their three-dimensional work](https://arxiv.org/abs/2610.19195v1) concern periodic composite Wannier functions and pointwise decay. Both the planar Dirac model [Qi–Wu–Zhang](https://arxiv.org/pdf/cond-mat/0505308) and controlling primitive substitution discrepancies by subleading eigenvalues [Adamczewski](https://adamczewski.perso.math.cnrs.fr/article_tcs.pdf), [Durand–Host–Skau](https://arxiv.org/abs/0807.3621) are prior ingredients. In §7 the winding cancellations occur on nested blocks of layers of unbounded size, and the rotations control vertical displacement simultaneously with horizontal derivative energy. Only two directions are translation covariant in the resulting basis. The charge intervals in §8 verify the claims for the displayed projections, not an assertion about all layered Hamiltonians at a bare moment.

The density assumption is a uniform lower trace per volume; it does not require a limit, statistical homogeneity, or a nonzero finite-sample boundary gap. The continuum hypotheses concern exponential kernels; the embedded examples are not asserted to be spectral projections of scalar differential Hamiltonians. The paper treats no mobility-gap substitute, antiunitary-symmetry-preserving classification, arbitrary prescribed list criterion at full density, or Parseval frame theorem. The critical results require the uniform column conditions of (4), and the quadratic sufficient result is only for the layer model satisfying (6). We do not infer a general three-dimensional classification at either the bare second or bare third moment. Zero directional Hall means alone do not decide exponential or full-density critical-tail localization.

### References used by label

- [LW] K. Li and R. Willett, [*Low-dimensional properties of uniform Roe algebras*](https://arxiv.org/pdf/1705.01290), J. Lond. Math. Soc. **97** (2018), 98–124, Remark 2.5 for stable rank two; Theorem 2.2 for the failure of unrestricted stable rank one.
- [Kas] G. G. Kasparov, [*Equivariant KK-theory and the Novikov conjecture*](https://geodesic.mathdoc.fr/item/IM_1988__91_3_143536/), Invent. Math. **91** (1988), 147–201, §6 (Euclidean Dirac and dual Bott elements).
- [Barlak] S. Barlak, [*On the spectral sequence associated with the Baum–Connes conjecture for \(\mathbb Z^n\)*](https://arxiv.org/pdf/1504.03298v2), §1 and Proposition 1.4, including the mapping-torus cofiltration. See also [Voigt, §2](https://eprints.gla.ac.uk/73807/7/73807.pdf) for one-dimensional translation descent and its Euclidean product construction.
- [Kuiper] N. H. Kuiper, [*The homotopy type of the unitary group of Hilbert space*](https://doi.org/10.1016/0040-9383%2865%2990067-4), Topology **3** (1965), 19–30.
- [Ph] J. Phillips, [*Self-adjoint Fredholm operators and spectral flow*](https://doi.org/10.4153/CMB-1996-054-4), Canad. Math. Bull. **39** (1996), 460–467. The finite-window convention here counts crossings into the nonnegative spectrum positively.
- [MMP] G. Marcelli, M. Moscolari and G. Panati, [*Localization of generalized Wannier bases implies Chern triviality in non-periodic insulators*](https://doi.org/10.1007/s00023-022-01232-7), Ann. Henri Poincaré **24** (2023), 895–930.
- [Bols] A. Bols, [*Localization dichotomy for Hall insulators on the lattice*](https://arxiv.org/pdf/2610.08278v1), Theorem 2.3, preprint. The theorem supplies the planar nonlocalizability used for the vacuum example, not the higher-dimensional proof.
- [ASS] J. E. Avron, R. Seiler and B. Simon, [*Charge deficiency, charge transport and comparison of dimensions*](https://arxiv.org/abs/physics/9803014), Comm. Math. Phys. **159** (1994), 399–422. The relative-projection formula and winding calculation are used in Appendix A with its explicit orientation.

## Appendix A. Planar flux sign and uniform trace

Put \(\partial_j B=i[X_j,B]\) and \(D_L=Q_L(b)\cap\mathbb Z^2\). For an exponential planar projection the sign comparison is
\[
 k=-2\pi i \lim_{L\to\infty}\frac1{L^2}
       \operatorname{Tr}\!\left(\chi_{D_L}p[\partial_1p,\partial_2p]\chi_{D_L}\right)
                                                               \tag{A.1}
\]
uniformly in \(b\). Here are details to avoid interchanging a moving square and a pointwise thermodynamic limit. The flux method and area identity are classical [ASS]. We include the computation for the sign and uniformity used in §8. The commutator with \(U_a\) is compact by truncation, and a change of \(a\) changes the phase by a compact diagonal difference. The difference \(p-U_apU_a^*\) belongs to \(\mathfrak S_3\): for a fixed shift \(h\) the absolute phase difference is bounded by \(C\min(1,(1+|h|)/|n-a|)\), whose cubed lattice sum is \(O((1+|h|)^2)\), and the blocks of the shift decay exponentially in \(h\). Thus
\[
                   k=\operatorname{Tr}(p-U_apU_a^*)^3.
\]
Indeed for projections \(p,q\), \(p-q\) anticommutes with \(1-p-q\) whose square is \(1-(p-q)^2\), pairing all nonzero eigenvalues other than \(\pm1\) with their negatives. For \(q=U_apU_a^*\), the \(+1\) and \(-1\) multiplicities count respectively the cokernel and kernel of the compressed flux.

The cubic trace is a sum of \(\operatorname{tr}(p_{xy}p_{yz}p_{zx})\) times
\(J_a(x,y,z)=\prod_{\rm cyc}(1-U_a(x)\overline{U_a(y)})\).
For \(d_0=1+|y-x|+|z-x|\), this factor is bounded by \(C\min(1,d_0^3/|a-x|^3)\), integrable in \(a\) and summable in \(x\) for fixed displacements. Its integral over the full plane is
\(2\pi i (y-x)\wedge(z-x)\), with \(v\wedge w=v_1w_2-v_2w_1\). In fact expansion gives \(2i\) times the cyclic sum of the wedges of the unit directions. With \(r_x(a)=|a-x|\), the corresponding two-form after division by \(2i\) is \(d(r_x-r_z)\wedge d(r_y-r_z)\). Stokes on a large circle gives \(\pi(x-z)\wedge(y-z)\) in the limit by \(r_x(Re_\theta)=R-e_\theta\cdot x+O(R^{-1})\) and its angular derivative; small circles around singularities give zero in the limit.

Average the trace in \(a\) over \(Q_L(b)\). For fixed displacements and \(v=a-x\), the relative number of lattice points where the indicators of \(Q_L(b)\) at \(x+v,x\) differ is at most \(C\min(1,(1+|v|)/L)\) for \(L\ge1\). Dominated convergence with the integrable bound for \(J\), then the exponential displacement bounds, permits replacing the first indicator by the second with \(o(1)\) normalized error uniformly in \(b\). The full-plane area identity and multiplication of the two commutator matrices now give (A.1). In a planar translation-invariant layer its diagonal is the Fourier average of the same matrix product; using \(\partial_i=i[X_i,\cdot]\) recovers (X.1).

## Appendix B. Reproducing the stack data

The code block below can be saved without the fences and run with Node.js. It computes the squared-gap identity as a polynomial, checks the discrete signs in the degree computation, and compares bilateral base-four addressing with the nested substitutions. It checks the aligned-tile witness for every residue modulo the indicated finite powers of four. These finite checks are only replays of the data and identities; the proofs of the discrepancy bound, every-scale witness, pointwise unitary construction, spectral-flow identification and infinite-dimensional basis results are in §§6–8. The occupied projection is specified by the Fourier multiplier \(h_{c_n}\) for every layer, with no fitting or finite-volume approximation.

```javascript
/* Exact replay of the tests in §8. Run: node wannier-stack-certificate.js
   No dependencies or floating-point numerical spectral calculations.
   The operator and all-scale claims are proved in the text. */
(() => {
"use strict";
const check=(ok,msg)=>{if(!ok)throw new Error(msg);};
const abs=n=>n<0n?-n:n;
const eq=(a,b)=>a.length===b.length&&a.every((x,i)=>x===b[i]);

// Polynomial coefficients, in slots [3*i+j] for a^i b^j.
const mono=(i,j,v=1n)=>Array.from({length:9},(_,k)=>k===3*i+j?v:0n);
const add=(p,q)=>p.map((x,i)=>x+q[i]);
const mul=(p,q)=>{
  const r=Array(9).fill(0n);
  for(let i=0;i<9;i++)for(let j=0;j<9;j++)if(p[i]&&q[j]){
    const a=Math.floor(i/3)+Math.floor(j/3), b=i%3+j%3;
    check(a<3&&b<3,"polynomial degree"); r[3*a+b]+=p[i]*q[j];
  }
  return r;
};
const one=mono(0,0), a=mono(1,0), b=mono(0,1);
const mass=add(add(one,a),b);
const gap=add(add(add(one,mono(2,0,-1n)),add(one,mono(0,2,-1n))),mul(mass,mass));
const factor=add(one,mul(add(one,a),add(one,b)).map(x=>2n*x));
check(eq(gap,factor),"factorization of squared gap");
const signs=[];
for(const x of [1n,-1n])for(const y of [1n,-1n]){
  const z=1n+x+y; check(z!==0n,"pole is regular and mass nonzero");
  if(z>0n)signs.push(x*y);
}
const degree=signs.reduce((s,x)=>s+x,0n);
check(eq(signs,[1n,-1n,-1n])&&degree===-1n,"north-pole preimages");
check(-degree===1n&&degree===-1n,"negative band and reflection");

// Left word on -4^j,...,-1; right word on 0,...,4^j-1.
const im=[[1n,-1n,-1n,-1n],[1n,1n,1n,-1n]];
const substitute=s=>im[s===1n?1:0];
const pow4=j=>4n**BigInt(j);
const positiveAt=(n,s)=>{
  const digits=[];
  for(let q=n;q;q/=4n)digits.push(Number(q%4n));
  for(let j=digits.length-1;j>=0;j--)s=substitute(s)[digits[j]];
  return s;
};
const charge=n=>{
  n=BigInt(n);
  if(n>=0n)return positiveAt(n,1n); // missing leading zeros preserve +
  // Mirrored base-4 address, with missing leading threes preserving -.
  const digits=[];
  for(let q=-1n-n;q;q/=4n)digits.push(3-Number(q%4n));
  let s=-1n;
  for(let j=digits.length-1;j>=0;j--)s=substitute(s)[digits[j]];
  return s;
};
const word=(s,j)=>{let w=[s]; for(let k=0;k<j;k++)w=w.flatMap(substitute);return w;};
const sum=x=>x.reduce((t,a)=>t+a,0n);
const sparse=n=>{n=BigInt(n);return n>=2n&&(n&(n-1n))===0n?1n:0n;};
for(const s of [-1n,1n])check(sum(substitute(s))===2n*s,"one-step charge recurrence");
check(im[0][3]===-1n&&im[1][0]===1n,"left/right nesting");
for(let j=0;j<=5;j++){
  const N=Number(pow4(j)), l=word(-1n,j), r=word(1n,j);
  check(l.length===N&&r.length===N,"tile length");
  check(sum(l)===-(2n**BigInt(j))&&sum(r)===2n**BigInt(j),"tile charge");
  for(let i=0;i<N;i++){
    check(charge(BigInt(i-N))===l[i],"left address");
    check(charge(BigInt(i))===r[i],"right address");
  }
  // Every test interval of length 3*4^j must contain an aligned full tile
  // and the preceding vertex; check the possible offsets modulo 4^j.
  const NN=BigInt(N);
  for(let b=0n;b<NN;b++){
    const t=((b+1n+NN-1n)/NN)*NN;
    check(b<=t-1n&&t+NN-1n<b+3n*NN,"interval witness");
  }
}
for(let j=1;j<=12;j++){
  const p=2n**BigInt(j);
  check(sparse(p)===1n&&sparse(-p)===0n,"sparse powers");
  if(j>1) check(sparse(p+1n)===0n&&sparse(p-1n)===0n,"neighbouring levels");
}
// Finite agreement check of the analytic discrepancy bound. The proof of
// that bound for all intervals is the tiling in §8.2, not this iteration.
const prefix=[0n];
for(let i=-256;i<256;i++)prefix.push(prefix.at(-1)+charge(i));
for(let b=0;b<512;b++)for(let e=b+1;e<=512;e++){
  const s=abs(prefix[e]-prefix[b]);
  check(s*s<=100n*BigInt(e-b),"discrepancy smoke test");
}
const out="Exact stack checks PASS: planar charges +1,-1,0; nested bilateral substitution and slab witnesses";
if(typeof console!=="undefined")console.log(out);
return {out,degree:String(degree),tileChecks:"orders 0 to 5",charges:[1,-1,0]};
})();
```
