# Exponential clustering and analytic pressure in the one-dimensional repulsive Bose–Hubbard model

Felix Dongting Fei · December 17, 2026

## Abstract

The open and periodic grand-canonical Gibbs states of the one-dimensional repulsive Bose--Hubbard model have the same locally normal bulk limit at every positive temperature. The limit clusters exponentially for bounded local observables, and the pressure is real analytic in inverse temperature, hopping, on-site repulsion and chemical potential. An exact transfer operator on histories of individual bonds is Hilbert--Schmidt at all temperatures. A charged boundary estimate separates its physical sector from every nonzero winding sector.


## Statement
For an open interval or cycle \(I\) with the nearest-neighbor edge set \(\mathcal E_I\), let
\[
 H_I=\sum_{x\in I}\left(\frac U2 n_x(n_x-1)-\mu n_x\right)
       -J\sum_{\{x,y\}\in\mathcal E_I}(a_x^\dagger a_y+a_y^\dagger a_x)
\]
on the tensor product of single-site boson Fock spaces. Fix \(U,J,\beta>0\) and \(\mu\in\mathbb R\), and write \(Z_I=\operatorname{Tr}e^{-\beta H_I}\).
**Theorem.**

Open and periodic normalized Gibbs expectations converge in the bulk to the same locally normal, translation-invariant state \(\omega\). For bounded local observables \(B,C\) lying in disjoint intervals of fixed lengths whose distance is \(d\), there are \(c>0\) and \(A<\infty\) such that
\[
 |\omega(BC)-\omega(B)\omega(C)|\le A\|B\|\|C\|e^{-cd}.
\]
Moreover \(p=\lim_{|I|\to\infty}(\beta |I|)^{-1}\log Z_I\) is real analytic in \((\beta,U,J,\mu)\) on the stated open parameter domain.

The case \(J=0\) is a product state. We do not use an extension across \(J=0\), uniqueness among arbitrary KMS states, or equivalence with canonical limits.
Tong, Kuwahara and Gong [3, §8] ask for an all-temperature analogue of Araki's theorem [1] for bosonic chains. The theorem gives clustering and pressure analyticity for the uniform nearest-neighbor repulsive Bose--Hubbard chain. It differs from the high-temperature cluster estimates of [3, 2] and small-hopping analyticity of [4]. Park and Yoo also establish all-temperature uniqueness for their class of one-dimensional systems; uniqueness in a general Gibbs-state class is not the assertion here. Sekine [5] obtains all-temperature local-number bounds and KMS accumulation under a low-activity gap, a conclusion distinct from exponential spatial clustering and analytic pressure for all finite chemical potentials.

## Occupation cutoffs
For a finite graph, compress creation and annihilation operators to site occupations \(0,\ldots,Q_x\). Ordinary hopping and the pair term \(a_x^\dagger a_y^\dagger+a_xa_y\) both have quadratic form absolute value bounded by \(\langle n_x+n_y+1\rangle\); for the pair use Cauchy--Schwarz on \(a_x\psi\) and \(a_y^\dagger\psi\). This bound also holds without the cutoff and uniformly in mixed cutoffs. For bounded weighted degree and a fixed choice of coefficients the onsite quadratic term therefore gives
\[
 H\ge \tfrac U4\sum_x n_x^2-C|I|.
\]
The interaction has relative form bound zero against the onsite quadratic form, and finite occupation vectors are a form core. The form domain embeds compactly on each finite graph. By the min--max principle and product summability, \(\log\operatorname{Tr}e^{-\beta H}\le C'|I|\), uniformly in the cutoffs. With ordinary hopping, the vacuum is an eigenvector of energy zero, giving the partition function lower bound one. This last lower bound is needed only for ordinary hopping.

As all \(Q_x\to\infty\), form-core Ritz approximation gives eigenvalue convergence and strong convergence of the embedded heat operators. The uniform diagonal comparison gives summable eigenvalue majorants for the heat traces on every fixed graph, so their traces converge. Positive operators converging strongly with convergent traces converge in trace norm: use finite-rank compression on a sufficiently large spectral subspace of the limit and bound cross-block terms by the geometric mean of the diagonal traces. We will apply this also to graphs doubled to represent squares of transfer kernels, including distinct cutoffs in the two copies.

## Transfer on bond histories
Let \(\mathcal H\) consist of the empty history and ordered lists \(0<t_1<\cdots<t_m<1\) with marks \(\sigma_j=\pm1\). Use the measure \(\nu\) with unit mass on the empty history, Lebesgue measure on each simplex and counting measure on the marks. Its total mass is \(\exp(2)\). Write \(m(a)\) for the length and \(w(a)\) for the sum of marks of a history \(a\).

At a site with left history \(a\) and right history \(b\), a plus mark on the left raises occupation and a plus mark on the right lowers it; minus marks do the opposite. Define \(K(a,b)\) as the single-site trace obtained by interleaving these events in chronological order, with diagonal factors \(e^{-\beta(t_{j+1}-t_j)V(n)}\), \(V(n)=Un(n-1)/2-\mu n\), and the indicated ladder operators at the events. Multiply the trace by \((\beta J)^{(m(a)+m(b))/2}\). The same definition with the cutoffs gives \(K_Q\). The trace is nonzero precisely when \(w(a)=w(b)\) in the uncut case: take a sufficiently high initial occupation to realize any zero-net sequence. Operators in that sector will be denoted \(K_w\).

At finite cutoff this is the Dyson expansion of the ordinary hopping model. Interleaving bond histories partitions the global ordered simplex up to null sets, and each half bond weight occurs twice. Thus no extra factorial or orientation factor is present. Let \(e\) be the indicator of the empty history. We will obtain
\[
 Z_{\mathrm{open},L}=\langle e,K^L e\rangle,\qquad
 Z_{\mathrm{per},L}=\operatorname{Tr}K^L\quad(L\ge3).
\]
The lower limit avoids conventions for cycles of length less than three.

### Hilbert--Schmidt bound
The square of \(K_Q(a,b)\) uses two copies of the same single-site trace. Both copies see the same orientation in each shared history. Consequently a shared event raises or lowers both occupations, with one factor \(\beta J\) per event. Summing the two history channels therefore gives the exact identity
\[
 \|K_Q\|_{\mathrm{HS}}^2
 =\operatorname{Tr}\exp\!\left[-\beta\left(V(n_1)+V(n_2)
                   -2J(a_1^\dagger a_2^\dagger+a_1a_2)\right)_Q\right].
\]
In particular the doubled operator has pair terms, not ordinary hopping. §2 bounds the right side. Cutoff paths increase monotonically; dominated convergence for their squares yields \(K_Q\to K\) in Hilbert--Schmidt norm. The trace identities now follow by trace convergence and Hilbert--Schmidt convergence of the transfer products. The cyclic trace formula for the integral kernels follows by pairing two Hilbert--Schmidt factors and integrating intermediate kernels; at cutoff and for nonnegative kernels the integrals can also be interchanged by Tonelli.

Every \(K_w\) is a compact positivity-improving operator. Its spectral radius \(r_w\) is positive: restrict to histories with \(|w|\) marks of one sign (the empty atom if \(w=0\)), and use one sufficiently high common initial occupation to bound the kernel below on the square of this positive-measure set. By the compact positive-kernel Perron theorem, \(r_w\) is algebraically simple with positive left and right eigenvectors, and all other eigenvalues have strictly smaller modulus. This requires no self-adjointness.

## Bounded block observables
For a bounded operator \(B\) on a contiguous block of \(m\) sites insert \(B\) at time zero, keep the two external histories, and integrate all internal histories. Denote the resulting kernel at cutoff \(Q\) by \(K_B^Q\). It need not be nonnegative. Its squared Hilbert--Schmidt norm is the doubled trace
\[
 \operatorname{Tr}\left[(B_Q\otimes \overline{B_Q})e^{-\beta H_{\rm dbl,Q}}\right].
\]
The two copies have independent ordinary internal hopping, while shared external histories give paired creation and annihilation across each corresponding boundary site. As in §3, interleaving gives precisely one weight \(\beta J\) per shared event. The same formula for mixed scalar products uses the two distinct cutoffs and the corresponding two insertions. Complex conjugation is entrywise in the occupation basis and is confined to the second copy. In particular no bound on the entrywise absolute value of \(B\) is used.

The doubled graph has \(2m\) sites and bounded weighted degree. The trace is bounded in absolute value by \(\|B\|^2Z_{\rm dbl,Q}\). Trace norm convergence from §2, together with strong convergence of compressed bounded insertions, proves that the norms and mixed scalar products all converge to the same finite doubled trace. Thus \(K_B^Q\) is Cauchy in Hilbert--Schmidt norm. Its limit \(K_B\) satisfies \(\|K_B\|_{\mathrm{HS}}\le C_m\|B\|\), and \(\|K_{B_j}\|_{\mathrm{HS}}\to0\) if a uniformly bounded sequence \(B_j\) tends strongly to zero, by the same doubled trace. The thermal trace with a block insertion is the corresponding transfer product with \(K_B\) replacing that block. These identities hold first at cutoff by Dyson expansion and then in the limit by convergence of the factors and heat traces. Two disjoint blocks can be replaced separately. No gauge invariance is assumed for the individual insertions.

## Uniform separation of winding sectors
Let \(S|n\rangle=|n+1\rangle\), and for \(w\ge1\) insert \(B=(S^w)_1((S^\dagger)^w)_L\) in an open chain. In the occupation cutoff use compressed shifts, which have norm at most one and the exact same charges. For \(\kappa>0\), let \(G=\exp(\kappa\sum_{x=1}^L xn_x)\) in the finite cutoff. Then \(GBG^{-1}=e^{-\kappa w(L-1)}B\), and
\[
 \operatorname{Tr}(Be^{-\beta H})
 =e^{-\kappa w(L-1)}\operatorname{Tr}(Be^{-\beta GHG^{-1}}).
\]
The Hermitian part of the tilted Hamiltonian is \(H(J\cosh\kappa)\), since the two hopping directions have factors \(e^\kappa,e^{-\kappa}\). Its other part is skew-adjoint. Lie's product formula and Schatten Hölder give
\[
 \|e^{-\beta GHG^{-1}}\|_1
 \le \operatorname{Tr}e^{-\beta H(J\cosh\kappa)}.
\]
Indeed each skew part factor of the product approximation is unitary, and each of its \(m\) Hermitian factors has Schatten \(m\)-norm with \(m\)-th power given by the right side. These arguments take place at finite cutoff, so no unbounded similarity is used.

For \(F_Q(J)=\log Z_{\mathrm{open},L,Q}(J)\) and \(0\le J'-J\le1\), convexity bounds \(F_Q(J')-F_Q(J)\) by
\((J'-J)[F_Q(J+2)-F_Q(J+1)]\le A L(J'-J)\).
The last inequality follows from the uniform linear-in-volume trace bound and the vacuum lower bound. Choose a fixed small \(\kappa\) so \(J\cosh\kappa-J\le1\) and \(A J(\cosh\kappa-1)\le\kappa/2\). Thus the normalized endpoint correlation is at most \(e^{\kappa w}e^{-\kappa L/2}\), uniformly in cutoff, and this bound passes to the uncut chain. Negative winding is treated by swapping the shifts and reversing the gauge tilt.

In transfer variables the charged numerator is
\(\langle \ell_w,K_w^{L-2}v_w\rangle\).
The two endpoint vectors are square integrable by §4 and the empty atom outside each endpoint. They are strictly positive almost everywhere on \(\mathcal H_w=\{a:w(a)=w\}\): at the left the external shift raises occupation by \(w\), compensating a net outgoing decrease \(w\), and at the right the inverse shift compensates the incoming increase. Sufficiently large initial occupation realizes each individual history. Each endpoint numerator is therefore asymptotic to \(c_w r_w^{L-2}\) with \(c_w>0\). The open partition function is asymptotic to \(c_0 r_0^L\) with \(c_0>0\). Taking \(L\)-th roots in the charged bound proves
\[
 r_w\le e^{-\kappa/2}r_0 \quad(w\ne0).
\]
There is consequently a simple isolated dominant eigenvalue \(r_0\) of the full \(K\). Let \(P\) be its Riesz projection. Compact spectral theory gives \(r_0^{-n}K^n=P+O(e^{-cn})\) in operator norm for some \(c>0\). The same bound holds in trace norm for \(n\ge2\), by factoring \((K-r_0 P)^2\) as a fixed trace-class operator.

## Bulk limits and analytic pressure
The empty history is an atom in the sector \(w=0\) and has positive overlap with both Perron eigenvectors. Thus the open partition function is asymptotic to \(r_0^L\langle e,Pe\rangle\), and the cyclic partition function to \(r_0^L\), using \(\operatorname{Tr}P=1\). For a fixed block of length \(m\), replacing both long exterior products by \(P\) gives the same normalized expectation in the two limits. Explicitly, write \(P=v\langle u,\cdot\rangle\), with \(\langle u,v\rangle=1\). Both limits are \(r_0^{-m}\langle u,K_Bv\rangle\). Positivity and consistency pass from finite-volume states, and continuity on uniformly bounded strongly null sequences follows from §4, proving local normality.

For two blocks replace the intervening product of \(d-1\) transfers by \(r_0^{d-1}P\). Since \(P\) is rank one, the normalized expression for this term factors as the product of the two expectations. The exponentially small transfer error times the Hilbert--Schmidt bounds for the two block insertions gives the asserted bound. The formula for the partition function also gives \(p=\beta^{-1}\log r_0\).

To see analyticity, the histories live on the same reference space for all parameters. Near any positive real base, complexify \(\beta U,\beta\mu,\beta J\) and fix a local holomorphic branch of \((\beta J)^{1/2}\). On a sufficiently small complex polydisk the absolute value of each occupation path weight is bounded by the real path weight for fixed parameters with smaller positive quadratic coefficient, larger linear coefficient in the negative onsite energy, and larger positive hopping magnitude. This envelope is Hilbert--Schmidt by §3. It implies pointwise holomorphy of the convergent path sum, and the Cauchy formula on smaller polydisks yields holomorphy into the Hilbert--Schmidt space. The Riesz projection around the isolated simple eigenvalue then gives a local analytic choice of \(r_0\). It is positive on the real positive parameters, completing the proof.

## References

1. H. Araki. [Gibbs states of a one dimensional quantum lattice](https://doi.org/10.1007/BF01645134). Commun. Math. Phys. 14 (1969), 120--157.
2. Y. M. Park and H. J. Yoo. [Uniqueness and clustering properties of Gibbs states for classical and quantum unbounded spin systems](https://doi.org/10.1007/BF02178359). J. Stat. Phys. 80 (1995), 223--271.
3. X.-H. Tong, T. Kuwahara and Z. Gong. [Clustering theorem for Bose--Hubbard class Gibbs states](https://doi.org/10.1007/s00220-026-05730-1). Commun. Math. Phys. 407 (2026), article 245.
4. D. Ueltschi. [Analyticity in Hubbard models](https://arxiv.org/abs/cond-mat/9810320). J. Stat. Phys. 95 (1999), 693--717.
5. Y. Sekine. [Interacting lattice bosons on the concrete Buchholz algebra: all-temperature equilibrium states from functional-integral local-number bounds](https://arxiv.org/abs/2608.22362). arXiv:2608.22362 (2026).
