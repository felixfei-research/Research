See the [revised paper](proof.pdf) for the current proof.

# Algebraic decay of correlations in the two-dimensional XY model with inverse-fourth interactions

Felix Dongting Fei · December 17, 2026

## Abstract

For the ferromagnetic classical XY model on finite subsets of the square lattice with free boundary, or on square tori, inverse-fourth upper bounds on the interactions imply a volume-uniform algebraic upper bound on spin correlations at every positive temperature. A correlation-dependent estimate of the cost of complex rotation turns the marginal logarithmic bound first into summable decay on logarithmic distance scales and then into algebraic decay. The result excludes a positive logarithmic-power asymptotic in free or periodic limits of the pure inverse-fourth model.



## Statement
Let \(\Lambda\) be a finite subset of \(\mathbb Z^2\) with free boundary, or a discrete square torus. Use ambient Euclidean distance in the first case and the shortest periodic Euclidean distance in the second, both denoted by \(d\). Put
\[
 d\mu_K(\theta)=Z(K)^{-1}\exp\!\left(
 \sum_{\{u,v\}\subset\Lambda} K_{uv}\cos(\theta_u-\theta_v)\right)
 \prod_{u\in\Lambda}\frac{d\theta_u}{2\pi}.
\]
Here \(0\le K_{uv}\le B(1+d(u,v))^{-4}\).
Thus \(B=\beta M\) when the interaction envelope before absorbing inverse temperature \(\beta\) has constant \(M\).
**Theorem.**

For every finite \(B\ge0\) there are \(C_B<\infty\) and \(\delta_B>0\), independent of \(\Lambda\) and the individual couplings, such that
\[
 0\le \left\langle\cos(\theta_x-\theta_y)\right\rangle_K
       \le C_B(1+d(x,y))^{-\delta_B}\qquad(x,y\in\Lambda).
\]
The same bound holds in every free or periodic thermodynamic limit with this envelope.

Messager, Miracle-Solé and Ruiz [1, Theorem 1(c) and pp. 87--88] obtained a negative power of the logarithm at the inverse-fourth endpoint and asked about the marginal distinction from faster-decaying interactions. Gagnebin and Velenik [2, Section 1.4] establish algebraic bounds for a broad class with faster interaction decay, but do not give this marginal estimate. The present result concerns ferromagnetic XY interactions and the indicated boundary limits.

In particular it applies to \(J(z)=|z|^{-4}\), and also to the periodic interaction formed by summing its images: with a shortest displacement representative on a square torus of side \(L\), finitely many nearby images are bounded by a constant times the shortest-distance inverse fourth power, and the other images sum to \(O(L^{-4})\). For this exact cosine model, the upper bound is incompatible with \(C(r)\sim c(\log r)^{-\eta}\) with \(c,\eta>0\), the low-temperature asymptotic proposed by Pan, Fan and Deng [3]. This includes the positive nearest-neighbor and long-range choices in their Eqs.~(28)--(30), and the uniform model of Eq.~(35): its scale \(A_L\) is uniformly bounded because the normalization sum includes the nearest neighbors. An angular average retains the same upper bound. The contradiction is only to a positive pure logarithmic-power asymptotic of the indicated infinite-volume correlation, not to finite-distance numerical fits. We do not identify an exact exponent, a universality class, or a transition mechanism. See [4] for a different physical picture of the crossover.

## A correlation-dependent complex rotation
For every \(B\ge0\), let \(F_B(r)\) be the supremum of the correlation over the stated finite families and pairs with \(d(x,y)\ge r\). It is nonincreasing in \(r\) and is bounded by one. It is nonnegative by the expansion
\[
 e^{K\cos t}=\sum_{n\in\mathbb Z} I_{|n|}(K)e^{int},\qquad
 I_n(K)=\sum_{j\ge0}\frac{(K/2)^{2j+n}}{j!(j+n)!}\ge0
 \quad(K\ge0).
\]
This is absolutely convergent; integrating the two-point numerator picks out a sum of nonnegative products. By reflection the complex expectation and the cosine expectation agree. The case \(B=0\) is immediate, so let \(B>0\).

Center shells at \(x\), using \(r_u=1+d(x,u)\) and \(S_j=\{u:2^j\le r_u<2^{j+1}\}\), \(j\ge0\). On either geometry, \(|S_j|\le C2^{2j}\) and a dyadic distance ring \(\{v:2^\ell\le d(u,v)<2^{\ell+1}\}\), \(\ell\ge0\), around any vertex \(u\) has at most \(C2^{2\ell}\) vertices. Take \(m=\lfloor\log_2 r_y\rfloor\), allowing the finitely many small distances to be absorbed into a constant. Choose \(0\le g_i\le1\) for \(0\le i<m\) and put \(g_i=0\) otherwise. For \(\varepsilon>0\) set
\[
 a_u=\varepsilon\int_{\log_2 r_u}^{\infty}g_{\lfloor s\rfloor}\,ds,\qquad
 a_x-a_y=\varepsilon\sum_{i<m}g_i.
\]
Translate each angle contour by \(ia_u\) as in McBryan and Spencer [5]. The integrands are entire and periodic, so the vertical sides cancel. Taking absolute values in the shifted integrand gives
\[
 C_{xy}\le e^{-(a_x-a_y)}
           \frac{Z((K_{uv}\cosh(a_u-a_v))_{uv})}{Z(K)},\qquad
 C_{xy}=\langle\cos(\theta_x-\theta_y)\rangle_K.
\]
The derivative of \(\log Z\) in a bond coupling is its cosine correlation. Write \(b_0=\cosh1\). First interpolate the bonds with \(|a_u-a_v|\le1\), leaving the others unchanged. Throughout this stage all couplings obey the envelope with \(b_0B\), so the derivative for bond \(\{u,v\}\) is at most \(F_{b_0B}(d(u,v))\). Only afterward interpolate the remaining bonds, for which the derivative is bounded by one. Thus no bound on the global envelope of the most strongly boosted bonds is needed.

## Summing the cost of rotation
Write \(s_{uv}=|a_u-a_v|\). When \(u\in S_j,v\in S_k\) with \(j\le k\le j+1\), the logarithm is Lipschitz on the interval of radii and \(|r_u-r_v|\le d(u,v)\). Also the length of that logarithmic interval is at most two. Hence
\[
 s_{uv}\le C\varepsilon(g_j+g_{j+1})
                  \min\{1,d(u,v)/2^j\}.
\]
Take a universal upper bound on \(\varepsilon\) small enough that these bonds all belong to the first interpolation. Here \(\cosh s_{uv}-1\le Cs_{uv}^2\). For each \(u\in S_j\) the displacement distances in these shells satisfy \(d(u,v)\le C2^j\). Combining the envelope, the factor \(d(u,v)^2/2^{2j}\), and the \(C2^{2\ell}\) count in the displacement ring \(2^\ell\le d(u,v)<2^{\ell+1}\) gives a cost bounded by \(CB\varepsilon^2(g_j^2+g_{j+1}^2)2^{-2j}F_{b_0B}(2^\ell)\) for that ring. The finitely many shortest displacements can be bounded using one instead of the supremum. Sum over \(u\), then over \(\ell\le j+c\) for a universal integer \(c\), and reindex the contribution of \(g_{j+1}^2\). The comparable-shell cost is at most
\[
 CB\varepsilon^2\sum_{i<m}g_i^2
         \left(1+\sum_{\ell=0}^{i+c}F_{b_0B}(2^\ell)\right).
\]

If instead \(k-j\ge2\), then \(d(u,v)\ge r_v-r_u\ge2^{k-1}\). The total unboosted coupling for these two shells is bounded by \(CB2^{-2(k-j)}\). The derivative can be bounded by one in either interpolation, and
\(s_{uv}\le\varepsilon\sum_{i=j}^k g_i\le\varepsilon(k-j+1)\).
Use \(\cosh s-1\le Cs^2e^{s}\) and Cauchy–Schwarz on the intervening sum. The separated-shell cost is at most
\[
 CB\varepsilon^2
 \sum_{\substack{j,k\ge0\\k-j\ge2}}
 2^{-2(k-j)}e^{\varepsilon(k-j+1)}(k-j+1)\sum_{i=j}^k g_i^2.
\]
For a fixed gap \(k-j\), each index \(i\) can occur in at most \(k-j+1\) such pairs of shells. The geometric sum is finite uniformly for sufficiently small fixed upper bound on \(\varepsilon\). Thus the separated-shell cost is bounded by \(CB\varepsilon^2\sum_i g_i^2\), even for shells arbitrarily far beyond the cutoff in the rotation profile.

Combining both costs gives the uniform inequality
\[
 \log C_{xy}\le -\varepsilon\sum_{i<m}g_i+
 CB\varepsilon^2\sum_{i<m}g_i^2
    \left(1+\sum_{\ell=0}^{i+c}F_{b_0B}(2^\ell)\right);
\]
if \(C_{xy}=0\), interpret the logarithm as \(-\infty\).

## Three choices of profile
First use \(F_{b_0B}\le1\) and \(g_i=(1+i)^{-1}\). The positive term is at most \(C B\varepsilon^2\sum g_i\). For sufficiently small \(\varepsilon=\varepsilon(B)>0\) it uses at most half the negative term. The harmonic sum then gives
\[
 F_B(r)\le C_B(1+\log(1+r))^{-a_B},\qquad 0<a_B\le\tfrac12,
\]
after weakening the exponent if needed. This holds at each finite \(B\), including the enlarged value \(b_0B\).

Next use that bound at \(b_0B\). With \(a=a_{b_0B}\), the bracket in the uniform inequality is at most \(C_B(1+i)^{1-a}\). Choose \(g_i=(1+i)^{a-1}\), so the quadratic term is again bounded by \(C_B\varepsilon^2\sum g_i\). Decreasing \(\varepsilon\) if necessary yields
\[
 F_B(r)\le C_B\exp\!\{-c_B(\log(1+r))^{a_{b_0B}}\}.
\]
Finally apply this bound at \(b_0B\). The dyadic sequence \(F_{b_0B}(2^\ell)\) is summable, so the bracket is bounded independently of \(i\). Set \(g_i=1\) for \(i<m\). With a suitable \(\varepsilon>0\) the same inequality gives a cost at most half the gain, which is linear in \(m\). Thus \(F_B(r)\le C_B(1+r)^{-\delta_B}\) for some \(\delta_B>0\). Every step uses a uniform result for another finite coupling envelope, not temperature induction or a thermodynamic-limit interchange. Passing to free or periodic limits is valid for the bounded local two-point observable.

## References

1. A. Messager, S. Miracle-Solé and J. Ruiz. [Upper bounds on the decay of correlations in \(\mathrm{SO}(N)\)-symmetric spin systems with long range interactions](https://www.numdam.org/article/AIHPA_1984__40_1_85_0.pdf). Ann. Inst. H. Poincaré A 40 (1984), 85--96.
2. M. Gagnebin and Y. Velenik. [Upper bound on the decay of correlations in a general class of \(O(N)\)-symmetric models](https://arxiv.org/abs/1309.2432v2). Commun. Math. Phys. 332 (2014), 1235--1255.
3. X. Pan, Z. Fan and Y. Deng. [Logarithmic quasi-long-range order and novel continuous phase transition in the two-dimensional XY model with \(1/r^4\) interaction](https://arxiv.org/abs/2609.39267v2). arXiv:2609.39267v2 (2026).
4. L. Walther, J. Willsher and J. Knolle. [Persistence of the Berezinskii--Kosterlitz--Thouless transition with long-range couplings](https://arxiv.org/abs/2511.07305). arXiv:2511.07305 (2025).
5. O. A. McBryan and T. Spencer. [On the decay of correlations in \(\mathrm{SO}(n)\)-symmetric ferromagnets](https://doi.org/10.1007/BF01609854). Commun. Math. Phys. 53 (1977), 299--302.
