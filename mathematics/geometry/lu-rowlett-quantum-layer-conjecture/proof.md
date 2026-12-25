See the [revised paper](proof.pdf) for the current proof.

# The Lu–Rowlett conjecture on signed mean curvature at infinity

Felix Dongting Fei · December 17, 2026

## Abstract

On a complete asymptotically flat embedded surface of finite absolute and positive total Gauss curvature, the signed mean curvature has a uniform nonzero exterior \(H^{-1}\) norm. This is Lu and Rowlett's Conjecture 3. If the norm vanished, rescaled conformal annuli would converge strongly to a planar harmonic isometry, whose derivative cannot be single-valued and have zero period. Their spectral criterion then yields a discrete Dirichlet eigenvalue at every admissible width of the intrinsic layer.


## Statement
Let \(X:\Sigma\hookrightarrow\mathbb R^3\) be an oriented, complete, connected, noncompact embedded \(C^2\) surface, with induced metric \(g\). Let \(B,H,K\) denote its second fundamental form, signed mean curvature and Gauss curvature. Assume that \(\Sigma\) is not totally geodesic, \(|B|\to0\) uniformly outside compact sets and \(\int_\Sigma |K|\,dA<\infty\).
**Theorem (Lu–Rowlett, Conjecture 3).**

If \(\int_\Sigma K\,dA>0\), there is \(\epsilon>0\) such that for every \(R>0\) a real \(j\in C_c^\infty(\Sigma\setminus B_g(R))\) satisfies
\[
 \left|\int_\Sigma Hj\,dA\right|^2
 >\epsilon\int_\Sigma\bigl(|\nabla_g j|^2+j^2\bigr)\,dA.
\]

The estimate concerns \(H\), not \(|H|\), so it allows sign changes arbitrarily far out. A fixed factor in the convention for \(H\) only changes \(\epsilon\).
**Corollary.**

For \(\int_\Sigma K\,dA>0\), the intrinsic pullback layer on
\(\Sigma\times(-a,a)\) has nonempty discrete Dirichlet spectrum for every \(0<a<(\sup_\Sigma |B|)^{-1}\), as in [1, (1.6)]. Combining this with the existing nonpositive-total-curvature case proves their Conjecture 2. This assertion for the pullback metric does not imply that the corresponding normal tube is embedded.

The corollary uses Theorem 5.1 and Remark 5.2 of [1]. The nonpositive case is Theorem 1.3 there, with the predecessors cited in that paper. The signed inequality is (5.6) of [1]. The absolute-value version in their Proposition 5.1 does not yield it when \(H\) changes sign at infinity.

## The conformal end
Huber's theorem and the logarithmic representation of Hulin–Troyanov [2, Propositions 1.5, 1.7 and Theorem 2.9] give a conformal compactification by finitely many punctures. At each puncture the conformal metric, written \(e^{2v}|dz|^2\), satisfies
\[
 v(z)=\gamma\log|z|+h(z)+\int\log|z-\zeta|\,d\mu(\zeta),
 \qquad \gamma\le-1,
\]
where \(h\) is harmonic across zero and \(\mu\) is a finite signed measure with no atom at zero. By the same Gauss–Bonnet formula, the total curvature divided by \(2\pi\) is \(2-2\,\mathrm{genus}+\sum\gamma\). Since it is positive, there is exactly one end, the genus is zero, and its exponent \(\gamma\) belongs to \((-2,-1]\).

For clarity, the smooth-metric version of the conformal inputs suffices for a \(C^2\) embedding. For the \(C^1\) induced metric, isothermal coordinates are \(C^{1,\alpha}\cap W^{2,p}_{\mathrm{loc}}\) for finite \(p\), by the local Beltrami equation; transitions are holomorphic. In these coordinates \(v\in W^{1,p}_{\mathrm{loc}}\), and the weak Gauss equation is \(\Delta v=-Ke^{2v}\). It follows from the distributional structure equations for the oriented tangent frame \(e^{-v}\partial_iX\), whose products with the frame coefficients are legitimate for \(p>2\). Equivalently the weak connection form \(*dv\) has curvature equal to the pullback of spherical area by the Gauss map. Local elliptic regularity gives \(v\in W^{2,p}_{\mathrm{loc}}\). Smooth the log density relative to a smooth background metric by local approximations and a locally finite partition of unity, choosing errors so that the log-metric change \(f\) is bounded, tends uniformly to zero at infinity, and its conformal Laplacian density has finite \(L^1\) norm. These conditions follow by assigning summable \(W^{2,p}\) errors to coordinate pieces and decreasing sup-norm errors along an exhaustion. The new metric is complete and has finite absolute curvature; its curvature density changes by \(-\Delta f\) in any conformal chart.

The smooth theorem fixes the same conformal compactification. Once there are finitely many punctures, choose cutoff functions tending to one with conformal \(\|\Delta\chi\|_{L^1}\to0\). Near each puncture use cutoffs in \(\log|z|\) stretched over intervals of length tending to infinity; the Euclidean Laplacian density has \(L^1\) norm \(2\pi\|\chi''\|_{L^1(d\log|z|)}\). Integration by parts against bounded \(f\) gives \(\int\Delta f=0\). Thus the two metrics have the same total curvature. In the representation and normalization below one may use the smooth metric, then return to the original by a factor tending uniformly to one on the end.

## Annular limits and escape of the scale
On \(A=\{w:1<|w|<2\}\), set
\[
 C_r=h(0)+\int\log\max(r,|\zeta|)\,d\mu(\zeta),\qquad
 s_r=r^{\gamma+1}e^{C_r}.
\]
Pulling back \(g\) under \(z=rw\) and dividing by \(s_r^2\) gives \(a_r(w)|dw|^2\), with
\[
 a_r\longrightarrow |w|^{2\gamma}\qquad\text{in }L^p(A),\quad 1\le p<\infty.
\]
Indeed, after subtracting the logarithm in \(C_r\), the part of the potential with \(|\zeta|>4r\) has kernel \(\log|1-rw/\zeta|\), bounded uniformly and converging uniformly in \(w\) for each \(\zeta\ne0\). Dominated convergence with respect to total variation proves uniform convergence of that part. Push the part with \(|\zeta|\le4r\) forward by \(\zeta/r\) to a signed measure \(\nu_r\) of total variation \(m_r\to0\). Its kernel \(\log|w-\eta|-\log\max(1,|\eta|)\), for \(|\eta|\le4\), is uniformly bounded in \(L^1(A)\); this part converges to zero in \(L^1\). For every fixed \(Q>0\), Jensen's inequality applied to \(|\nu_r|/m_r\) also bounds the integral of the exponential of \(Q\) times the absolute value of this part. The only potentially singular factor is \(|w-\eta|^{-Qm_r}\), whose annular integrals are uniformly bounded once \(Qm_r<1\). If \(m_r=0\) the term vanishes. Uniform higher exponential moments and convergence in measure give the asserted \(L^p\) limit. The harmonic and metric-smoothing errors tend uniformly to zero.

In addition \(s_r\to\infty\), including \(\gamma=-1\). Otherwise the \(L^1\) bound on \(a_r\), by Fubini and Cauchy--Schwarz on circles in \(A\), gives along a sequence of \(r\)'s essential end loops of uniformly bounded intrinsic length. To rule these out, fix a common bound \(L>0\) and take the intrinsic ball of radius \(4L+1\) about the base of such a loop far out. The normal varies by at most \((4L+1)\sup|B|\) on that ball, by integrating along minimizing geodesics from the base. For sufficiently far-out balls, projection of \(X\) to the tangent plane at the base is a local diffeomorphism with inverse differential norm at most two. Contract the projected loop radially to its base; each projected based path then has length at most \(L\). Lift every path starting at the original base using the local inverses. Each lift has length at most \(2L\), so it stays in the ball and extends by completeness and the local inverse property. Lifts vary continuously with the contraction parameter, and their endpoints lie in the discrete fiber of the projected base. Consequently they all end at the original base, as does the constant lift. The lift at the original parameter is the original loop. The entire contraction stays within the end when the base is far enough, contradicting essentiality.

## A signed norm and the harmonic obstruction
Suppose the theorem is false. Then the exterior dual norm of the signed functional \(j\mapsto\int Hj\,dA\), on the intrinsic \(H^1_0\) test norm, tends to zero as the exterior recedes. The eventual bounded inequality extends by smooth density. Set
\[
 Y_r(w)=s_r^{-1}\bigl(X(rw)-\operatorname{mean}_A X(r\,\cdot)\bigr).
\]
It satisfies \(\partial_iY_r\cdot\partial_jY_r=a_r\delta_{ij}\) and is bounded in \(H^1(A)\) by the annular Poincaré inequality. If \(n_k\) is the \(k\)-th coordinate of the unit normal, the distributional Laplacian of the \(k\)-th coordinate of \(Y_r\) pairs against \(\varphi\in H^1_0(A)\), up to a fixed sign and factor, as
\[
 \frac{1}{s_r}\int_\Sigma H n_k\,\varphi(z/r)\,dA
\]
because \(\Delta_g X\) is the mean-curvature vector. The test \(j=n_k\varphi(z/r)\) is supported on the annulus. The intrinsic derivative of the normal is bounded by \(|B|\), the Dirichlet energy of a scalar test is conformally invariant, and
\[
 \int_\Sigma |\varphi(z/r)|^2\,dA
   =s_r^2\int_A a_r|\varphi|^2
   \le C s_r^2\|\varphi\|_{H^1(A)}^2
\]
by \(L^2\) boundedness of \(a_r\) and the two-dimensional Sobolev embedding into \(L^4\). Thus \(\|j\|_{H^1(\Sigma)}\le C(1+s_r)\|\varphi\|_{H^1(A)}\). The annuli escape every compact set and \(s_r\to\infty\). The vanishing signed exterior norm therefore gives \(\Delta Y_r\to0\) in \(H^{-1}(A)\).

Subtract the zero-boundary Poisson solution of \(\Delta W_r=\Delta Y_r\). It tends to zero in \(H^1(A)\), while \(Y_r-W_r\) is harmonic and bounded in \(H^1(A)\). Interior harmonic estimates and a diagonal subsequence give strong \(W^{1,2}_{\mathrm{loc}}(A)\) convergence of \(Y_r\) to a smooth harmonic \(Y\). Products of first derivatives converge in \(L^1_{\mathrm{loc}}\); the limiting immersion has exactly the metric \(|w|^{2\gamma}|dw|^2\). This is a flat metric, and \(Y\) is minimal. The Gauss equation then makes both principal curvatures zero, so the image is planar. Choose the plane's orientation so that \(Y\) is holomorphic. Its derivative satisfies \(|Y'(w)|=|w|^\gamma\). On the universal cover the quotient by \(w^\gamma\) is holomorphic of modulus one, hence constant \(c\ne0\). Single-valuedness of \(Y'\) requires \(\gamma\in\mathbb Z\). In \((-2,-1]\) this leaves only \(\gamma=-1\). But then the integral of \(Y'\) around any circle generating the annulus is \(2\pi i c\ne0\), impossible for the derivative of a single-valued \(Y\). This contradiction proves the theorem.

## References

1. Z. Lu and J. Rowlett. [On the discrete spectrum of quantum layers](https://arxiv.org/abs/1110.6807v3). J. Math. Phys. 53 (2012), 073519.
2. D. Hulin and M. Troyanov. [Prescribing curvature on open surfaces](https://sma.epfl.ch/~troyanov/Papers/MathAnnalen92.pdf). Math. Ann. 293 (1992), 277--315.
