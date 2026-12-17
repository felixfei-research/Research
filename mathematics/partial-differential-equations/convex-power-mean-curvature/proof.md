# Convex constrained minimizing movements for every positive power of mean curvature

**Felix Dongting Fei**  
December 17, 2026

**Abstract.** For the isotropic unforced minimizing-movement scheme for power mean curvature, we prove that every step from bounded open convex data has a smallest and a largest unrestricted minimizer and that both are convex up to null sets, for each exponent \(\alpha>1\) and every positive time step. Thus the scheme restricted to convex sets attains the unrestricted minimum at each step and has the same unique limiting movement. This supplies the missing exponent range in the convex-constrained part of De Giorgi’s conjecture, as formulated by Bellettini and Kholmatov; their results cover \(0<\alpha\le1\) and give uniqueness of the unrestricted movement for all \(\alpha>0\).

## 1. Statement and provenance

We prove the remaining convex-constrained part of De Giorgi's 1993 conjecture as stated in [Bellettini–Kholmatov, *Minimizing Movements for the Generalized Power Mean Curvature Flow*, Milan J. Math. 93 (2025), 1–48](https://link.springer.com/article/10.1007/s00032-024-00410-y), Conjecture 1.1, which is the text used here for the original formulation (De Giorgi, *New problems on minimizing movements*, Masson 1993, pp. 81–98; reprinted in *Selected Papers*, 2006, pp. 699–713; these original-edition locators are bibliographic). In dimension \(n\ge2\), for every bounded open convex initial set, every \(\alpha>1\) and every step \(\tau>0\), the smallest and largest unrestricted minimizers of the same single-step isotropic variational problem are convex, up to null sets. Consequently the scheme restricted at every step to convex sets has the same unique minimizing movement as the unrestricted scheme. This does not assert that every unrestricted one-step minimizer is convex or that a step has a unique minimizer.

The unrestricted unique movement for all \(\alpha>0\) is already their Theorem 1.6. Proposition 8.1 and Corollary 8.2 give precisely the discrete convexity and restricted uniqueness when \(0<\alpha\le1\); the missing \(\alpha>1\) is explicit after Theorem 1.7. Together these establish the original all-positive-power assertion (with the existing curvature-flow conclusion at \(\alpha=1\)). No claim is made for the separately forced/nonconvex Conjecture 1.2 or a general non-power dissipation.

Write \(g(s)=\operatorname{sgn}(s)|s|^\alpha\), \(d=\operatorname{sd}_K/\tau\) (negative inside \(K\)) and
\[
F(E)=P(E)+\int_E g(d(x))\,dx .
\]
This differs from the conjecture's perimeter plus symmetric-difference penalty by a constant independent of \(E\). It is enough to prove the discrete statement.

## 2. An auxiliary convex level-set function

Put \(b=d+(d_+)^{3/2}\), a convex function on all of \(\mathbb R^n\) which equals \(d\) in \(K\). Indeed \(\operatorname{sd}_K(x)=\sup_{|\nu|=1}(x\cdot\nu-h_K(\nu))\), where \(h_K\) is the support function, and the scalar modification is increasing and convex. We construct a convex, locally Lipschitz \(u\ge b\) and a field \(z\) such that
\[
 |z|\le1,\qquad \nabla\cdot z=g(u-b),\qquad z\cdot\nabla u=|\nabla u|\quad\text{a.e.}
 \tag{1}
\]
The equation is the Euler equation with a total variation term and \(|u-b|^{\alpha+1}/(\alpha+1)\) fidelity; using the nonlinear fidelity, rather than a nonlinear datum in a quadratic fidelity, is essential.

First replace \(b\) by its smooth convex mollification \(b_\delta\) at a fixed \(\delta>0\). This function is superlinear; its Hessian is bounded and tends to zero at infinity. To see the last assertion, outside a neighborhood of \(K\) the distance to \(K\) has a.e. Hessian between \(0\) and \(1/\operatorname{dist}(x,K)\) times the identity, by the nonexpansive nearest-point projection and the distance estimate from the tangent ball. The scalar derivative of the modification is \(O(r^{1/2})\) and its second derivative is \(O(r^{-1/2})\) at radius \(r\), so the composed Hessian is \(O(r^{-1/2})\) there, also after mollification.

Fix \(\varepsilon,\eta>0\) with \(\eta\le1\) and write
\[
 \Phi_{\varepsilon,\eta}(p)=\sqrt{\varepsilon^2+|p|^2}+\eta|p|^2/2,\qquad
 A(p)=D^2\Phi_{\varepsilon,\eta}(p).
\]
On each ball solve
\[
 -\nabla\cdot D\Phi_{\varepsilon,\eta}(\nabla u)+g(u-b_\delta)=0,\qquad
 u=b_\delta\text{ on the boundary}.
 \tag{2}
\]
For fixed \(\varepsilon,\eta,\delta\), this is the unique strictly convex coercive Dirichlet minimization with integrand \(\Phi_{\varepsilon,\eta}(\nabla u)+|u-b_\delta|^{\alpha+1}/(\alpha+1)\). Variations and comparison use the strict monotonicity of \(g\). The convex datum \(b_\delta\) is a subsolution and \(b_\delta+C\) a supersolution for a constant \(C\) independent of the ball and of \(0<\eta\le1\) at fixed \(\varepsilon,\delta\): bound \(A\) by \((1+\varepsilon^{-1})\mathrm{Id}\) and \(D^2b_\delta\) globally. Thus the solutions are bounded on compact sets and lie between these barriers. Local \(W^{1,2}\) bounds follow by cutoff testing. Standard interior uniformly elliptic regularity gives a classical \(C^2\) solution on all of \(\mathbb R^n\) along exhausting balls: at fixed parameters the differentiated weak equation for \(u_{x_i}\) has uniformly elliptic matrix \(A(\nabla u)\), bounded local zero-order coefficient \(g'(u-b_\delta)\ge0\) and bounded local source \(g'(u-b_\delta)(b_\delta)_{x_i}\). Difference quotients, local Hölder estimates, and then interior Schauder regularity yield the required bounds on smaller balls. No regularity constant here needs to be uniform in \(\eta,\varepsilon\).

This solution satisfies \(u-b_\delta\to0\) uniformly at infinity. For any \(a>0\) take \(R\) large and use \(b_\delta+a+CR/r\) on the annulus \(R<r<R'\). It dominates the solution at the inner boundary by the global barrier and at the outer boundary by the Dirichlet data. Its Hessian is uniformly small outside \(R\), so (2) has nonnegative residual there: \(\|A\|\) is bounded, and \(g(a+CR/r)\ge a^\alpha\). Comparison on each annulus gives the bound after exhaustion, and then \(a\downarrow0\) proves the assertion together with \(u\ge b_\delta\).

## 3. Convexity by a reciprocal-curvature comparison

For this paragraph retain all regularization parameters. Let \(w\) be the convex envelope of the superlinear \(u\); thus \(b_\delta\le w\le u\), and \(u-w\to0\) at infinity. Suppose \(u-w\) has positive maximum \(M\), attained at \(x\). Then \(\psi=u-M\) touches \(w\) from below at \(x\); set \(p=\nabla\psi(x)\). The supporting plane of slope \(p\) at \(x\) touches \(u\) at finitely many contact points \(x_i\) with weights \(\lambda_i>0\), \(\sum_i\lambda_i=1\), \(\sum_i\lambda_i x_i=x\), \(\sum_i\lambda_i u(x_i)=w(x)\). In detail, superlinearity makes the minimizer set of \(u(y)-p\cdot y\) compact; the contact face of the convex envelope is its convex hull (equivalently, the subdifferential of the conjugate at \(p\)), and finite representation follows from Carathéodory. The gradient \(p\) is a subgradient of \(w\) because \(\psi\) touches from below. At the points \(x_i\), \(\nabla u(x_i)=p\) and \(H_i=D^2u(x_i)\succeq0\).

Displace each \(x_i\) along an arbitrary vector \(v_i\) for which \(\sum_i\lambda_i v_i=v\), and use the defining convex-envelope inequality at the displaced barycenter, together with the test function from below. Differentiating twice gives \(D^2\psi(x)[v,v]\le\sum_i\lambda_i H_i[v_i,v_i]\). Replacing \(H_i\) by \(H_i+\xi\,\mathrm{Id}\), minimizing over \((v_i)\), and taking trace against \(A=A(p)\) gives
\[
 \operatorname{tr}(A D^2\psi(x))
 \le \operatorname{tr}\left[A\left(\sum_i\lambda_i(H_i+\xi\,\mathrm{Id})^{-1}\right)^{-1}\right]
 \le \left(\sum_i\frac{\lambda_i}{\operatorname{tr}(A(H_i+\xi\,\mathrm{Id}))}\right)^{-1}.
 \tag{3}
\]
For the last inequality, the map \(Q\mapsto 1/\operatorname{tr}(A Q^{-1})\) for positive definite \(Q\) is concave: it equals the infimum of \(\operatorname{tr}(X^T QX)\) over matrices \(X\) with \(\operatorname{tr}(A^{1/2}X)=1\), by weighted Cauchy–Schwarz. The norm-minimizing allocation of the \(v_i\) gives the first matrix harmonic mean by elementary quadratic minimization.

Set \(s_i=u(x_i)-b_\delta(x_i)\ge0\). By (2), \(\operatorname{tr}(A H_i)=s_i^\alpha\). Send \(\xi\downarrow0\) in (3). If any \(s_i=0\), the last expression tends to zero. Otherwise the convexity of \(s^{-\alpha}\) gives
\[
 \operatorname{tr}(A D^2\psi(x))\le \big(\sum_i\lambda_i s_i\big)^\alpha
 \le [w(x)-b_\delta(x)]^\alpha .
\]
The last step uses convexity of \(b_\delta\). The gradient and Hessian of \(\psi\) at \(x\) are those of \(u\). But the right side is strictly smaller than \([u(x)-b_\delta(x)]^\alpha\), which is the same trace by (2). This contradiction proves convexity without an artificial convex-domain boundary condition. The convex-envelope and harmonic-Hessian framework is classical; the useful observation here is precisely the reciprocal of the *positive power of the fidelity residual*, not concavity of \(s^\alpha\).

## 4. Removing the regularization

At fixed \(\varepsilon,\delta\), send \(\eta\downarrow0\). The barriers and convexity give uniform local bounds and local Lipschitz bounds (bound slopes on a smaller ball by oscillation on a larger one). Convex functions locally uniformly convergent have pointwise convergent gradients at every point at which all relevant derivatives exist and the limit is differentiable, hence a.e. The assertion follows directly by bounding each directional derivative between forward/backward difference quotients. This gives the flux identity for \(u_{\varepsilon,\delta}\) with \(\eta=0\) in distributions. Its flux has norm at most one; since \(u_{\varepsilon,\delta}\ge b_\delta\), the divergence is nonnegative. On a ball \(B_R\), test with radial cutoffs converging to its indicator to conclude \(\int_{B_R}g(u_{\varepsilon,\delta}-b_\delta)\le|\partial B_R|\). The integral bound gives a bound on the average of \(u_{\varepsilon,\delta}\) on each ball, by Hölder and the local bound on \(b_\delta\). Convex Jensen on balls centered at any given interior point gives a uniform local upper bound, and the datum supplies the local lower bound. All these bounds are uniform as \(\varepsilon,\delta\downarrow0\). Taking a locally uniformly convergent diagonal subsequence gives convex \(u\ge b\), local gradient bounds and a.e. gradient convergence as above. The fluxes converge weak-* locally to \(z\), have norm at most one, and converge pointwise to \(\nabla u/|\nabla u|\) wherever the latter is defined with nonzero gradient. The identity on that measurable set follows by dominated convergence against its supported test functions. The divergence passes to the limit by local uniform convergence of the fidelities. This proves (1).

## 5. Zero-level minimizers of the actual step

For a.e. real \(s\), the bounded convex set \(U_s=\{u<s\}\) has finite perimeter and
\[
 P(U_s)=\int_{U_s}\nabla\cdot z=\int_{U_s}g(u-b).
 \tag{4}
\]
To prove (4), test the distributional identity with the piecewise linear decreasing approximation to \(1_{\{u<s\}}\), supported in \(\{u\le s+\rho\}\). Integration by parts gives \(\rho^{-1}\int_{s<u<s+\rho}|\nabla u|\) by (1), hence the a.e. perimeter by coarea and differentiation. For any bounded finite-perimeter \(E\), mollification or the divergence pairing gives \(P(E)\ge\int_E\nabla\cdot z\). Consequently,
\[
 P(E)+\int_E g(b-s)\ge\int_E [g(u-b)-g(s-b)] .
 \tag{5}
\]
The RHS integrand is strictly negative for \(u<s\), zero for \(u=s\), and strictly positive for \(u>s\). Equality at \(E=U_s\) proves its minimizing property. The same perimeter bound holds for any bounded competitor, and suffices for all zero-level competitors by truncation below. Approaching \(0\) along good levels from below and above gives, by compact containment \(u\ge b\), bounded weights locally, and perimeter lower semicontinuity, minimizers \(\{u<0\}\) and \(\{u\le0\}\) (the latter up to null sets). More directly, for any zero-level minimizer the lower bound in (5) at \(s=0\) must be sharp, since the two limiting sublevels attain the bound by (5) and lower semicontinuity. The strict sign off the level then places every zero-level minimizer between those two sets a.e. Both extremes have convex open representatives, allowing the empty set at extinction.

To match the exact functional \(F\), for every finite-perimeter competitor the cut \(E\cap K\) does not increase perimeter. For a half-space this follows by slicing/trace: the new planar section costs at most the measure of the removed outer boundary by orthogonal projection (or Gauss–Green with the constant face normal). Iterate for polytopes enclosing \(K\) and pass by lower semicontinuity as they decrease to its closure; the boundary of a convex body is null. The potential \(g(d)\), as well as \(g(b)\), is strictly positive outside the closure. Thus any minimizer lies in \(K\) a.e., and the modified and original zero-level problems have exactly the same minimizers since \(b=d\) in \(K\). The cut also reduces the proof to bounded competitors. In particular the restricted step attains the unrestricted minimum each time its prior set is convex, and every restricted minimizer is an unrestricted minimizer. Iterating, every original restricted discrete trajectory belongs to the unrestricted class handled by Theorem 1.6 and therefore converges to its unique movement. Existence in the restricted class follows by choosing a convex extreme at every step, or from their Theorem 1.7.

## 6. Prior work

The convex-envelope testing method and the inverse-Hessian condition are from [Alvarez–Lasry–Lions, J. Math. Pures Appl. 76 (1997), 265–288](https://www.sciencedirect.com/science/article/pii/S0021782497899527); the level-set TV strategy is present in Bellettini–Kholmatov Prop. 8.1, following [Caselles–Chambolle, Nonlinear Anal. 65 (2006), 1547–1577](https://doi.org/10.1016/j.na.2005.10.029), §5.5. [Caraballo, *Flat \(\phi\) curvature flow of convex sets* (2012)](https://doi.org/10.11650/twjm/1500406525), Eq. (4), Propositions 2 and 4 and Lemma 5, already gives discrete convex existence in the classical \(\alpha=1\) setting. The additional step is the power fidelity using the unchanged signed-distance datum on the entire original inner domain, the reciprocal curvature inequality at every contact, and the resulting required convexity of both extreme minimizers for \(\alpha>1\). Bellettini–Kholmatov ref. [16] is the earlier HAL title of [De Gennaro, *Variational Nonlinear and Nonlocal Curvature Flows*, Calc. Var. PDE 64 (2025), 197](https://cvgmt.sns.it/media/doc/paper/6546/Variational_Nonlinear_and_Nonlocal_Curvature_Flows___v2.pdf): the CVGMT author v2 and [arXiv:2506.05951](https://arxiv.org/abs/2506.05951) are the sources checked ([publisher DOI](https://doi.org/10.1007/s00526-025-03061-y)). In that author text, §2 (2.11), (2.16), §3 Proposition 3.4 and Theorem 3.5, and §4 Theorem 4.9, use unrestricted minimizers and identify a level-set PDE limit, not convexity of the actual single-step extremal minimizers. The published Bellettini–Kholmatov paper itself explicitly distinguishes their unrestricted result from the open restricted one.
