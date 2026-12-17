# A Relative Comparison for Volume-Sampled Gaussian Maxima in Isotropic Quantum Steering

**Author:** Felix Dongting Fei  
**Date:** December 17, 2026  
[PDF](gaussian-maxima.pdf) · [LaTeX](gaussian-maxima.tex) · [Cite](citation.bib)

This is the analytic part of the sufficiently-large-dimension all-POVM isotropic steering argument. The [companion steering paper](isotropic-steering.md) supplies the gain estimates and application. No lower-dimensional steering theorem, nor an asymptotic steering estimate with absolute error, is used in this comparison.

## 1. Statement

Let \(u_j\in\mathbb C^d\) be any finite unit tight frame with positive weights, in the normalization
\[
 P_j=u_ju_j^*,\quad Q_j=I-P_j,\quad \sum_j w_j P_j=I,\quad p_j=w_j/d.
\]
Thus \(\sum w_j=d,\ w_j\le1\). Write
\[
 \ell=\log d,\qquad \rho_{jk}=|u_j^*u_k|,\quad c_{jk}=\rho_{jk}^2,\qquad
 \tau_j=\sum_k w_k c_{jk}(1-c_{jk}),\qquad \tau=\sum_j p_j\tau_j .
\]
These deficits lie in \([0,1]\) by tightness. Let \(Z\) be standard complex Gaussian with covariance \(I\), \(X_j=|u_j^*Z|^2\). Independently choose \(d\) labels \(D\) with probability \(\left|\det[\sqrt{w_j}u_j]_{j\in D}\right|^2\). Let \(J\) maximize \(X_j\) on \(D\), almost surely uniquely.

**Relative comparison.** For some absolute constants \(C,\kappa>0\), put
\[
 \nu=\sum_{j,k} p_jw_k c_{jk}(1-c_{jk})e^{-\kappa\ell(1-c_{jk})}.
\]
Then
\[
                  H_d-\mathbb E X_J\le C\nu+o(1)\tau,
             \qquad H_d=\sum_{k=1}^d1/k .
 \tag{1}
\]
For Hermitian matrices \(B_j\) with
\(\sum_j p_j B_j=0,\ \sum_j p_j b_j=0,\ b_j=u_j^*B_j u_j\), put
\[
 R_j=|\operatorname{tr}B_j+(\ell-1)b_j|+\|B_j\|_F+
                    \sqrt\ell\,\|Q_j B_j u_j\|.
\]
Here \(\|\cdot\|_F\) denotes Frobenius norm. We have
\[
     |\mathbb E Z^*B_J Z|
       \le o(1)\sum_j p_j R_j(\sqrt{\tau_j}+\sqrt\tau).
 \tag{2}
\]
All little-oh coefficients here and below tend to zero as \(d\to\infty\) **uniformly** in the number of labels, the frame and the matrices. In particular there is no absolute additive error in (1) or (2), even for frames arbitrarily close to a projective measurement.

For independent directions the void probability at level \(x\) is \((1-e^{-x})^d\). We compare with this expression by interpolating complex Gaussian covariances. A first-order angular cancellation is needed for very small correlations. At the other extreme, squared volume suppresses almost parallel selected pairs. A second comparison, replacing one conditioned coordinate by a fresh Gaussian, controls arbitrary quadratic tests.

## 2. Volume sampling, damping and notation

For a set \(R\) of independent frame columns, condition on \(R\subset D\), and write \(D_R=D\setminus R\) in this conditional law. Use \(Q_R\) for projection onto the orthogonal complement of their span and \(w_j^R=w_j\|Q_Ru_j\|^2\). By Cauchy–Binet the generating function of \(D\) is \(\det(\sum s_j w_jP_j)\); expand at \(s_j=1\) to obtain
\[
 \Pr(R\subset D)=\det(u_j^*u_k)_{j,k\in R}\prod_{j\in R}w_j .
\]
Factoring the volume with \(R\) first gives the identical sampling law on \(Q_R\mathbb C^d\) with columns \(\sqrt{w_j}Q_Ru_j\); they resolve its identity. In particular \(\Pr(j\in D_R)=w_j^R\), and for any label set \(B\)
\[
 \Pr(D_R\cap B=\varnothing)
  =\det\nolimits_{Q_R}\left(I-\sum_{j\in B} w_j Q_R P_j Q_R\right)
  \le\exp(-\sum_{j\in B} w_j^R).
 \tag{3}
\]
The probability of a further tuple being selected is bounded by the product of its original weights, with an additional factor \(1-c_{jk}\) for **any one pair** in that tuple: projection can only decrease its squared volume, and take that pair first in Gram–Schmidt. Zero-probability cases are always omitted.

For \(x\ge0,\ m=d e^{-x}\), use \(O_*(A)\) for a pointwise bound in absolute value by \(C A e^{-a m-a(x-\ell)_+}\), for some absolute \(a,C>0\). Use \(O_\circ(A)\) for the weaker bound \(C A e^{-a m}(1+(x-\ell)_+)^C\). The arguments \(A\) will not depend on \(x\). The notation \(o_*,o_\circ\) adds a uniform little-oh coefficient. The constants may change in each occurrence. The first envelope is integrable uniformly in \(dx\); both are integrable uniformly in \(m\,dx\). Within either notation any fixed powers of \(m\) with nonnegative exponents and of \(1+|x-\ell|\) cost only a constant after decreasing \(a\); \(1+x\) costs \(O(\ell)\). In particular, for \(b>0\) fixed, \(m^b e^{-a m}=O_*(1)\). These facts follow by \(m=e^{\ell-x}\). All estimates below are for sufficiently large \(d\).

**Damping lemma.** Suppose \(v_j\) are unit vectors in any complex Euclidean space with \(\sum w_j v_jv_j^*\le I\), and \(G\) is a standard complex Gaussian there, independent of the list. Given arbitrary values of the projection of \(G\) onto a fixed subspace of dimension at most ten, and arbitrary deterministic shifts \(z_j\), the probability
\[
 \Pr\big\{|v_j^*G+z_j|^2\le x\text{ for all }j\in D_R\big\}
            \le C e^{-a m}
 \tag{4}
\]
holds uniformly for \(|R|\le10\). One can also omit at most ten more indices.

Here is a proof. The remaining scalar variances \(q_j\) satisfy \(0\le q_j\le1,\ \sum w_j(1-q_j)\le10\). By (3) we can bound the conditional probability by the expectation of \(\prod_j\exp(-w_j^R\mathbf1_{\{|v_j^*G+z_j|^2>x\}})\), over non-omitted indices. Reduce exponents \(w_j^R\) to \(w_j^R q_j\), ignoring zero entries. The residual normalized directions \(a_j\) satisfy \(\sum w_j^R q_j a_j a_j^*\le I\).

We use geometric Gaussian Brascamp–Lieb: for unit \(a_j,\ \sum \alpha_j a_ja_j^*\le I,\ \alpha_j\ge0\), the expectation of \(\prod f_j(a_j^*G)^{\alpha_j}\) is at most \(\prod(\mathbb E f_j)^{\alpha_j}\) for bounded positive functions. For completeness, realify the coordinate projections onto two real dimensions and rescale to real standard Gaussians. Replace each function by its Ornstein–Uhlenbeck evolution with generator \(\Delta-x\cdot\nabla\). For smooth functions bounded away from zero with bounded derivatives, the derivative of the product integral is the integral of the product times
\(\sum\alpha_j |g_j|^2-|\sum\alpha_j g_j|^2\), where \(g_j\) are the lifted log-gradients. This follows by the product rule and Gaussian integration by parts and is nonnegative by the projection bound and Cauchy–Schwarz. At infinite time the result follows; smoothing and bounded convergence suffice here for disk indicators in the exponent.

For \(q_j\ge1-1/(1+x)\), the probability of exceeding \(x\) is at least \(e^{-x-1}\), since a disk of fixed radius has maximal Gaussian mass when centered (integrate circular density level sets). At \(x=0\) retain only \(q_j>0\). The sum of retained exponents is at least \(d-O(1+x)\), using \(\sum w_j^R=d-|R|\). This gives (4) for \(x\le\sqrt d\); above \(\sqrt d\) the trivial bound suffices.

## 3. Unconditioned Gaussian comparison for residual lists

Write \(q=1-e^{-x}\), and \(W_R(Z)\) for the indicator that \(X_j\le x\) for every \(j\in D_R\). We prove for \(|R|\le2\)
\[
             \mathbb E W_R(Z)-q^{d-|R|}=O_*(\nu)+o_*(\tau).
 \tag{5}
\]
Here the list is conditioned, not the Gaussian. Taking \(R\) empty and integrating in \(dx\) proves (1), since the independent maximum has mean \(H_d\) by integrating \(1-q^d\).

Use the interpolated Gaussian coordinates \(Y_j=v_j^*G\) with
\[
        v_j=\sqrt s\,u_j\oplus\sqrt{1-s}\,e_j,\qquad 0\le s\le1,
\]
for orthonormal auxiliary coordinates \(e_j\). They satisfy \(\sum w_jv_j v_j^*\le I\): their weighted Gram matrix is a convex combination of the frame projection and \(\operatorname{diag}(w_j)\). Write \(F(s)\) for the probability all selected residual coordinates have squared moduli at most \(x\). For \(0<s<1,\ x>0\), differentiate the nonsingular complex Gaussian density and integrate by parts in the disks. Each ordered pair \(j\ne k\) contributes to \(F'(s)\) an integral over \(Y_j=\sqrt x e^{i\theta},Y_k=\sqrt x e^{i\varphi}\) of the following form:
\[
 \Pr(j,k\in D_R)\cdot x (u_j^*u_k)e^{i(\varphi-\theta)}
          h_s(\theta,\varphi)\, L_s(\theta,\varphi)\,
                    \frac{d\theta\,d\varphi}{(2\pi)^2}.
 \tag{6}
\]
Here \(L_s\) is the probability of the remaining disks given this selection and these values, and \(h_s\) is the joint two-coordinate density times \(\pi^2\). In detail, the derivative of a circular complex Gaussian density of covariance \(\Gamma\) is \(\sum\dot\Gamma_{jk}\partial_{y_j}\partial_{\bar y_k}\) applied to the density, by direct differentiation. Each disk derivative contributes \(-\bar y_j\delta(|y_j|^2-x)\) or its conjugate; \(\pi^{-1}d^2y=d(|y|^2)d\theta/(2\pi)\). This gives (6). Bounds below are integrable up to \(s=1\), where continuity follows from non-atomic scalar marginals.

For \(\rho=\rho_{jk},\ r=s\rho\), a phase shift puts \(h_s\) in the form
\[
        (1-r^2)^{-1}\exp[-2x(1-r\cos\theta')/(1-r^2)].
\]
Its angular mean is at most
\[
       \frac{C e^{-2x/(1+r)}}{(1-r^2)\sqrt{1+rx/(1-r^2)}} ,
 \tag{7}
\]
by bounding \(1-\cos\theta'\) below by a constant times the squared angular distance to zero. The remaining probability is bounded by (4), even after conditioning on the inclusion of a further specified vertex and omitting its disk.

**Large pairs, \(\rho\ge1/2\).** Integrating \(x\rho\) times (7) in \(s\) gives at most \(C e^{-x}e^{-\kappa x(1-c_{jk})}\) for some absolute \(0<\kappa<1/4\), decreasing it if needed. Indeed use \(dr=\rho\,ds\); for \(r\le1/4\) use \(C x e^{-8x/5}\), and above \(1/4\) integrate \(C\sqrt{x/(1-r)}e^{-x}e^{-x(1-r)/2}\). Multiplying by \(w_jw_k(1-c_{jk})\) and the damping in (4), and summing, gives \(O_*(\nu)\) since \(c_{jk}\ge1/4\) and
\(e^{-\kappa x(1-c)}=e^{-\kappa\ell(1-c)}m^{\kappa(1-c)}\).

**Middle pairs, \(\sigma=d^{-1/8}\le\rho<1/2\).** Use \(C x\rho e^{-4x/3}\) before damping and the selection probability. Since \(\rho\le c_{jk}/\sigma\), the total is \(O_*(\ell d^{1+1/8-4/3}\tau)=o_*(\tau)\).

**Small pairs, \(\rho<\sigma\).** Put \(\epsilon=\ell^{-4}\), so \(\sigma<\epsilon\) eventually. The crude angular bound is \(C x\rho e^{-2(1-\sigma)x}\). First take lists with some further \(l\in D_R\) satisfying \(\rho_{jl}>\epsilon\) or \(\rho_{kl}>\epsilon\). Use a union bound also specifying \(l\) and the selection factor \(w_jw_kw_l(1-c_{jl})\) in the first case, with the other case symmetric. The sum of these selection bounds is at most \(2d^2\epsilon^{-2}\tau\), by \(1\le c_{jl}/\epsilon^2\) in that case. With (4) this gives \(O_*(\ell\sigma\epsilon^{-2}\tau)=o_*(\tau)\); here \(d^{2\sigma}\) is bounded.

On lists with no such \(l\), the first phase harmonic in (6) integrates to zero against a constant. First replace \(h_s\) by \(h_0'=(1-r^2)^{-1}e^{-2x/(1-r^2)}\). The difference is at most \(C x\rho e^{-2(1-\sigma)x}\). By (4) the error after summing is \(O_*(\ell^2\tau/d)\), using the extra \(\rho\). Next replace the remaining disk event, for each such list, by that at a fixed pair of phases. To bound the change, use the same Gaussian on the orthogonal complement of \(\operatorname{span}(v_j,v_k)\) at both phase pairs. For any remaining \(l\), the two conditional means each have modulus at most \(C\sqrt x\,a_l\) with \(a_l=\rho_{jl}+\rho_{kl}\le2\epsilon\), and the residual variance lies in \([1-C\epsilon^2,1]\). These follow from the two-by-two inverse Gram formula since \(r\le\sigma\). If the event changes, a selected \(l\) has its centered residual squared modulus within \(C x a_l\) of \(x\), an event of probability at most \(C x a_l e^{-(1-C\epsilon)x}\); all remaining disks hold for at least one of the phase pairs. Condition on this third coordinate and inclusion, drop the list restriction on the other vertices, and apply (4) with the corresponding shifts to each of the two possibilities. The total error is bounded using
\[
  \sum_{\substack{j,k,l:\,\rho_{jk}<\sigma\\
                      \rho_{jl},\rho_{kl}\le\epsilon}}
          w_jw_kw_l \rho_{jk}(\rho_{jl}+\rho_{kl})\le C d^2\tau .
\]
Indeed \(2ab\le a^2+b^2\), and \(c\le2c(1-c)\) for the small overlaps. With \(x^2 e^{-(3-2\sigma-C\epsilon)x}\) and (4), this gives \(O_*(\ell^2\tau/d)\), as \(d^{C\epsilon}\) is bounded. The remaining integral vanishes by phase. This proves (5) by integration in \(s\).

## 4. Replacing a conditioned coordinate

For \(i\in R,\ |R|\le2,\ |z|^2=x\), let \(Z^z=Q_i Z+z u_i\). For every real or complex polynomial \(M=M(Z)\) of degree at most two in real Gaussian coordinates,
\[
  \mathbb E[|M|\,|W_R(Z^z)-W_R(Z)|]
               \le o_\circ(\sqrt{\tau_i})\,\|M\|_2 .
 \tag{8}
\]
The indicator difference uses the same residual list. We use two elementary moment bounds: \(\|M\|_4\le C\|M\|_2\), and the conditional second norm given a projection onto at most two complex dimensions of norm \(b\) is at most \(C(1+b^2)\|M\|_2\). The first follows by diagonalizing real quadratic forms and expanding fourth moments of sums of independent centered squared normals, treating the constant and linear parts separately by orthogonality of Hermite degrees. The second follows by expansion in an orthonormal Hermite basis on the conditioned coordinates and Cauchy–Schwarz; the fixed-dimensional degree-two basis has pointwise norm \(O(1+b^2)\).

When the indicators differ, some selected \(k\) changes disk status and every other disk holds at one of the two inputs. Write \(\rho=\rho_{ik},\ c=c_{ik}\). The selection probability is at most \(w_k(1-c)\). Condition on the Gaussian projection onto \(\operatorname{span}(u_i,u_k)\); the probability of the remaining disks at either specified input is at most \(C e^{-a m}\) by (4).

For \(\rho>\epsilon=\ell^{-4}\), the probability of being outside either before or after replacement is at most \(2 e^{-x(1-c)/4}\) before imposing the other disks. In fact the shifted coordinate has mean of modulus \(\rho\sqrt x\) and variance \(1-c\), so the Gaussian tail exponent is at least \(x(1-\rho)/(1+\rho)\). Summing with selection and damping gives a probability \(O_\circ(\min(\tau_i,1/\ell))\). For \(\rho\ge1/2\) use both \(\sum w_k c(1-c)=\tau_i\) (with this sum over all \(k\)) and \(\sup_{s\ge0} s e^{-\ell s/4}=O(1/\ell)\) with \(\sum w_k c=1\), trading \(x\) for \(\ell\) by \(m^{(1-c)/4}\). For \(\epsilon<\rho<1/2\) use \(C\epsilon^{-2} d^{-3/16}\tau_i\) inside the envelope. Hölder with the fourth norm thus bounds this part of (8), since
\(\min(\tau_i,1/\ell)^{3/4}\le \ell^{-1/4}\sqrt{\tau_i}\).

For \(\rho\le\epsilon\), write \(v=u_i^* Z\) and \(u_k^*Q_i Z=\sqrt{1-c}\,g\) with \(g\) independent standard complex Gaussian. A change requires
\[
        \big|\sqrt{1-c}\,|g|-\sqrt x\big|\le\rho(\sqrt x+|v|).
\]
The conditional probability given \(v\) is at most
\[
       C\rho(1+x+|v|^2)e^{-x+C\epsilon(x+|v|^2)}
\]
by bounding the length and lower endpoint of the interval of allowed squared moduli. On that interval \(|g|^2\le C(x+|v|^2)\). Use conditional Cauchy–Schwarz with the remaining disks and the conditional second norm of \(M\); this retains \(C e^{-a m/2}\) and costs \(C(1+x+|v|^2)\|M\|_2\). Integrate over \(v\) and use \(\sum_{\rho\le\epsilon}w_k\rho\le C\sqrt{d\tau_i}\). The result is \(O_\circ(\ell^2 d^{-1/2}\sqrt{\tau_i})\|M\|_2\). This proves (8).

## 5. Centered quadratic tests and the winning label

Fix \(i\), \(R=\{i\}\), and let \(C_0=Q_i B_i Q_i\). An integration by parts gives
\[
\begin{split}
 &\mathbb E[(Z^*C_0 Z-\operatorname{tr}C_0)W_R(Z)]\\
 &\quad=- e^{-x}\sum_j w_j^R\,
   \mathbb E\!\left[
   \operatorname{Re}\{\bar z\,u_j^* C_0 (z u_j+Q_j Z)\}
                W_{R\cup\{j\}}(z u_j+Q_j Z)\right],
\end{split}
 \tag{9}
\]
where \(z=\sqrt x e^{i\theta}\) uses an independent uniform phase; terms with zero weight are omitted. Indeed use \(\mathbb E\bar Z_a f=\mathbb E\partial_{Z_a} f\) on \(C_0 Z\) times the disk indicators, taking real parts. Differentiating a disk inserts its boundary delta, whose scalar density is \(e^{-x}\); conditioning the list gives (9). This can equally be done by smooth approximations: for each selected independent tuple the joint coordinate density is nonsingular, so the other disk boundaries have zero conditional measure and Gaussian polynomial moments at the single boundary are locally bounded.

In (9) replace the indicator by its unconditioned-Gaussian version \(W_{R\cup\{j\}}(Z)\), with error bounded by (8) using coordinate \(j\) and polynomial norm at most \(C(1+x)\|C_0u_j\|\). The remaining linear term in \(Z\) has zero expectation by global phase symmetry; use (5) on the constant term. Since
\[
 \sum_j w_j\|C_0u_j\|^2=\|C_0\|_F^2,\quad
 \sum_j w_j\tau_j=d\tau,\qquad
 \nu\le\tau\le1 ,
\]
the sum of the two errors is \(O_\circ(\ell d^{-1/2}\sqrt\tau)\|C_0\|_F\) by Cauchy–Schwarz and \((1+x)e^{-x}=(1+x)m/d\). Finally
\[
 \left|\sum_j w_j^R u_j^* C_0u_j-\operatorname{tr}C_0\right|
 \le\sum_j w_j c_{ij}(1-c_{ij})\|C_0\|_F=\tau_i\|C_0\|_F
\]
because \(C_0=Q_i C_0 Q_i\). Consequently (9) equals
\[
    -x e^{-x}q^{d-2}\operatorname{tr}C_0+
             o_\circ(\sqrt{\tau_i}+\sqrt\tau)\|C_0\|_F .
 \tag{10}
\]

To evaluate the winning test, condition on \(i\in D,\ u_i^*Z=z,\ |z|^2=x\). In the residual Gaussian representation the test is \(M=(Q_i Z+z u_i)^*B_i(Q_i Z+z u_i)\). It has mean \(m_i(x)=\operatorname{tr}B_i+(x-1)b_i\) and second norm at most \(C(1+|x-\ell|)R_i\) by the quadratic variance formula \(\|C_0\|_F^2+2x\|Q_iB_i u_i\|^2\). That \(i\) wins is the event \(W_R(Z^z)=1\). Replace the indicator by \(W_R(Z)\) using (8). The linear term vanishes, the centered quadratic term gives (10), and the mean term gives \(m_i(x)q^{d-1}\) up to \(o_\circ(\sqrt\tau)R_i\) by (5), since
\[
       \nu\le\min(\tau,C/\ell)\le C'\sqrt{\tau/\ell}.
\]
Thus
\[
 \mathbb E Z^* B_J Z
   =\sum_i w_i\int_0^\infty e^{-x}
   \left[
     m_i(x)q^{d-1}-x e^{-x} q^{d-2}\operatorname{tr}(Q_i B_i Q_i)
                +o_\circ(\sqrt{\tau_i}+\sqrt\tau)R_i
   \right]dx .
\]
Both displayed main terms sum to zero at every \(x\) by the centering assumptions. The error is integrable against \(m\,dx\) by the envelope convention, proving (2). \(\square\)

The standard volume-sampling identity, geometric Gaussian Brascamp–Lieb inequality and Gaussian covariance interpolation are not new. The relative estimates here concern their combination for volume-sampled complex coordinates and arbitrary marked quadratic scores, with no loss independent of the frame deficit.
