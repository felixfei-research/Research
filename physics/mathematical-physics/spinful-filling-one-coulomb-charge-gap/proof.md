# A uniform charge gap for the spinful filling-one Coulomb lowest Landau level

**Felix Dongting Fei**  
December 17, 2026

**Abstract.** On square tori with increasing magnetic flux, the all-spin charge activation energy of the spinful Coulomb Hamiltonian projected to the lowest Landau level at filling one is bounded away from zero. This holds at zero Zeeman energy. The proof uses an integer-occupation detector with sufficiently rapid Fourier decay to compare its translation-averaged square with the positive Coulomb form.

## Statement

**Theorem.** Let the square torus have area \(A=2\pi M\), where \(M\) is the integer flux, and take magnetic length one and zero twists. There are two spin states and zero Zeeman energy. Project the zero-mean periodic Coulomb interaction, with nonzero Fourier coefficients \(2\pi/|q|\), to the lowest Landau level. Write \(E_M(n)\) for its ground energy on the full fixed-\(n\) Hilbert space, without a restriction on total spin. There exists \(c>0\) such that, for all sufficiently large \(M\),
\[
 E_M(M+1)+E_M(M-1)-2E_M(M)\ge c.
\]
The shifted form \(F\) defined below also obeys a lower bound linear in \(|n-M|\) for \(1\le |n-M|\le \kappa M\) with a fixed sufficiently small \(\kappa>0\).

This is a charge activation bound. It does not assert a neutral gap, an exact activation value or skyrmion optimality. Landau-level mixing, disorder and fractional fillings are outside the model. Physical units are \(e^2/(\varepsilon\ell_B)\).

## Fourier model

Put \(L=\sqrt A\), \(a=2\pi/L=L/M\), and \(q=a(j,k)\). In the orbital space \(\mathbb C^M\), index the sampling positions by \(x_l=al\) modulo \(M\). Use the magnetic Weyl representation
\[
 (T_{j,k}v)_l=e^{i ja(x_l+ka/2)}v_{l+k}.
\]
The scalar class is \((j,k)=(0,0)\pmod M\); the displayed convention fixes reflection and phase choices. Projection of the physical Fourier density at \(q\) to the lowest Landau level gives \(e^{-|q|^2/4}T_{j,k}\), by the cyclotron oscillator vacuum form factor and torus magnetic translations. Define \(\rho_q=d\Gamma(T_{j,k}\otimes I_2)\) and the positive form
\[
 F=\frac{1}{2A}\sum_{q\ {\rm nonscalar}}
       \frac{2\pi}{|q|}e^{-|q|^2/2}\rho_q^*\rho_q .
\]
On the \(n\)-particle space the projected pair Hamiltonian is \(F+bn^2-dn\), with \(d\) real and \(b\ge0\). Indeed the distinct-particle contribution of a Fourier mode is exactly \(\rho_q^*\rho_q-n\) after factoring out the squared form factor; each nonzero scalar mode has density of modulus \(n\), and the zero mode is absent. At \(n=M\) the filled one-spin determinant has \(F=0\): second quantization of a traceless orbital matrix annihilates it. It thus suffices to bound \(F\) below for \(n=M\pm1\); the second difference adds \(2b\ge0\).

## Integer occupations

Fix \(0<r<1/2\). For a positive operator \(B\) with nonzero eigenvalues \(1,r,\ldots,r^{J-1}\), define
\[
 X_B=d\Gamma(B\otimes I_2)-\operatorname{tr}B,\qquad
 Y_B=d\Gamma(B^2\otimes I_2)-\operatorname{tr}B^2.
\]
In a joint occupation basis,
\[
 X_B=\sum_{j<J}r^j d_j,\qquad
 Y_B=\sum_{j<J}r^{2j}d_j,\qquad d_j\in\{-1,0,1\}.
\]
If \(j_0\) is the first nonzero index, then
\[
 |X_B|\ge r^{j_0}\left(1-\frac{r}{1-r}\right),
 \qquad |Y_B|\le \frac{r^{2j_0}}{1-r^2}.
\]
Hence \(|Y_B|\le C_r X_B^2\), also in the zero case. Let \(B_g\) be the translates under the \(M^2\) clock and shift unitaries. Their twirl is the normalized trace times the identity, since clock and shift generate the full matrix algebra. Consequently in any normalized \(n\)-particle state \(\psi\),
\[
 \bigl(\operatorname{tr}B^2\bigr)|n/M-1|
   =\left|\operatorname{avg}_g\langle Y_{B_g}\rangle\right|
   \le C_r\operatorname{avg}_g\|X_{B_g}\psi\|^2 .
\]
Here \(\operatorname{tr}B^2\ge1\). We next approximate \(B\) by an operator with rapid Weyl decay.

## A periodized oscillator detector

In \(L^2(\mathbb R)\), let \(h_j\) be the normalized Hermite functions, with \(h_0=\pi^{-1/4}e^{-x^2/2}\). The plane operator \(K=\sum_{j\ge0}r^j|h_j\rangle\langle h_j|\) has the Mehler kernel, and its Weyl characteristic is
\[
 \chi(u,v)=\int_{\mathbb R}K(x-v/2,x+v/2)e^{-iux}\,dx
   =\frac{1}{1-r}
      \exp\left[-\frac{1+r}{4(1-r)}(u^2+v^2)\right].
\]
This follows by Gaussian integration in the Mehler representation or by summing the Laguerre generating function. With \(x_l\in[-L/2,L/2)\), put
\[
 (Pf)_l=\sqrt a\sum_{m\in\mathbb Z}f(x_l+mL),\qquad
 A_M=\sum_{j\ge0}r^j|Ph_j\rangle\langle Ph_j|.
\]
The exact torus Weyl expansion is
\[
 A_M=\frac1M\sum_{j,k\in\mathbb Z}\chi(ja,ka)T_{j,k}.
\]
For row \(l\) and column \(l'\) only \(k\equiv l'-l\pmod M\) contributes. For each such \(k\), inversion in \(u=ja\) and Poisson summation give
\[
 \frac1M\sum_j\chi(ja,ka)e^{ija(x_l+ka/2)}
   =a\sum_m K(x_l+mL,x_l+ka+mL).
\]
The normalization is \(1/(Ma)=1/L=a/(2\pi)\). Summing over the congruence class of \(k\) gives
\(a\sum_{m,m'}K(x_l+mL,x_{l'}+m'L)\), the sampled kernel of \(A_M\). The sums converge absolutely by the Mehler Gaussian and the Hermite estimates below. The inverse formula uses the real symmetric kernel, and shifting \(k\) by a period retains the displayed midpoint phases.

## Quantitative truncation

For each fixed Schwartz seminorm \(p(f)=\sup_x(1+|x|)^k|f^{(l)}(x)|\), one has \(p(h_j)\le C(1+j)^C\). This follows by the oscillator ladder identities for \(x\) and \(\partial\), then the one-dimensional \(H^1\) embedding into \(L^\infty\). In particular \(\|Ph_j\|\le C(1+j)^C\) uniformly: for the principal samples use rapid decay and \(a\sum_l(1+|x_l|)^{-2}\le C\). For each nonzero image \(m\), its \(\ell^2\)-norm is bounded by
\(C(1+j)^C\sqrt L[(|m|-1/2)L]^{-s}\); sum over \(m\ne0\) with fixed \(s\ge2\).

For \(j,k<J\), each fixed \(s\) gives
\[
 |\langle Ph_j,Ph_k\rangle-\delta_{jk}|
    \le C_s(1+J)^{C_s}M^{-s}.
\]
Indeed rapid decay replaces periodized vectors by principal samples, extends their scalar product to all line-grid samples, and allows Poisson summation on \(h_jh_k\). Its Fourier transform has arbitrary polynomial decay, with constants polynomial in \(1+J\), by the derivative bounds and integration by parts. Either endpoint of the half-open representative interval at even \(M\) gives the same negligible tail bound.

Take \(J=\lceil C_r\log M\rceil\) with \(C_r\) large, so \(\sum_{j\ge J}r^j\|Ph_j\|^2=O(M^{-4})\). Let \(U\) be the \(M\times J\) column map of the retained vectors, and \(G=U^*U\). Taking \(s\) sufficiently large gives \(G=I+O(M^{-4})\) in operator norm. Then \(V=UG^{-1/2}\) is isometric, and \(B=V\operatorname{diag}(r^j)V^*\) has the required spectrum. The bounded trace of \(\operatorname{diag}(r^j)\) gives
\[
 \|U\operatorname{diag}(r^j)U^*-B\|_1
   \le C\|G^{1/2}-I\|=O(M^{-4}),\qquad
 \|A_M-B\|_1=O(M^{-4}).
\]
Uniformly over translates and all particle numbers,
\(\|X_{A_{M,g}}-X_{B_g}\|\le3\|A_M-B\|_1\), because
\(\|d\Gamma(D\otimes I_2)\|\le2\|D\|_1\) on Fock space for Hermitian \(D\).
The trace bounds also give \(\|X_{A_{M,g}}\|+\|X_{B_g}\|\le C\).
We obtain
\[
 \operatorname{avg}_g\|X_{A_{M,g}}\psi\|^2
   \ge c|n/M-1|-O(M^{-4}).
\]

## Comparison with the Coulomb form

Fold the Weyl expansion of \(A_M\) into the \(M^2\) classes, keeping their phases. The coefficients satisfy
\(|a_\alpha|\le M^{-1}\sum_{q\in\alpha}\chi(q)\).
The scalar component of \(X_{A_M}\) is \((\operatorname{tr}A_M)(n/M-1)\). Distinct nonscalar classes have orthogonal characters under Weyl translation, so
\[
 \operatorname{avg}_g\|X_{A_{M,g}}\psi\|^2
   =(\operatorname{tr}A_M)^2(n/M-1)^2
      +\sum_{\alpha\ne0}|a_\alpha|^2\|\rho_\alpha\psi\|^2 .
\]
For \(w(q)=(2\pi/|q|)\exp(-|q|^2/2)\), weighted Cauchy--Schwarz gives
\[
 |a_\alpha|^2
  \le M^{-2}\left(\sum_{q\in\alpha}w(q)\right)
             \left(\sum_{q\in\alpha}\frac{\chi(q)^2}{w(q)}\right),
 \qquad
 \frac{\chi(q)^2}{w(q)}
   =C_r |q|\exp\left[-\frac{r}{1-r}|q|^2\right].
\]
The second sum is bounded uniformly in \(M,\alpha\): aliases are on a translated grid with spacing \(L\). It follows that
\[
 \sum_{\alpha\ne0}|a_\alpha|^2\|\rho_\alpha\psi\|^2
   \le \frac{2A}{M^2}C F[\psi]=\frac{C'}{M}F[\psi].
\]
For \(|n-M|=1\) the scalar term is \(O(M^{-2})\), so the detector bound implies \(F[\psi]\ge c>0\) for large \(M\). More generally, the quadratic scalar term can be absorbed by the linear term for \(1\le|n-M|\le\kappa M\) with fixed small \(\kappa\), yielding \(F[\psi]\ge c|n-M|\). The interval is essential: \(F=0\) at empty and full orbital-spin filling. The first claim now follows from the Fourier-model second difference.

## Related work

* S. L. Sondhi, A. Karlhede, S. A. Kivelson and E. H. Rezayi, [Skyrmions and the crossover from the integer to fractional quantum Hall effect at small Zeeman energies](https://doi.org/10.1103/PhysRevB.47.16419), Phys. Rev. B **47**, 16419 (1993), derived the charged mechanism in the long-wavelength sigma model.
* A. H. MacDonald, H. A. Fertig and L. Brey, [Skyrmions without Sigma Models in Quantum Hall Ferromagnets](https://arxiv.org/abs/cond-mat/9510080), studied the zero modes of the hard-core model.
* S. Dickmann, [Activation Energy in a Quantum Hall Ferromagnet and Non-Hartree-Fock Skyrmions](https://doi.org/10.1103/PhysRevB.65.195310), Phys. Rev. B **65**, 195310 (2002), studied microscopic rotation and excitonic descriptions of activation. Those calculations are distinct from the uniform lower bound over all spin sectors of the finite-volume projected Coulomb model proved here.
