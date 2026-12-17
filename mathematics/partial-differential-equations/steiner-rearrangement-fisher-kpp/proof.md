# Axis-Aligned Steiner Rearrangement Can Slow Fisher–KPP Propagation

Felix Dongting Fei · December 17, 2026

[Proof](proof.md) · [PDF](proof.pdf) · [LaTeX](proof.tex) · [Cite](citation.bib)

## Question and result

Let the period cell be a rectangular box with side lengths \(L_1,\dots,L_N\). For a positive smooth periodic growth rate \(\mu\), take \(u_t=\Delta u+\mu(x)u(1-u)\). Write \(k_\xi(\mu)\) for the periodic principal eigenvalue, with a positive periodic eigenfunction, of
\[
 P_{\xi,\mu}=-\Delta-2\xi\cdot\nabla-(|\xi|^2+\mu),\qquad \xi\in\mathbb R^N.
\]
For a unit vector \(e\), the minimal pulsating-front speed and the spreading speed from compactly supported nontrivial nonnegative data, respectively, are
\[
 c_e^*(\mu)=\min_{\lambda>0}\frac{-k_{\lambda e}(\mu)}{\lambda},
 \qquad
 w_e^*(\mu)=\min_{\xi\cdot e>0}\frac{-k_\xi(\mu)}{\xi\cdot e}.
 \tag{1}
\]
These are distinct variational problems. We use the periodic KPP formulas and sign convention in [1, (8)–(10)].

Let \(\mu^\star\) denote successive periodic Schwarz rearrangements on coordinate fibers as in [1, §1.4]. Each fiber is centered at its cell midpoint and decreases away from there. Nadin proved the favorable eigenvalue and front-speed comparisons in one dimension and gave a higher-dimensional counterexample using an oblique direction parallel to \((1,-1)\). At the end of §1.4 he left the case of a coordinate direction, such as \(e=e_1\), open.

**Theorem.** On every rectangular period cell in every dimension \(N\ge2\), for any prescribed coordinate axis, there are positive real-analytic growth rates arbitrarily close to a constant such that, in that axis direction,
\[
 k_{\lambda_0 e}(\mu^\star)>k_{\lambda_0 e}(\mu),\qquad
 c_e^*(\mu^\star)<c_e^*(\mu),\qquad
 w_e^*(\mu^\star)<w_e^*(\mu)
 \tag{2}
\]
for the same pair of media and some \(\lambda_0>0\). The example is independent of the order of coordinate rearrangements. In the square of side \(2\pi\) we may take background and \(\lambda_0\) both equal to \(1\), and any contrast parameter \(0<\varepsilon\le10^{-4}\) in (3) below.

## Construction

Relabel the axis as the first, with \(e=e_1\) (the negative sign works as well). Set
\[
 a=2\pi/L_1,\quad b=2\pi/L_2,\quad A=a^2,\quad B=b^2,\quad
 X=a(x_1-L_1/2),\quad Y=b(x_2-L_2/2),\quad t=\cos Y .
\]
Take \(M=(A+3B)/4,\ \lambda_0=\sqrt M\), and
\[
 \begin{alignedat}{2}
 m&=2t+\cos X+t\sin X,\qquad &\mu&=M+\varepsilon m,\\
 m^\star&=2t+\sqrt{1+t^2}\cos X,\qquad &\mu^\star&=M+\varepsilon m^\star .
 \end{alignedat}
 \tag{3}
\]
For fixed \(Y\), the oscillatory term in \(m\) is a translate of \(\sqrt{1+t^2}\cos X\). Thus centering the first coordinate gives exactly \(m^\star\). Both profiles are strictly increasing in \(t\) at fixed \(X\): their derivatives are \(2+\sin X\) and \(2+t\cos X/\sqrt{1+t^2}\). The second coordinate is therefore already rearranged before and after the first step. The remaining coordinates are inactive. Both profiles have mean zero and sup norm below \(4\); take \(0<\varepsilon<M/4\).

## A uniform estimate and the two minimizations

Use cell averages \(\langle\cdot\rangle\), normalized \(L^2\) norms, and Fourier coefficients in the frequency lattice \(\mathcal L=\prod_j (2\pi/L_j)\mathbb Z\). Let \(h\) be real smooth periodic of mean zero, \(\|h\|_\infty\le H\). Put \(\sigma=\min_{q\in\mathcal L\setminus\{0\}}|q|^2\). On the mean-zero subspace, the inverse \(R_\xi\) of \(-\Delta-2\xi\cdot\nabla\) has multiplier \((|q|^2-2i\xi\cdot q)^{-1}\), hence norm at most \(1/\sigma\), uniformly for all real \(\xi\).

Normalize the positive principal eigenfunction of \(P_{\xi,M+\varepsilon h}\) to \(1+v\) with \(\langle v\rangle=0\), and set \(\nu=k_\xi(M+\varepsilon h)+|\xi|^2+M\). Averaging the equation yields
\[
 \nu=-\varepsilon\langle h(1+v)\rangle=-\varepsilon\langle hv\rangle,\qquad
 |\nu|\le\varepsilon H,
\]
using positivity for the bound. With \(P f=f-\langle f\rangle\), the projected equation reads
\[
 v=R_\xi\{\varepsilon h+\varepsilon P(hv)+\nu v\}.
\]
For \(2\varepsilon H<\sigma\) this gives
\[
 \|v\|_2\le\frac{\varepsilon\|h\|_2}{\sigma-2\varepsilon H},\qquad
 \|v-\varepsilon R_\xi h\|_2\le\frac{2\varepsilon H}{\sigma}\|v\|_2 .
\]
Consequently, uniformly for all real tilts,
\[
 \begin{split}
 |\nu|&\le \frac{\varepsilon^2\|h\|_2^2}{\sigma-2\varepsilon H},\\
 |\nu+\varepsilon^2 Q_\xi(h)|&\le
 \frac{2\varepsilon^3H\|h\|_2^2}{\sigma(\sigma-2\varepsilon H)},\\
 Q_\xi(h)&=\langle hR_\xi h\rangle
 =\sum_{q\ne0}|\widehat h(q)|^2
 \frac{|q|^2}{|q|^4+4(\xi\cdot q)^2}.
 \end{split}
 \tag{4}
\]
The last formula pairs opposite frequencies. Subtracting the inverse multipliers also gives
\[
 |Q_\xi(h)-Q_\eta(h)|
 \le 2\sigma^{-3/2}\|h\|_2^2|\xi-\eta|.
 \tag{5}
\]

For either minimization (1), write \(p=\xi\cdot e>0\), restricting to \(\xi=p e\) for \(c_e^*\). Assume \(\varepsilon H<M\). The objective is continuous in \(\xi\): one may bound \(k_\xi\) between the minimum and maximum of \(P_{\xi,\mu}\phi_\eta/\phi_\eta\) for a fixed positive principal eigenfunction at \(\eta\), by comparison at the extrema of the eigenfunction ratio. It is bounded below by \((|\xi|^2+M-\varepsilon H)/p\), so a global minimizer exists. For \(\xi_0=\sqrt M e\), the homogeneous objective is exactly
\[
 (|\xi|^2+M)/p=2\sqrt M+|\xi-\xi_0|^2/p.
\]
Comparing a minimizer \(\xi\) with \(\xi_0\) and applying (4) gives
\[
 |\xi-\xi_0|^2\le
 \frac{\varepsilon^2\|h\|_2^2}{\sigma-2\varepsilon H}
 \left(1+\frac{p}{\sqrt M}\right).
 \tag{6}
\]
Since \(p\le\sqrt M+|\xi-\xi_0|\), every such minimizer satisfies \(|\xi-\xi_0|=O(\varepsilon)\). In particular \(p\) stays bounded away from zero. Evaluating at \(\xi_0\) gives an upper bound for each minimum; at a minimizer discard the nonnegative homogeneous excess and use (4)–(6) for the lower bound. For either speed \(s_e\) this yields
\[
 s_e(M+\varepsilon h)
 =2\sqrt M+\frac{\varepsilon^2}{\sqrt M}Q_{\xi_0}(h)+O(\varepsilon^3).
 \tag{7}
\]
This argument does not assume the perturbed minimizer stays fixed, or that the two speeds coincide.

## Fourier comparison

At \(\xi_0\), the modes with first frequency zero contribute exactly the same amount for \(m,m^\star\), since their first-coordinate average is \(2t\). The remaining frequencies have first component \(\pm a\) and second component \(n b\), with weight
\[
 W_n=\frac{A+n^2B}{(A+n^2B)^2+4MA},\qquad W_0=\frac1{A+4M}.
\]
For \(n\ne0\), the sign of \(W_n-W_0\) is that of \(4M-A-n^2B\), by cross multiplication. Hence \(W_1>W_0\), but \(W_n<W_0\) for \(|n|\ge2\). In \(m\), the masses outside the shared modes are \(1/2\) at \(n=0\) and \(1/4\) at \(|n|=1\). In \(m^\star\), the factor \(\sqrt{1+\cos^2Y}\) is \(\pi\)-periodic, so only even \(n\) occur, and the total mass is \(\langle (1+t^2)\cos^2 X\rangle=3/4\). Therefore
\[
 Q_{\xi_0}(m)-Q_{\xi_0}(m^\star)
 \ \ge\ \tfrac12 W_0+\tfrac14 W_1-\tfrac34 W_0
 =\tfrac14(W_1-W_0)>0.
 \tag{8}
\]
Equations (4) and (7) now prove all of (2) for sufficiently small positive \(\varepsilon\). The same proof works for any fixed background satisfying \(A+B<4M\le A+4B\).

**Numerically specified example, with rational error bounds.** In the \(2\pi\)-square, \(M=\sigma=1\), \(W_0=1/5,\ W_1=1/4\). The unshared contributions are \(13/80\) versus at most \(3/20\); the gap in (8) is at least \(1/80\). Both squared norms equal \(11/4\). For \(0<\varepsilon\le10^{-4}\), take \(H=4\). The first bound of (4) is less than \(3\varepsilon^2\); by (6) the distance \(r=|\xi-\xi_0|\) of any minimizer satisfies \(r^2\le3\varepsilon^2(2+r)\), so \(r<1\) and then \(r<3\varepsilon\). At an original-medium minimizer, or at \(\xi_0\), (5) costs at most \(33\varepsilon\) in the difference of quadratic forms. The sum of both cubic error bounds in (4) is at most \(44\varepsilon^3/(1-8\varepsilon)<45\varepsilon^3\). Thus
\[
 k_\xi(\mu^\star)-k_\xi(\mu)
 \ge \varepsilon^2(1/80-78\varepsilon)>0 .
\]
At the minimizer for the original medium the rearranged objective is strictly smaller. This certifies each actual speed decrease separately, without relying on an unspecified smallness threshold.

## Scope and source

The comparison fails even when only rearrangement along the propagation axis is effective. This is not a claim about the optimizer under a volume constraint, about two-valued media, or about the self-adjoint case \(\xi=0\).

[1] G. Nadin, *The Effect of the Schwarz Rearrangement on the Periodic Principal Eigenvalue of a Nonsymmetric Operator*, SIAM J. Math. Anal. **41** (2010), 2388–2406, [DOI](https://doi.org/10.1137/080743597). [Author manuscript](https://arxiv.org/pdf/1609.01442): pp. 4–7, especially the final paragraph of §1.4 on p. 7; §3, pp. 14–15, for Proposition 3.1 on background shifts and the oblique construction proving Proposition 1.3.
