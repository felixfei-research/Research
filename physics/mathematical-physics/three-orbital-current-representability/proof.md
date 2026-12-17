# Three spinless orbitals with prescribed density and paramagnetic current

**Felix Dongting Fei**  
December 17, 2026

**Abstract.** We construct a single determinant of three spinless orbitals with a prescribed number density and paramagnetic current on \(\mathbb R^3\). The construction has no velocity or curl growth condition when the velocity is continuous and its distributional curl is locally Lipschitz, and it gives global finite kinetic energy under the weighted velocity-energy and product-decay conditions of Lieb and Schrader. Two separately normalized orbital fractions permit phase corrections in two coordinates while leaving the weighted total current unchanged.

## Question and scope

Lieb and Schrader, [Phys. Rev. A 88, 032516 (2013)](https://doi.org/10.1103/PhysRevA.88.032516), [arXiv:1308.2664v2](https://arxiv.org/pdf/1308.2664v2), abstract and §1, explicitly leave the non-curl-free case \(N=3\) open. Here one prescribes \(\rho,v\) on all of \(\mathbb R^3\), \(j=\rho v\) even at nodes; one asks for a single normalized spinless determinant with global real phases, not a ground state. See their §2, (2.6)–(2.14), and §4 after (4.5). Their Thm. 4.1 (p. 7) for \(N\ge4\) distinguishes bare existence from finite kinetic energy. The latter adds finite density and current energies and (4.1); the former does **not** assume (4.1). Their §1 explicitly leaves function-space details aside and speaks of differentiability. The theorem below specifies the differentiability needed for the construction.

**Theorem.** Let \(\rho\ge0,\ \int_{\mathbb R^3}\rho=3,\ \sqrt\rho\in H^1(\mathbb R^3)\). Let \(v\) be continuous with distributional curl \(w\in W^{1,\infty}_{\rm loc}(\mathbb R^3;\mathbb R^3)\). Then there are three orthonormal orbitals in \(L^2\cap H^1_{\rm loc}\), of the form
\[
\phi_i=\sqrt{\rho a_i}\,e^{i\chi_i},\qquad a_i>0,\quad \sum_i a_i=1,
\]
with smooth fractions uniformly separated from zero and real single-valued locally Lipschitz phases. Their determinant has exactly density \(\rho\) and paramagnetic current \(j=\rho v\) a.e. No growth or global bound on the velocity or curl is imposed. For \(C^1\) curl the phases are \(C^1\); smooth \(v\) gives smooth phases.

If additionally \(\int\rho|v|^2<\infty\) and, for some \(\delta>0\),
\[
 |w|+|\nabla w|\ \le M m(x)m(y)m(z),\qquad m(t)=(1+t^2)^{-(1+\delta)/2},                 \tag{A}
\]
the three orbitals lie in \(H^1\) globally, hence the determinant has finite kinetic energy. This is the full finite-energy regime of (4.1) with \(N=3\), not a small-vorticity or bounded-velocity subcase. The usual additional condition on integrated divergence of \(j\), if imposed, is not needed for the construction.

For clarity, if (A) is stated with everywhere differentiable \(v\) and classical curl with bounded first derivatives as in the source, \(w\) is locally Lipschitz by the one-variable mean value theorem. It agrees with the distributional curl even if \(Dv\) was not assumed continuous: circulation on every coordinate rectangle equals the flux of continuous \(w\). Indeed, if their discrepancy were nonzero, successive subdivision into four similar rectangles gives nested rectangles retaining at least the original absolute discrepancy per area, by additivity. At their common point the affine approximation to \(v\) and continuity of \(w\) force this ratio to tend to zero (the boundary error is \(o(\mathrm{diameter})\) times the perimeter). The rectangle identity passes to spatial mollifications, for which it implies the classical curl identity by differentiation, and then to distributions.

## Proof

**1. A horizontal primitive.** Work in right-handed coordinates \(x,y,z\). Using the locally Lipschitz representative of \(w\), set
\[
 B_1=\int_0^z w_2(x,y,t)\,dt,\qquad
 B_2=\int_0^x w_3(s,y,0)\,ds-\int_0^z w_1(x,y,t)\,dt,\qquad B_3=0.
\]
These are locally Lipschitz. The first two components of \(\nabla\times B\) are \(w_1,w_2\), and the third is
\[
 w_3(x,y,0)-\int_0^z(\partial_xw_1+\partial_yw_2)(x,y,t)\,dt=w_3(x,y,z)
\]
by \({\rm div}\,w=0\) and Fubini. Thus \(v-B=\nabla\Phi\) for a global real \(C^1\) function \(\Phi\): one can mollify this continuous closed form, integrate each mollification on radial segments from the origin and pass locally uniformly to the limit in both the primitives and their gradients.

**2. Fraction coordinates.** Choose \(0<\epsilon<1/6\), write \(t_1=x,t_2=y\), and set \(L=\int_{\mathbb R}m,\ F(t)=L^{-1}\int_{-\infty}^t m\). Use any \(\delta>0\) for bare existence and the \(\delta\) of (A) otherwise. For \(i=1,2\), define
\[
 a_i(t_i)=\tfrac13+\epsilon\left(F(t_i)-\tfrac13\int_{\mathbb R^3}\rho(X)F(X_i)\,dX\right),\qquad a_3=1-a_1-a_2.
\]
Then every \(\int\rho a_i=1\), all \(a_i\ge1/3-2\epsilon>0\), and \(a_i'=(\epsilon/L)m(t_i)>0\) for \(i=1,2\). In particular, there is no conflict between independence of the two coordinates, normalization and positivity of the remaining fraction.

Write \(u_i=B_i/a_i'\) for \(i=1,2\). Identifying vector fields and one-forms gives
\[
 v\cdot dX=d\Phi+u_1\,da_1+u_2\,da_2
 =d(\Phi+a_1u_1+a_2u_2)-a_1\,du_1-a_2\,du_2.                    \tag{B}
\]
This is valid for locally Lipschitz \(u_i\) by the weak product rule.

**3. Independent orthogonalization.** Use [Lazarev–Lieb, Theorem 1.1 and Corollary 1.2](https://arxiv.org/pdf/1205.5059#page=2), also Lieb–Schrader Thm. 4.3: for finitely many complex integrable functions one can kill their integrals simultaneously by multiplication by \(e^{ih(t)}\), where \(h\) is a real compactly supported smooth function of any one prescribed coordinate \(t\). Indeed, integrate the other coordinates out and use the one-dimensional theorem, splitting into real and imaginary parts if needed.

First take \(h_1(x)\) for the one integrand
\(\rho\sqrt{a_1a_3}e^{-iu_1}\), and put \(\theta_1=-u_1+h_1(x)\). Next take \(h_2(y)\) for the two integrands
\[
 \rho\sqrt{a_2a_3}e^{-iu_2},\qquad
 \rho\sqrt{a_2a_1}e^{-iu_2-i\theta_1}.
\]
All are \(L^1\) regardless of the growth of \(u_i\). Put \(\theta_2=-u_2+h_2(y),\ \theta_3=0\). The functions \(\sqrt{\rho a_i}\,e^{i\theta_i}\) are now exactly orthonormal. Define
\[
 H_i(t)=\int_0^t a_i(s)h_i'(s)\,ds,\qquad
 \tau=\Phi+\sum_{i=1}^2(a_i u_i-H_i(t_i)),\qquad
 \chi_i=\tau+\theta_i.
\]
A common phase does not change the Gram matrix. Since \(dH_i=a_i\,dh_i\), equation (B) gives
\[
 \sum_{i=1}^3a_i\,d\chi_i=d\tau+\sum_{i=1}^2a_i\,d\theta_i=v\cdot dX.
\]
The key compatibility is that each \(h_i\) uses precisely the one coordinate on which its own fraction depends, so neither phase correction forces a change to the other relative phase. Local Sobolev product rules now give \(\sum|\phi_i|^2=\rho,\ \sum\operatorname{Im}(\overline{\phi_i}\nabla\phi_i)=\rho v\), including on the zero set. By orthonormality these are the one-body quantities of \((3!)^{-1/2}\det(\phi_i(X_j))\). For the local current one only needs the first coordinate differentiated on a compact set and the other two integrated over all space, justified termwise by \(H^1_{\rm loc}\) and \(L^2\).

**4. Energy.** Under (A), \(m\le1\) and \(L<\infty\). The vertical integrals and their first derivatives are bounded in absolute value by \(C m(x)m(y)\); for the endpoint derivative use \(m(z)\le1\). The horizontal integral in \(B_2\) and its derivatives are bounded by \(C m(y)\). For its \(y\)-derivative the restriction to \(z=0\) poses no trace problem: the Lipschitz difference estimate along \(y\) with majorant \(M m(s)m(y)m(z)\) holds on almost all coordinate lines by absolute continuity and on all lines by continuity of \(w\) and of the majorant. Thus
\[
 |B_i|+|\nabla B_i|\le C m(t_i),\qquad i=1,2.
\]
Since \(m'/m\) is bounded, \(u_i\) and \(\nabla u_i\) are bounded. Hence \(\nabla\theta_i\) are bounded. So are \(\nabla\sqrt{a_i}\). Using \(\nabla\chi_i-v=\nabla\theta_i-\sum a_k\nabla\theta_k\), the exact energy split is
\[
 T=\int|\nabla\sqrt\rho|^2+\int\rho|v|^2+
 \int\rho\left(\sum_i|\nabla\sqrt{a_i}|^2+
 \sum_i a_i\left|\nabla\theta_i-\sum_k a_k\nabla\theta_k\right|^2\right)<\infty.
\]
The amplitude cross term cancels because \(\sum a_i=1\), and the phase cross term cancels by the weighted mean identity. This gives finiteness, not a data-only quantitative estimate on the derivatives of the Hobby–Rice phases. \(\square\)

## Boundaries and prior overlap

* This proves the ordinary-current result without growth restrictions for smooth data, more generally with locally Lipschitz curl, and the entire (4.1) finite-energy assertion. A merely \(C^1\) velocity without any extra local regularity of its curl need not give differentiable \(u_i\) by this proof. No assertion of \(H^1_{\rm loc}\) orbital regularity for that residual class is made here.
* The two separate energies alone do **not** imply global finite kinetic energy for arbitrary smooth velocity. For example take \(\rho=3\pi^{-3/2}e^{-|X|^2}\), \(v=(0,\sin(e^{x^2}),0)\). Here \(\int{\rm div}\,j=0\), with absolutely integrable divergence, and both energies are finite. But \(\partial_x j_2=\rho(2xe^{x^2}\cos(e^{x^2})-2x\sin(e^{x^2}))\) is not integrable in absolute value since \(\int_1^\infty |\cos t|\,dt/t=\infty\). For any finite family of \(H^1\) orbitals, \(\partial_xj_2-\partial_yj_1=2\sum_i\operatorname{Im}(\partial_x\overline{\phi_i}\,\partial_y\phi_i)\in L^1\), by smooth approximation and Cauchy–Schwarz. This elementary obstruction illustrates the known vorticity cost; it is not a claim of a new lower bound.
* The orthogonalizing theorem and the principle of adjusting phases are prior work, not the new assertion. [Lieb–Schrader, §4](https://arxiv.org/pdf/1308.2664v2#page=7) use three exceptional fractions and a residual group for \(N\ge4\). The construction above uses only two independently centered fractions, an explicit two-component primitive and a counterphase preserving the current. [Tellgren–Kvaal–Helgaker, Phys. Rev. A 89, 012515, p. 8](https://arxiv.org/pdf/1310.1246#page=8) explicitly distinguish the still-open three-orbital question from fractional occupations. Compare also [Csirik et al., Thms. 2.3–2.4](https://arxiv.org/pdf/2401.10885#page=6) on determinantal versus mixed representability and their earlier Eq. (3) on the vorticity cost. [arXiv:2611.01208, introduction](https://arxiv.org/pdf/2611.01208#page=3) concerns the Pauli–Fierz problem and does not turn the mixed-state conclusion into a rank-three projection.
* This proof does not classify \(N=2\), solve ground-state \(v\)-representability, assert that all pure and mixed current domains coincide.
