# Projective and All-POVM Isotropic Quantum Steering Thresholds Coincide in Sufficiently Large Dimensions

**Author:** Felix Dongting Fei  
**Date:** December 17, 2026  
[PDF](isotropic-steering.pdf) · [LaTeX](isotropic-steering.tex) · [Cite](citation.bib)

**Theorem.** There exists an absolute integer \(d_0\ge2\) such that for every integer \(d\ge d_0\), the isotropic state
\[
   \eta|\Phi_d\rangle\langle\Phi_d|+(1-\eta)I/d^2,
   \qquad |\Phi_d\rangle=d^{-1/2}\sum_{a=1}^d |aa\rangle,\qquad 0\le\eta\le1,
\]
has a local-hidden-state model for all POVMs, without communication, if and only if
\[
                    \eta\le\frac{H_d-1}{d-1},\qquad
                    H_d=\sum_{k=1}^d\frac1k .
 \tag{1}
\]
Equivalently this is the exact visibility for joint measurability of all depolarized POVMs in those dimensions. The Haar rank-one parent suffices. The lower bound includes standard Borel outcomes.

We do not give an effective dimension cutoff or settle every fixed dimension. Unlike an asymptotic equivalent, or even an additive \(o(1/d)\) gap, (1) asserts **equality** of the thresholds separately in every sufficiently large dimension. The proof uses the [companion paper](gaussian-maxima.md), denoted IX. It does not use any prior asymptotic steering bound.

## 1. Support reduction

After splitting finite measurements into rank-one effects and taking complex conjugates, write the Alice effects as \(w_i\overline{P_i}\), where
\[
 P_i=u_i u_i^*,\qquad \|u_i\|=1,\qquad w_i>0,\qquad
              \sum_i w_i P_i=I,\qquad p_i=w_i/d .
\]
For a Haar ray \(\psi\) on Bob's side, the achievable tuples of labeled first moments are
\(\big(\int h_i(\psi)\psi\psi^*d\mu(\psi)\big)_i\), with \(h_i\ge0,\ \sum h_i=1\). They form a compact convex set by weak-star compactness of the admissible finite tuple in \(L^\infty\). The support in any Hermitian tests \(A_i\) is \(\int\max_i\psi^*A_i\psi\,d\mu\), by pointwise maximization. The desired tuple is \(p_i[(1-\eta)I/d+\eta P_i]\). Using a standard complex Gaussian \(Z\) with covariance \(I\), whose squared length has mean \(d\) independently of the ray, separation therefore requires and suffices for this parent that
\[
 \mathbb E\max_i Z^*A_i Z\ge
     \sum_i p_i[(1-\eta)\operatorname{tr} A_i+d\eta\,u_i^*A_i u_i] .
 \tag{2}
\]
This support reduction is standard; see §7.

Subtract the same \(\sum p_i A_i\) from each test, changing both sides equally. Thus \(\sum p_i A_i=0\) and the left side is nonnegative. Unless the weighted average of \(u_i^*A_i u_i\) is positive there is nothing to prove. Otherwise scale all tests by the same positive factor to make that average \(1-1/d\), and put
\[
 A_i=P_i-I/d+B_i,\quad b_i=u_i^*B_i u_i,\quad
   \sum p_i B_i=0,\quad \sum p_i b_i=0.
\]
At (1)'s endpoint (2) is now exactly
\[
       \mathbb E G_*\ge H_d,\qquad
       X_i=|u_i^*Z|^2,\quad Y_i=Z^*B_i Z,\quad G_i=X_i+Y_i,\quad G_*=\max_i G_i .
 \tag{3}
\]

## 2. List comparison and required gains

Write \(\ell=\log d,\ Q_i=I-P_i,\ \rho_{ij}=|u_i^*u_j|,\ c_{ij}=\rho_{ij}^2\), and
\[
 \begin{split}
  \tau_i&=\sum_j w_j c_{ij}(1-c_{ij}),\qquad \tau=\sum_i p_i\tau_i,\\
  m_i&=\operatorname{tr}B_i+(\ell-1)b_i,\qquad
  R_i=|m_i|+\|B_i\|_F+\sqrt\ell\,\|Q_i B_i u_i\|,\\
  \phi(r)&=r^2/(1+r)\quad (r\ge0),\qquad V=\sum p_i\phi(R_i).
 \end{split}
\]
The norm is Frobenius. The increasing convex function \(\phi\) is comparable to \(\min(r^2,r)\); \(\phi(ar)\le\max(a,a^2)\phi(r)\) for \(a\ge0\), so the cost of a fixed finite sum is bounded by a constant times the sum of the costs. Tightness gives \(\sum_j w_j c_{ij}=1\).

Independently of \(Z\) choose \(d\) labels \(D\) with probabilities \(|\det[\sqrt{w_j}u_j]_{j\in D}|^2\), and let \(J\) maximize \(X_i\) on this list. This is a comparison rule, not by itself the asserted simulation. See IX §2 for the list identities. Define
\[
                         \mathcal L=\mathbb E(G_*-G_J)\ge0 .
\]
For fixed \(M\ge1\) call an ordered pair near when \(\ell(1-c_{ij})\le M\), and far otherwise. Put
\[
  N_i=\sum_{j:\,\mathrm{near}} w_j c_{ij}(1-c_{ij}),\quad
  F_i=\sum_{j:\,\mathrm{far}}w_j c_{ij},\qquad
  N=\sum p_i N_i,\quad F=\sum p_i F_i .
\]
In particular \(\tau\le N+F\). IX (1)–(2) give absolute \(C,\kappa>0\) such that
\[
 \mathbb E G_*\ge H_d+\mathcal L-C N-C e^{-\kappa M}\tau-o(1)(V+\tau).
 \tag{4}
\]
Indeed the IX weighted exponential deficit is at most \(N+e^{-\kappa M}\tau\). Also \(\sum p_i R_i(\sqrt{\tau_i}+\sqrt\tau)\lesssim V+\tau\) by \(0\le\tau_i\le1\), treating \(R_i\ge1\) linearly and applying \(2ab\le a^2+b^2\) otherwise.

We will show, with absolute constants independent of \(M\) except where subscripted, for any fixed sufficiently large \(M\) and all sufficiently large \(d\),
\[
       V\le C_1\mathcal L,\qquad
       F\le C_2(\mathcal L+V+N),\qquad
       \ell N\le C_M(\mathcal L+V).
 \tag{5}
\]
The estimates use three distinct gains: nearly tied list leaders, high coordinates missed by the list, and replacements of a leader by a nearly parallel direction. All constants and all sufficiently-large-dimension statements are uniform in the frame and tests. The order of choosing the constants matters; we assemble them in §6.

## 3. Nearly tied leaders control \(V\)

Call \((i,j)\) regular if
\[
 \rho_{ij}\le\ell^{-4},\qquad
 \sum_{\substack{k:\,\rho_{ik}>\ell^{-2}\\\rho_{jk}>\ell^{-2}}}w_k
                      \le d^{-1/4}.
 \tag{6}
\]
The irregular mass in every row and column with the other index weighted by \(p\) is \(o(1)\). For the first requirement this follows from \(\ell^8/d\) by tightness. For the second, the row-weighted average of the sum on the left is at most \(\ell^8/d\) by summing first over \(k\) with \(\rho_{ik}>\ell^{-2}\) (total weight at most \(\ell^4\)), then over \(j\); apply Markov's inequality.

We record a tail bound used to isolate the leaders. Put \(t=\ell+A\) with \(A>0\) a large fixed constant. Given that a regular pair is selected and that both complex coordinates \(u_i^*Z,u_j^*Z\) have prescribed values with squared moduli in \([t,t+3]\), the conditional probability that **any other selected coordinate** exceeds \(t\) in squared modulus is at most \(2e^{-A}+o(1)\), uniformly also in the phases. The same bound holds with just one selected and conditioned vertex.

To verify this, let \(s_k\) be the squared projection of \(u_k\) onto the conditioned span. The remaining inclusion weights are \(w_k(1-s_k)\), by IX §2, and \(\sum w_k s_k\le2\). The conditioned vector in the span has squared norm at most \(3(t+3)\) for large \(d\), by (6). For \(s_k\le\ell^{-4}\), the conditional mean has modulus \(O(\ell^{-3/2})\), and the variance is \(1-s_k\), so the tail is at most \(e^{-t+o(1)}\). For \(\ell^{-4}<s_k\le1/16\), total weight at most \(2\ell^4\), the tail is exponentially small in \(\ell\) by the gap to \(\sqrt t\). The remaining total weight is at most 32. Discard the exceptional \(k\)'s in the second requirement of (6) at cost at most \(d^{-1/4}\). For every other \(k\), the conditional mean has modulus at most \((\sqrt{s_k}+O(\ell^{-2}))\sqrt{t+3}\): in the two-coordinate Gaussian regression formula at most one original inner product exceeds \(\ell^{-2}\), and the inverse Gram differs from the identity by \(O(\ell^{-4})\). For a single vertex the estimate holds directly. On \(s_k\le1-\delta\) the tail thus tends to zero for any fixed \(\delta>0\), while \(s_k>1-\delta\) costs at most \(32\delta\) by the inclusion weights. This proves the bound.

For a regular pair let \(e=u_i,\ f=Q_i u_j/\|Q_i u_j\|\), \(D_{ij}=B_i-B_j\). Consider the tie test
\[
 U=\widehat Z^*D_{ij}\widehat Z,\quad
 \widehat Z=\sqrt x(e^{i\theta}e+e^{i\varphi}f)+W,\qquad
 L_{ij}=\|U\|_2 ,
\]
where \(x\) is uniform on \([t,t+1]\), phases are independent uniform, and \(W\) is an independent standard complex Gaussian on the orthogonal complement of \(e,f\). In these blocks write \(D_{ij}=\left(\begin{smallmatrix}H&C\\ C^*&E\end{smallmatrix}\right)\). For \(\mu=\mathbb E x\),
\[
 L_{ij}^2=
  [\operatorname{tr}D_{ij}+(\mu-1)\operatorname{tr}H]^2+
  \tfrac1{12}(\operatorname{tr}H)^2+
  2(\mathbb E x^2)|H_{12}|^2+2\mu\|C\|_F^2+\|E\|_F^2 .
 \tag{7}
\]
Indeed the centered diagonal term from the two equal moduli is \((x-\mu)\operatorname{tr}H\), and the other centered terms are orthogonal by phases and Gaussian moments. Also \(\|U\|_4\le C_3 L_{ij}\) with an absolute \(C_3\) independent of fixed \(A\) for large \(d\). The first two fluctuations in (7) are bounded pointwise by constant multiples of their respective standard deviations; the cross block is conditionally Gaussian with standard deviation at most \(C\sqrt\ell\|C\|_F\); diagonalizing \(E\) and expanding fourth moments of centered exponentials gives the last bound. Include the mean by the triangle inequality.

### Capturing the test scale

For regular pairs (7) implies
\[
 \begin{split}
 |b_i-b_j|+|m_i-m_j|+\sqrt\ell\,\|Q_i B_i u_i\|
       +\|(B_i-b_iP_i)-(B_j-b_jP_j)\|_F\\
 \le C_A\left[L_{ij}+\ell^{-3}(R_i+R_j)
                   +\ell(\|B_i u_j\|+\|B_j u_i\|)\right].
 \end{split}
 \tag{8}
\]
In fact \(H_{11}=b_i-u_i^*B_j u_i\), and \(H_{22}=u_j^*B_i u_j-b_j+O(\ell^{-4}\|D_{ij}\|_F)\) since \(\|f-u_j\|=O(\ell^{-4})\). Sum these to control \(b_i-b_j\) by the trace fluctuation in (7) and the cross columns. For \(m_i-m_j\) use the mean in (7) and \(\mu-\ell=O_A(1)\). For the third term use \(Q_i B_i u_i=Q_iD_{ij}u_i+Q_i B_j u_i\) and the off-diagonal estimates. For the last term remove the two diagonal entries \(b_i,-b_j\), changing \(ff^*\) to \(P_j\) at cost \(O(\ell^{-4}|b_j|)\); all other blocks are controlled in (7).

Taking \(\phi\) and averaging gives
\[
             V\lesssim_A\sum_{\mathrm{regular}}p_i p_j \phi(L_{ij}).
 \tag{9}
\]
Here are the absorption details. Averaged over **all** pairs, the sum of the four costs on the left of (8) dominates a constant times \(V\): use Jensen for the differences since \(\sum p_i b_i=\sum p_i m_i=0\). For \(T_i=B_i-b_iP_i\), the common matrix \(\sum p_i T_i\) has norm at most \(\sum p_i |b_i|\); hence the pair differences of the \(T_i\) and the \(b_i\) also control \(\sum p_i\phi(\|B_i\|_F)\). Irregular pairs cost \(o(1)V\) by the row and column bounds, each cost being at most \(C(\phi(R_i)+\phi(R_j))\). The \(\ell^{-3}\) term on the right costs \(o(1)V\). The cross columns cost \(O(\ell^2/\sqrt d)V\): for \(R_i>0\) use \(\phi(\ell\|B_i u_j\|)\le\ell^2(\|B_i u_j\|/R_i)\phi(R_i)\), and \(\sum_j p_j\|B_i u_j\|\le\|B_i\|_F/\sqrt d\). This proves (9).

### Turning a tie into gain

For \(L_{ij}>0\), (7) and the fourth norm bound give one sign for which the probability of that signed \(U\) being at least \(L_{ij}/2\) is bounded below by an absolute \(a_0>0\), by applying the second-moment inequality to \(U^2\). Now fix \(A\) so large that \(2e^{-A}<a_0/8\), increasing it also for §4. By (9), restricting to regular pairs with \(L_{ij}\ge\delta(R_i+R_j)\), \(L_{ij}>0\), leaves a sum still dominating \(c_A V\) for sufficiently small fixed \(\delta>0\). Indeed the omitted extra sum is at most \(C\delta V\). One may take just one order of each eligible unordered pair, keeping the larger eligible cost and losing at most a factor two.

For such a pair, prescribe actual squared moduli \((X_i,X_j)=(x,x+h)\) if the positive sign was obtained and \((x+h,x)\) for the negative sign, where
\[
                         0<h<b\min(L_{ij},1)
\]
for a sufficiently small fixed \(b>0\). In this test first use the same uniform \(x\) and phases and the same \(W\). The conditional vector realizing the actual complex coordinates differs from \(\widehat Z\) only in their plane, by norm \(O(\ell^{-4}\sqrt\ell+h/\sqrt\ell)\). This follows by solving for its \(f\) coordinate after fixing the \(e\) coordinate. Consequently
\[
            \|Y_i-Y_j-U\|_2\le C(\ell^{-3}+h)(R_i+R_j).
\]
For the cross term here use the second moment of a linear functional of \(W\), not its ambient length. Since \(L_{ij}\ge\delta(R_i+R_j)\), first choosing \(b\) small and then \(d\) large makes the probability of an error greater than \(L_{ij}/4\) less than \(a_0/4\). The preceding tail bound ensures that with probability at least \(a_0/2\) in this parametrization, both the signed difference is at least \(L_{ij}/4\) and all remaining selected coordinates are below \(t\). Then the larger actual coordinate wins the list, but the other label improves its score by at least \(L_{ij}/8\), taking \(b\le1/8\).

The true two-coordinate Gaussian law on these parameters has density bounded below by \(c_A d^{-2}\) relative to \(dx\,dh\) and normalized phase measures, from the inverse Gram estimate in (6); the Jacobian in the two squared moduli is one. The pair selection probability is \(w_i w_j(1-c_{ij})\ge w_i w_j/2\). These events for different unordered pairs are disjoint since exactly these two selected labels exceed \(t\) almost surely on the indicated event. Integrating in \(h\) therefore gives
\(\mathcal L\gtrsim_A\sum p_i p_j L_{ij}\min(L_{ij},1)\)
over the retained pairs. By (9) and the restrictions just justified this proves the first inequality of (5).

## 4. High coordinates missed by the list control \(F\)

Keep \(t=\ell+A\) with \(A\) sufficiently large and fixed independently of \(M\). For each realization put
\[
         B=\{j:X_j>t\},\qquad U=\sum_{j\in B}w_jP_j,\qquad
         r_i=\operatorname{tr}(Q_i U Q_i).
\]
Consider the event
\[
 \mathcal A_i=\{t+2\le X_i\le t+3,\ r_i\le1/4,\ D\cap B=\varnothing\}.
\]
We claim
\[
                   \sum_i w_i\Pr(\mathcal A_i)\ge c F-C N
 \tag{10}
\]
with absolute \(c>0,C<\infty\) for all fixed \(M\ge M_0\) and sufficiently large \(d\).

Condition on \(u_i^*Z=z,\ |z|^2\in[t+2,t+3]\), without conditioning the list. Then \(\mathbb E[r_i\mid z]\le2e^{-A}+o(1)\), exactly the one-vertex estimate in §3 before taking the union bound, since \(r_i=\sum_{j\in B}w_j(1-c_{ij})\). For far \(j\),
\[
              \Pr(j\in B\mid z)\le e^{-M/16}
\]
for \(M_0\) sufficiently large: \(\sqrt t-\rho_{ij}\sqrt{t+3}\ge(1-c_{ij})\sqrt t/4\) when \(t(1-c_{ij})\ge M_0\), and the residual variance is \(1-c_{ij}\).

Given \(Z\), the missed-set probability is \(\det(I-U)\) by IX (3). In the decomposition along \(u_i\) and its complement let \(a_i'=1-u_i^*Uu_i,\ v_i=Q_i Uu_i\). On \(r_i\le1/4\), the block determinant formula gives
\[
      \det(I-U)\ \ge\ (1-r_i)a_i'-\|v_i\|^2 .
\]
Indeed the complementary block \(I-Q_i UQ_i\) on the complement has determinant at least \(1-r_i\) and adjugate bounded above by the identity, since \(0\le U\le I\). Now
\[
 a_i'\ge F_i-\sum_{j\in B:\,\mathrm{far}}w_j c_{ij},
 \qquad \|v_i\|^2\le4 N_i+2 F_i r_i .
\]
For the last bound split \(v_i\) into near and far sums and use Cauchy–Schwarz on each, with summand norm \(w_j\sqrt{c_{ij}(1-c_{ij})}\). For near pairs, \(c_{ij}\ge1/2\) for sufficiently large \(d\), so \(\sum_{\mathrm{near}}w_j(1-c_{ij})\le2N_i\); for far pairs the corresponding restricted sum over \(B\) is at most \(r_i\). Thus the conditional expectation of the missed-set probability on \(r_i\le1/4\) is bounded below by
\[
        \tfrac34 F_i(1-4\mathbb E[r_i\mid z]-e^{-M/16})
                      -4N_i-2F_i\mathbb E[r_i\mid z]\ \ge\ c'F_i-4N_i.
\]
Here \(A,M_0\) are sufficiently large absolute constants. The prescribed band has probability a positive constant times \(1/d\). This proves (10).

Whenever any \(\mathcal A_i\) occurs, \(\operatorname{tr}U\le5/4\), so \(\sum w_i\mathbf1_{\mathcal A_i}\le5/4\) pointwise. On \(\mathcal A_i\), \(X_i-X_J\ge2\), giving improvement at least one unless \(|Y_i|>1/2\) or \(|Y_J|>1/2\). We show
\[
 \sum_i w_i\Pr(t+2\le X_i\le t+3,\ |Y_i|>1/2)
                   +\Pr(|Y_J|>1/2)\ \lesssim_A V .
 \tag{11}
\]
For any \(u_i^*Z=z,\ |z|^2=x\),
\[
              \|Y_i\|_{2\mid z}\le C(1+|x-\ell|) R_i
 \tag{12}
\]
by the one-coordinate variance from IX §5. This immediately gives the first bound using the smaller of the second-moment estimate and one. For the second, condition also on \(i\in D\): the probability that \(i\) wins is at most \(C e^{-a d e^{-x}}\) by IX (4). If \(R_i\le1\), Cauchy–Schwarz and the conditional Gaussian fourth norm bound of IX §4 give
\[
  \Pr(J=i,\ |Y_i|>1/2\mid i\in D,z)
           \le C (1+|x-\ell|)^2 R_i^2 e^{-a d e^{-x}/2}.
\]
If \(R_i>1\), use the winning probability alone. Multiply by \(w_i e^{-x}\), integrate and sum, using uniform integrability as in IX §2. This proves (11).

Multiply the improvement on each event by \(w_i\), sum and use the pointwise multiplicity bound. Equations (10) and (11) give \(\tfrac54\mathcal L\ge cF-CN-C_A V\), the second inequality of (5) with constants independent of \(M\).

## 5. Close replacements control \(N\)

Fix \(M\ge M_0\). Use a new band \([t',t'+1]\), \(t'=\ell+A_M\), with a constant chosen below. Condition on \(i\in D,\ u_i^*Z=z,\ x=|z|^2\) in this band. For any near \(j\) put \(s=\sqrt{\ell(1-c_{ij})}\in[0,\sqrt M]\). We claim
\[
 \mathbb E[(G_*-G_J)\mathbf1_{\{J=i\}}\mid i\in D,z]
           \ge c_M s^2-C_M[\phi(R_i)+\phi(R_j)] .
 \tag{13}
\]
There is nothing to show if \(s=0\). Otherwise, writing \(c=c_{ij}\), the law of \(X_j\) under this conditioning is that of \(|\sqrt{c x}+\sqrt{1-c}\,g|^2\) with \(g\) standard complex Gaussian. Consequently \(\Pr(X_j-X_i\ge s\mid i\in D,z)\ge a_M>0\): for \(d\) large \(c\ge1/2,\ 1\le x/\ell\le2\), and
\[
 X_j-X_i\ge-2s^2+\sqrt2\,s\,\operatorname{Re} g
\]
in this representation when \(\operatorname{Re}g>0\). Take \(\operatorname{Re}g\ge2+2\sqrt M\). Choose \(A_M\) so large that the single-vertex tail bound of §3, now with \(A_M\), makes \(\Pr(J\ne i\mid i\in D,z)<a_M/2\). No independence of the two events is needed.

Under the same conditioning the second norms of \(Y_i,Y_j\) are at most \(C_M R_i,C_M R_j\). For \(i\) use (12). For \(j\), after adjusting phases write \(u_i=\sqrt c\,u_j+\sqrt{1-c}\,v,\ v\perp u_j\) unit. Then
\[
 \begin{split}
 |u_i^*B_j u_i-b_j|
       &\le2\sqrt{1-c}\,\|Q_j B_j u_j\|+2(1-c)\|B_j\|_F,\\
 \|Q_i B_j u_i\|&\le\|Q_j B_j u_j\|+C\sqrt{1-c}\,\|B_j\|_F.
 \end{split}
\]
The conditioned mean is \(\operatorname{tr} B_j+(x-1)u_i^*B_j u_i\); the conditional variance is \(\|Q_i B_j Q_i\|_F^2+2x\|Q_i B_j u_i\|^2\). Since \(\ell(1-c)\le M\), these give the claim.

The left of (13) is thus at least \([a_M s/2-C_M(R_i+R_j)]_+\), by using label \(j\) as an alternative when \(J=i\) and its coordinate gains at least \(s\). This dominates the right of (13) for suitable constants: if the error is at most \(a_M s/4\), use \(s\le\sqrt M\); otherwise at least one \(R\) is at least a fixed positive multiple of \(s\) depending only on \(M\), and its \(\phi\) controls \(s^2\).

Average (13) over near \(j\) with weights \(w_j c_{ij}\), whose sum is at most one. Integrate the band and \(i\in D\) conditions and sum over \(i\); the left is at most \(\mathcal L\) since \(J\) is unique. The band mass times the inclusion probability is a fixed positive multiple of \(p_i\) depending only on \(M\). Symmetry of \(p_i w_j c_{ij}\) and the row sum identity give \(\mathcal L\ge c'_M\ell N-C'_M V\), proving (5).

## 6. Absorbing the entire relative loss

From (5) we have \(V\le C_1\mathcal L,\ N\le C'_M\mathcal L/\ell\), and \(\tau\le C_4\mathcal L+C_5 N\) with \(C_4,C_5\) independent of \(M\). Hence \(\tau\le (C_4+1)\mathcal L\) for each fixed \(M\ge M_0\) and all sufficiently large \(d\). First choose \(M\) so large that \(C e^{-\kappa M}(C_4+1)<1/4\) in (4). Then choose \(d\) sufficiently large to make \(C N\le\mathcal L/4\) and the little-oh error at most \(\mathcal L/4\). This yields (3), including the case \(\mathcal L=0\) without division. The uniformity in frame and test cardinality proves the claimed dimension quantifier.

## 7. Conclusion and scope

By (2), the Haar parent attains the endpoint. Smaller visibilities follow by mixing with the blind law, and rank-one refinements can be recombined. For standard Borel labels, identify the label space with a Borel subset of \([0,1]\), use finite models on fine partitions with a representative in each nonempty bin, and take a weak limit of the joint laws on the compact ray space times \([0,1]\). The ray marginal remains Haar; continuous functions of the label show by uniform continuity that the limiting operator-valued moments are exactly those of the target. Traces give the original label law, so the limit is concentrated on the Borel subset. Disintegration gives the response. Transposition and multiplication by \(d\) give the universal parent \(d\psi\psi^*\,d\mu(\psi)\) for depolarized POVMs.

The projective obstruction is due to Wiseman, Jones and Doherty, [Eqs. (12)–(15)](https://arxiv.org/pdf/quant-ph/0612147). Score the ray indexed by Alice's result using a Haar-random basis on Bob's side and the conjugate on Alice's. The quantum mean is \(\eta+(1-\eta)/d\), whereas any pure hidden state scores at most \(H_d/d\), the mean largest squared Haar coordinate (divide the mean maximum of independent exponentials by the mean radius squared). Mixtures do no better. Finite weighted basis nets approximate this bound uniformly by compactness and continuity. This gives necessity in (1).

Prior boundaries:

* The support-function argument is standard: Nguyen, Milne, Vu and Jevtic, [arXiv:1706.08166, Theorem 1, (4)–(5), Theorem 2 and the gap form (6)](https://arxiv.org/pdf/1706.08166#page=3). Yujie Zhang, [arXiv:2607.27757v1, Proposition 1 and Corollary 2, (35)](https://arxiv.org/pdf/2607.27757v1#page=4), gives in particular a geometric criterion at the projective value.
* Kotowski and Oszmaniec, [arXiv:2501.09339, Result 2](https://arxiv.org/pdf/2501.09339#page=5), prove projective simulability after depolarization by \(c=0.02\). Their [Proposition 5, (19) and subsequent discussion](https://arxiv.org/pdf/2501.09339#page=8) give the correct logarithmic order and ask about dropping \(c\). Their preprint's (17) displays \((H_d-1)/d\) for the symbol used in (19); the bound \(0.02(H_d-1)/(d-1)\) follows by combining **their composition argument** with the exact projective value of Wiseman, Jones and Doherty above. We remove the factor in every sufficiently large dimension, not necessarily in all dimensions. The companion IS/IP asymptotic argument gives \(o(1/d)\) gap without this equality; neither that estimate nor its proof is required here.
* The qubit threshold is known from [Zhang–Chitambar](https://arxiv.org/pdf/2309.09960) and [Renner](https://arxiv.org/pdf/2309.12290); J. Ruddiman publicly [claims the two-qutrit isotropic result](https://github.com/JacobRuddiman/qutrit-iso-steering/tree/4333415b78f376b8a1aca5e74d3bb0162cc62c84) ([Zenodo](https://doi.org/10.5281/zenodo.24931203), AI-generated and not expert-reviewed per author). See also [X. Wang's rank-two subspace bound](https://github.com/vexpaer/justsomepaper/tree/n21-povm-subspace-bounds-v1.0.0/papers/n21-povm-subspace-bounds). Y.-X. Zhang and J.-L. Chen, [arXiv:2612.03902](https://arxiv.org/html/2612.03902v1), treat the **Werner** family in all dimensions. D. Goel, [Hexagon 2612.01720v1](https://hexagonmath.org/pdf/2612.01720v1) (indexed as [aiXiv:2612.04488](https://aixiv.online/abs/2612.04488)), separates steering from Bell nonlocality without determining the higher-dimensional isotropic steering threshold.

The proof uses the relative comparison of volume-sampled Gaussian maxima and the three gains absorbing the whole error, including for arbitrarily small frame deficit. 
