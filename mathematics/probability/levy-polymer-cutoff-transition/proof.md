# A Weak Logarithmic Tail and the Cutoff Phase Transition for Continuum Polymers in Lévy Noise

Felix Dongting Fei · December 17, 2026

[Proof](proof.md) · [PDF](proof.pdf) · [LaTeX](proof.tex) · [Cite](citation.bib)

## 1. Result

Let \(d\ge3,\ \nu=2/d\), and let \(\omega\) be a Poisson measure on positive times, \(\mathbb R^d\) and positive marks, with intensity
\[
       \Lambda(ds,dy,dz)=ds\,dy\,\lambda(dz).
\]
Assume
\[
 \int (1\wedge z^2)\lambda(dz)<\infty,\qquad
 \int_{[1,\infty)}(\log z)^{d/2}\lambda(dz)<\infty .               \tag{1}
\]
Use compensated marks on \(0<z<1\), uncompensated marks on \(z\ge1\), and a coupling \(\beta>0\). We study the canonical small-mark cutoff limit of the positive-jump multiplicative stochastic heat equation and associated continuum directed polymer, in the normalization of Berger, Chong and Lacoin (BCL). Write
\[
 \boxed{\displaystyle
   L=\limsup_{R\to\infty} R\int_{\{0< z^\nu\le e^{-R}\}}
                                            z^{1+\nu}\lambda(dz).} \tag{2}
\]

**Theorem 1.** For each \(\beta\) exactly one of the following holds:

* **Nondegeneracy.** At every fixed time \(T>0\), both the point-to-point partition function (at each fixed endpoint) and the free-end partition function have strictly positive finite cutoff limits almost surely. Convergence also holds in \(L^1\) over the small jumps for almost every large-jump configuration.
* **Degeneracy.** At every such fixed time and endpoint both limits vanish almost surely.

There are constants \(0<c_d<C_d<\infty\), depending only on the dimension, such that
\[
 \begin{array}{ll}
       \beta^{1+\nu}L<c_d &\Longrightarrow\ \text{nondegeneracy},\\
       \beta^{1+\nu}L>C_d &\Longrightarrow\ \text{degeneracy}.
 \end{array}                                                       \tag{3}
\]
The nondegenerate set is downward closed in \(\beta>0\). Consequently:

1. There exists a nondegenerate positive coupling **if and only if** \(L<\infty\).
2. Every positive coupling is nondegenerate **if and only if** \(L=0\).
3. For \(0<L<\infty\) there is a genuine finite positive critical coupling \(\beta_c\asymp_d L^{-1/(1+\nu)}\), with nondegeneracy below it and degeneracy above it.

We do not identify the exact critical coupling in the third case or decide its endpoint from (2).

**Theorem 2.** In the nondegenerate case the canonical point-to-point limit \(Z(t,x)\) from \((0,0)\) has a predictable version satisfying the mild equation for initial data \(\delta_0\): with \(p_t(x)=(2\pi t)^{-d/2}\exp(-|x|^2/(2t))\),
\[
\begin{split}
 Z(t,x)=p_t(x)
  &+\int_{s<t,\,z<1} \beta z p_{t-s}(x-y) Z(s,y)\,(\omega-\Lambda)(ds,dy,dz)\\
  &+\int_{s<t,\,z\ge1} \beta z p_{t-s}(x-y) Z(s,y)\,\omega(ds,dy,dz).
\end{split}                                                        \tag{4}
\]
The first integral is an Itô integral in probability and the second is a finite nonnegative sum or series. The assertion is at each fixed \(t>0,x\). It does not assert uniqueness among arbitrary mild solutions or their impossibility in a degenerate case.

**Consequence for the proposed logarithmic condition.** Near zero set \(u=\log(1/z)\) and take, for example,
\[
 \lambda(dz)={\bf1}_{\{u>e\}}\frac{dz}{z^{2+\nu}u^2(\log u)^q}
                                                                    \tag{5}
\]
with any real \(q\). Here (2) gives \(L=0\) for \(q>0\), \(L=\nu\) for \(q=0\), and \(L=\infty\) for \(q<0\), by integration of \(u^{-2}(\log u)^{-q}\) above \(R/\nu\). But
\(\int_{(0,1)} z^{1+\nu}|\log z|\,\lambda(dz)<\infty\)
holds only for \(q>1\). Thus the full logarithmic moment, sufficient by BCL Theorem 2.1, is **not necessary**, even for nondegeneracy at every coupling. For \(q=0\) the nature of the cutoff limit changes with the amplitude of the same noise. This concerns removal of a cutoff at fixed positive time, not an infinite-time weak phase or the absence of intermittency.

The proof uses two distinct mechanisms. For convergence, a projected subsequence of a Poisson chain can cost much more probability than the number of full chains suggests. The full set of projections gives a submodular loss function. An interval count for its feasible bases gains an exponential penalty in the variation of the dyadic mark scales; thus only the **largest** tail block need be small, not their sum. For divergence, a balanced binary hierarchy of close marks has large gain, but every proper subchain has a large strict slack. This makes the overlap contribution small at exactly the scale on which a single tail block becomes large.

## 2. Cutoffs and a dichotomy

For \(0<a<1\) put \(\kappa_a=\int_{[a,1)}z\,\lambda(dz)\). With \(t_0=0,x_0=0,t_{k+1}=T,x_{k+1}=x\), the point-to-point cutoff is
\[
 Z^a(T,x)=e^{-\beta\kappa_a T}
 \sum_{k\ge0}\ 
 \sum_{\substack{(t_i,x_i,z_i)\in\omega,\ z_i\ge a\\0<t_1<\cdots<t_k<T}}
       \left(\prod_{i=1}^k\beta z_i\right)
       \prod_{i=1}^{k+1}p_{t_i-t_{i-1}}(x_i-x_{i-1}).               \tag{6}
\]
For free end omit the final heat kernel. The same definitions apply to arbitrary starting times and positions. We use the standard cutoff facts of Berger and Lacoin and BCL: under (1) these series are finite almost surely, solve the corresponding cutoff equation, and, conditional on the marks at least one, are nonnegative martingales as \(a\downarrow0\), with almost sure limits. In particular we use the absolute convergence for the large-jump series, not a first moment of the large jumps. These statements use the endpoint convention in (6); including an atom of the Lévy measure at a deterministic threshold is harmless with the matching convention for compensation.

For the moment take only the compensated small noise. Normalize the pinned kernel by division by \(p_T(x)\); use the free kernel as is. Write \(W^a\) for either normalized variable. These are mean-one martingales. The law of the normalized pinned variable depends only on duration: subtract the linear interpolation of the endpoints from every space variable. This preserves Poisson intensity and cancels the endpoint dependence of the Gaussian bridge densities.

Write \(m(t)\) for the expectation of the normalized pinned limit for duration \(t\), \(f(t)\) for the corresponding free expectation. Both belong to \([0,1]\). For every small-noise law we have
\[
                      m(t+s)\ge m(t)m(s).                          \tag{7}
\]
Indeed the cutoff kernels convolve at a deterministic intermediate time. Divide by the heat kernel, then use Fatou in the integral against the bridge midpoint distribution and independence of the disjoint time intervals after passing to the limit. Limits and expectations here can be taken along a deterministic sequence of cutoffs, giving jointly measurable representatives; Fubini suffices at random endpoints independent of the interval noise.

**Splitting off a finite-rate relay.** Remove from the small-noise Lévy measure any submeasure \(\lambda_0\) supported away from zero, keeping its Poisson process separately, with
\(\alpha=\beta\int z\,\lambda_0(dz)\).
Use \(m_0,f_0\) for the expectations of limits in the **remaining** law. Then \(m_0\ge m,\ f_0\ge f\) by conditional Fatou, integrating out the removed process. There is also an exact identity. Run a rate-\(\alpha\) Poisson process on \((0,t)\), with \(N\) points and successive spacings \(G_1,\ldots,G_{N+1}\), the last ending at \(t\). Then
\[
  m(t)=\mathbb E\prod_{i=1}^{N+1}m_0(G_i),\qquad
  f(t)=\mathbb E\left[f_0(G_{N+1})\prod_{i=1}^N m_0(G_i)\right].
                                                                    \tag{8}
\]

To verify this, in (6) first specify the ordered subtuple of marks from the removed process. Every intervening segment has a remaining-law cutoff kernel. Conditional on that process, the deterministic coefficients after normalizing all segments are the terms of its own compensated series, including \(e^{-\alpha t}\); the random factors are products of independent normalized remaining-law kernels of mean one. The same holds at free end with the last segment free. The sum of deterministic coefficients is almost surely finite. Each fixed product converges almost surely, and the tails of the series vanish uniformly **in conditional probability**, by the summable coefficients and Markov's inequality. Hence the limit is the sum of the limiting products, even without uniform integrability. Conditional expectation now replaces each product by the corresponding product of \(m_0,f_0\). Finally integrate the removed marks by the Poisson factorial moment formula and integrate their spatial locations by the heat semigroup; the coefficients in time are \(e^{-\alpha t}\alpha^k\) on the ordered simplex. This proves (8).

**One nonzero expectation forces uniform integrability.** Suppose \(m(T)>0\) or \(f(T)>0\) at some \(T\). If \(\int_{(0,1)}z\,\lambda(dz)<\infty\), uniform integrability at all times follows already from (6): the uncompensated sums increase to an integrable variable by the heat semigroup and the Poisson formula, and the compensators have finite limits. Otherwise we can realize every \(\alpha>0\) as above, using arbitrary fractions of atoms if necessary.

For all sufficiently large \(\alpha\), put \(n=\lfloor\alpha T/2\rfloor\). Let \(E\) have exponential law of rate \(\alpha\). By (8), both \(m(T), f(T)\) are bounded above by
\[
            \Pr(N<n)+(\mathbb E m_0(E))^n:
\]
on \(N\ge n\) retain just the first \(n\) complete spacings and then drop the event, using an unbounded Poisson time axis for these spacings. Since \(\Pr(N<n)\to0\), the positive expectation assumption yields
\[
            \int_0^\infty \alpha e^{-\alpha u}
                  (1-m_0(u))\,du\le C/\alpha .                     \tag{9}
\]
The constant is independent of the removed submeasure realizing this rate.

For small \(t\) take \(\alpha=1/t\). In particular
\(\int_0^t(1-m_0(u))\,du\le C t^2\).
By (7) for the remaining law, integrating the split at \(u\in(0,t)\) gives \(1-m_0(t)\le Ct\). For \(N=k\ge1\), each of the \(k+1\) spacings in (8) has density bounded by \(k/t\), by uniform order statistics. Therefore the conditional mean loss of the product in the first part of (8) is at most \(Ck(k+1)t\). Since \(N\) is Poisson of mean one, including \(k=0\) gives \(1-m(t)\le Ct\). Applying (7) to arbitrarily fine equal subdivisions shows that
\[
           m_0(t)\ge m(t)\ge e^{-C't}\quad\text{for every }t>0       \tag{10}
\]
and for any removed submeasure as above.

Take the removed process to be all marks in \([a,1)\). The conditional formula before averaging in (8) and (10) give, for the normalized pinned kernel at any fixed \(t\),
\[
      \mathbb E[W^\infty\mid\omega|_{z\ge a}]
                                 \ \ge\ e^{-C't} W^a ,              \tag{11}
\]
where \(W^\infty\) is the cutoff limit and we are still working with small noise only. The left side is uniformly integrable, so the pinned cutoffs are uniformly integrable. The free cutoffs are mixtures of normalized pinned cutoffs against the deterministic Gaussian endpoint law, all the pinned variables having the same distribution for a fixed duration. Thus the free family is uniformly integrable as well, by Jensen applied to \((w-K)_+\).

Strict positivity follows by the usual small-mark zero-one argument. For \(b<1\) the cutoff limit with marks just in \((0,b)\) is the conditional expectation of the full small-noise limit given those marks, by \(L^1\) convergence. Conversely the full limit dominates this smaller-noise limit times \(e^{-\beta\kappa_b t}\) by (6). The zero events therefore coincide modulo null sets. Letting \(b\downarrow0\), tail triviality and mean one give strict positivity. We have proved the dichotomy for the small noise. This also shows that deleting or adding a layer of compensated marks bounded away from zero does not affect the case: one direction follows by conditional expectation and the other by the lower bound just used.

**Large jumps and ordering in the coupling.** Restore the uncompensated marks \(z\ge1\). Conditional on these, the same series decomposition as in (8) applies, with the deterministic coefficients summing to the finite large-jump series, by (1). No unconditional mean of this series is needed. In the degenerate case each product tends to zero. In the nondegenerate case the product limits have mean one by independence, so the full conditional limit has its initial conditional mean and convergence is in conditional \(L^1\); strict positivity follows from the empty large-jump tuple.

To see monotonicity it suffices to work with small noise. Starting with an ordinary Poisson environment, retain each atom independently with probability \(p\in(0,1)\), then replenish by an independent process with the missing intensity. The conditional expectation of the cutoff partition function at \(\beta\) in this new environment given the original one is the cutoff at \(p\beta\) in the original environment. This follows by integrating the replenishment in (6) and then averaging the retained factors. Thus uniform integrability at \(\beta\) implies it at \(p\beta\). This finishes the dichotomy and ordering.

## 3. Poisson spine and a return sum

From now until Section 8 we may work only with small noise. For a free cutoff the size-biased environment of density \(W^a\) can be generated as follows:

1. Draw a standard Brownian motion \(B\) starting at zero and an independent Poisson process \(\eta\) of time-mark pairs with intensity \(\beta\,ds\,z\lambda(dz)\), \(0<z<1\).
2. To an independent ordinary environment add the atoms \((s,B_s,z)\) for pairs in \(\eta\) through time \(T\) with \(z\ge a\).

This follows directly by the Poisson insertion formula in (6); the exponential is the probability of no inserted pair and the Brownian densities are exactly the heat kernels. Conditional on \(B_T=x\) the same construction gives the density of the normalized pinned cutoff. We write \(\widehat{\mathbb P}\) for the joint construction and use a common \(B,\eta\) for all cutoffs.

Conditional on \(B,\eta\), averaging the ordinary environment in the free cutoff of the enlarged environment gives
\[
        1+\sum_{k\ge1}\sum_{0<t_1<\cdots<t_k<T}
               \prod_{i=1}^k \beta z_i p_{t_i-t_{i-1}}(B_{t_i}-B_{t_{i-1}}),
                                                                    \tag{12}
\]
where the inner sum uses pairs of \(\eta\) above the cutoff. This follows also by specifying the subtuple of inserted points used by a term and averaging each remaining kernel. Bound each heat kernel by \(C_d(t_i-t_{i-1})^{-1/\nu}\). To prove uniform integrability it will suffice to bound (12), uniformly in \(a\), by an almost surely finite random variable \(F\): then
\[
       \mathbb E[W^a{\bf1}_{\{W^a>M\}}]
       =\widehat{\mathbb P}(W^a>M)\le\widehat{\mathbb E}\min(1,F/M)\to0 .
\]
By Section 2 we may first discard any fixed layer of small marks bounded away from zero, depending on \(T,\beta,\lambda\). In fact one free-end time suffices; fix \(T=1\) for both phase estimates.

Use integer mark bins
\[
 E_r=\{z<1:r\le-\log z^\nu<r+1\},\quad
 \rho_r=\beta\int_{E_r}z\,\lambda(dz),\quad
 b_r=e^{-r}\int_{E_r}z\,\lambda(dz) .
                                                                    \tag{13}
\]
Zero-intensity bins are omitted. The bins have finite intensities. The integral of \(z^{1+\nu}\) over \(E_r\) lies between \(b_r/e\) and \(b_r\). For integer \(R\) let \(B_R=\sum_{R\le r<2R} b_r\). Thus
\[
          \tfrac12 L\le \limsup_{R\to\infty}R B_R\le e L .           \tag{14}
\]
Indeed for the first inequality use all successive doubled blocks starting at \(R\); the limsup in (2) is unchanged on restricting to integers by monotonicity of its integral.

For the upper estimate assume \(L<\infty\). Write
\[
                 a(r)=\max(\lceil r/2\rceil,\lceil\log\rho_r\rceil).
\]
Then \(r/2\le a(r)\le r\) for all sufficiently large \(r\), since \(\sum b_r<\infty\). Retain only bins \(r\ge r_0\) for \(r_0\) large. A chain is an ordered tuple of pairs as in (12). For its \(i\)-th pair use mark label \(r_i\), shorthand \(a_i=a(r_i)\), and gap label
\[
             l_i=\lfloor-\log(t_i-t_{i-1})\rfloor\ge0,\qquad t_0=0.
\]
For fixed words \(r=(r_1,\ldots,r_k),\,l=(l_1,\ldots,l_k)\), let \(N(r,l)\) count the chains, including all retained bins without a further cutoff. The Poisson formula gives
\[
           \widehat{\mathbb E}N(r,l)
                         \le\exp\left(\sum_i(a_i-l_i)\right).      \tag{15}
\]
We can take
\[
             F=1+\sum_{k\ge1}\sum_{r,l} Z(r,l),\qquad
 Z(r,l)=(C_d\beta)^k\exp\left(\nu^{-1}\sum_i(l_i-r_i)\right)N(r,l),
                                                                    \tag{16}
\]
enlarging \(C_d\) for rounding. The countable positive series dominates (12) after discarding the fixed layer. Its ordinary termwise \(\nu\)-moment estimate would lose all decay in the gap labels.

## 4. Projecting a chain

Keep the origin. When a set \(I\subseteq[k]\) of vertices is deleted, give each new gap the **minimum** label among the consecutive gaps merged into it. A terminal deleted stretch is simply dropped. Write \(F_l(I)\) for the sum of original labels minus the sum of these projected labels. Define
\[
        D=D(a,l)=\max_{I\subseteq[k]}\left(\sum_{i\in I}a_i-F_l(I)\right)
                       \ \ge0.                                    \tag{17}
\]
A projected gap formed from \(j\) original gaps with minimum label \(b\) is at most \(j e^{-b}\). The product of these multiplicities is at most \(2^k\). By the first-moment bound for the retained Poisson pairs, with only these upper bounds on distances required, the probability that \(N(r,l)>0\) is at most
\[
                     2^k\exp\left(\sum_i(a_i-l_i)-D\right).
\]
This includes the empty retained chain. Hölder with (15) gives
\[
 \widehat{\mathbb E}Z(r,l)^\nu
       \le (C_d\beta^\nu)^k
              \exp\left(\sum_i(a_i-r_i)\right)e^{-(1-\nu)D}.         \tag{18}
\]

We give the combinatorial details for summing (18). For a vector \(x\) on \([k]\) let \(x(I)=\sum_{i\in I}x_i\). A feasible vector is a nonnegative integer vector with \(x(I)\le F_l(I)\) for all \(I\); call it a base if \(x([k])=\sum l_i\).

**Rank and extension.** The function \(F_l\) is integer, nondecreasing and submodular, with \(F_l(\varnothing)=0\). To see this, at each height \(h=1,2,\ldots\) retain the edges with \(l_i\ge h\) on the line of vertices \(0,1,\ldots,k\). Every connected component \(C\) contributes
\[
                        \min(|C\cap I|,|C|-1)
\]
to the number of edges lost at this height. Indeed two successive retained vertices are linked above this height exactly when in the same component. Sum over components and heights. Each summand is submodular by decreasing marginal increments.

Starting from any feasible \(x\) below integer caps \(u_i\), increase coordinates one unit at a time while maintaining feasibility and the caps until no increase is possible. Every coordinate below its cap then lies in a tight set \(I\), meaning \(x(I)=F_l(I)\). Unions of tight sets are tight by submodularity. Hence the final sum equals
\[
                    \min_{I\subseteq[k]} (F_l(I)+u(I^c)).          \tag{19}
\]
Indeed this is an upper bound at every step, and equality holds for the union of the tight sets, taking the empty set when appropriate. Without caps every feasible vector can be increased to a base. In particular with caps \(a_i\), starting from zero, one obtains \(a-d\) with \(d_i\ge0\), \(\sum d_i=D\).

**Coordinates of a base.** Define
\[
 H_0=0,\quad H_i=\sum_{j=1}^i(x_j-l_j),\quad U_i=x_i-H_i,\quad
 U_{k+1}=l_{k+1}=0.
\]
Then \(H_k=0\) and
\[
       0\le H_i,U_i\le x_i,\qquad l_i=H_{i-1}+U_i,\qquad
       \min_{i\le p\le j+1}l_p\le H_{i-1}+U_{j+1}
                    \quad(1\le i\le j\le k).                       \tag{20}
\]
The suffix after \(i\) gives \(H_i\ge0\), and the prefix before \(i\) gives \(H_{i-1}\le l_i-\min_{p\le i}l_p\) (also true at \(i=1\)). The interval \([i,j]\) gives the last inequality by subtracting the lost gaps; the convention of a zero final label covers \(j=k\). For fixed \(x\) the coordinates \(H_i\) determine \(l\), so at most \(\prod_i(1+x_i)\) words admit that base.

**An almost sure projection budget.** Let
\[
             u_i=a_i+\lceil 5\log(1+a_i)\rceil .
\]
For sufficiently large \(r_0\), almost surely some finite integer \(K\ge0\) works simultaneously for **every** realized chain of the retained pairs:
\[
                         \sum_i l_i\le\sum_i u_i+K.                 \tag{21}
\]
Indeed if (21) fails for a fixed \(K\), take a violating chain of minimum length. All proper subchains satisfy (21) with their actual gap labels. A merged actual gap is at least the largest of its original gaps, so its actual integer label is at most their minimum. Conversely it is at least that minimum **minus** \(\lceil\log j\rceil\) for a merge of \(j\) gaps. We must retain this rounding loss when using (21) for projections.

The total loss for deleting \(I\) is at most \(|I|\) because \(\lceil\log j\rceil\le j-1\). Thus if \(s=\sum(l_i-u_i)>K\), minimality implies
\[
                 F_l(I)\ge u(I)+s-K-|I|\qquad(I\ne\varnothing).
\]
The vector \(u-{\bf1}\) is feasible. Lift it to a base \(x=u-{\bf1}+\delta\) with \(\delta_i\ge0,\ \sum\delta_i=s+k\). For each such lift there are at most \(\prod(1+x_i)\) gap words by (20). For fixed mark word the union bound from (15), summing these possible lifts, is therefore at most
\[
 \begin{split}
 e^{-\sum(u_i-a_i)}
       \sum_{\delta:\,\sum\delta_i>K+k} e^{k-\sum\delta_i}
                                     \prod_i(u_i+\delta_i)
    &\le e^{-K/2} C^k\prod_i (1+a_i)^{-4}.
 \end{split}
\]
Here one sums the convergent series in \((1+\delta_i)e^{-\delta_i/2}\) separately. Summing over all words and lengths costs a finite constant by \(a(r)\ge r/2\) and large \(r_0\). This proves (21). Let \(\mathcal G_K\) denote its simultaneous event for fixed \(K\).

For a realized chain on \(\mathcal G_K\), every projection therefore satisfies
\[
                   \sum_i l_i-F_l(I)\le u(I^c)+K+k .
\]
Start at the feasible \(a-d\) from (19), lift to maximality under caps \(u\), then to a base without caps. The last lift uses at most \(K+k\) units by (19). Hence the gap word admits a base satisfying
\[
     a_i-d_i\le x_i\le u_i+h_i,\qquad
     \sum_i d_i=D,\qquad \sum_i h_i\le K+k                         \tag{22}
\]
for nonnegative integer corrections. The next step avoids paying for all separate choices of \(x_i\) in these intervals.

## 5. A multiscale counting estimate

For fixed \(a,d,h\) in (22) define
\[
 n_i=\lfloor\log_2(1+a_i)\rfloor,\quad n_0=n_{k+1}=0,\qquad
 V(n)=\tfrac12\sum_{i=1}^{k+1}|n_i-n_{i-1}|.
\]
We claim that the number of integer words \(l\ge0\) admitting **some** base as in (22) is at most
\[
         C^k\,2^{-V(n)/2}
              \prod_{i=1}^k(1+a_i)(1+d_i+h_i)^5 .                  \tag{23}
\]
The absolute power 5 is only a convenient upper bound.

**Coarse cumulative drift.** Write \(A_i=a_i+h_i\) and \(N_i=\lfloor\log_2(1+A_i)\rfloor\), with the same zero boundary convention. Then \(x_i\le C2^{N_i}\) and
\[
                |x_i-A_i|\le C(1+N_i)+d_i+h_i .
\]
Take \(q_i=2^{\lfloor N_i/4\rfloor}\), including \(q_0=1\), and record only
\[
        E_i=\sum_{j\le i}(x_j-A_j),\qquad
        J_i=\lfloor E_i/q_i\rfloor,\qquad J_0=0
\]
in the sense that \(J_i\), not \(E_i\), is specified. Given \(J_{i-1}\), the number of choices for \(J_i\) is at most
\[
 C\big(1+q_{i-1}/q_i+(1+N_i+d_i+h_i)/q_i\big)
   \le C(1+d_i+h_i)2^{(N_{i-1}-N_i)_+/4}.
\]
Thus the number of records is at most
\(C^k 2^{V(N)/4}\prod_i(1+d_i+h_i)\).
For a fixed record, the integer coordinates
\[
                     P_i=\sum_{j\le i}(A_j-l_j)=H_i-E_i
\]
determine the word. Each has at most \(C2^{N_i}\) possibilities by (20). We now save a factor at every connected run of large scales.

**Runs and minima.** Specify the positions of the first minima on all contiguous intervals of \(l_1,\ldots,l_k,l_{k+1}\). There are at most \(4^{k+1}\) such patterns: recursively split at the first minimum, giving an ordered binary tree with inorder labels, which determines all interval minima (ties are resolved to the left). The number of tree shapes is at most this bound by the usual balanced-parenthesis encoding.

For each integer \(t\ge1\) take all maximal consecutive runs \([i,j]\) of indices with \(N_i,\ldots,N_j\ge t\). There are \(V(N)\) runs in total over all heights, since each starts at an upward crossing. Let
\(b=\max(N_{i-1},N_{j+1})<t\)
and let \(p\) be the specified first minimum in the gaps from \(i\) through \(j+1\). By (20),
\[
                         l_p\le C2^b .
\]
If \(p=i\), assign the run to vertex \(i\) with restriction \(U_i\le C2^b\). If \(p>i\), assign it to \(p-1\) with restriction \(H_{p-1}\le C2^b\). This includes the final dummy gap, for which \(H_k=0\). Each assigned vertex belongs to its run.

For a vertex \(v\) receiving \(m_v>0\) assignments, take the one with smallest \(b\). Its assigned heights are distinct and all belong to \((b,N_v]\); hence \(N_v-b\ge m_v\). If the chosen restriction is on \(H_v\), then \(P_v\) has at most \(C(2^b+q_v)\) possibilities by the drift record. If it is on \(U_v\), use \(P_v=x_v-U_v-E_v\); the allowed interval for \(x_v\) has width at most \(C(1+N_v)+d_v+h_v\). In either case the number of choices is at most
\[
       C(1+d_v+h_v)\big(2^b+2^{N_v/4}\big)
           \le C(1+d_v+h_v)2^{N_v-3m_v/4}.
\]
Here \(1+N_v\le C2^{N_v/4}\). This upper bound also holds with \(m_v=0\). Multiplying and using \(\sum m_v=V(N)\) absorbs the drift-record cost and leaves at most
\[
                C^k 2^{-V(N)/2}\prod_i(1+A_i)(1+d_i+h_i)^2
\]
words. Finally \(1+A_i\le(1+a_i)(1+h_i)\) and
\[
      |V(N)-V(n)|\le\sum_i |N_i-n_i|
                        \le k+\sum_i\log_2(1+h_i).
\]
This gives (23). Importantly, the estimate is for the union over all admissible lifts, not a sum over those lifts.

## 6. Nondegeneracy for small block mass

Combine (18), (22), (23). For a fixed mark word the sum of (18) over all gap words possible on \(\mathcal G_K\) is at most
\[
       e^K(C_d\beta^\nu)^k\,2^{-V(n)/2}
                      \prod_i (1+a_i)e^{a_i-r_i}.                  \tag{24}
\]
Indeed sum over all \(d,h\) with the factor \(e^{-(1-\nu)\sum d_i}\), bounding the constraint on \(h\) by \(e^{K+k-\sum h_i}\) on its support. The polynomial powers in (23) are summable against these exponentials since \(\nu<1\). For the expectation restricted to \(\mathcal G_K\), words not possible there contribute zero, and the others may use the unconditional bound.

Set
\[
 M_j=\sum_{\substack{r\ge r_0\\\lfloor\log_2(1+a(r))\rfloor=j}}
                                      (1+a(r))e^{a(r)-r}.
\]
We have
\[
                 \limsup_{r_0\to\infty}\sup_j M_j\le C\beta L.      \tag{25}
\]
Indeed, \(e^{a(r)-r}\le e(\beta b_r+e^{-r/2})\), and for large \(j\) the relevant \(r\)'s lie between \(2^{j-1}\) and \(2^{j+2}\). Use the tail in (2) and the comparison after (13). The smallest retained scale tends to infinity as \(r_0\to\infty\).

Summing (24) over mark words costs at most
\[
                 e^K\big(C_d\beta^\nu\sup_j M_j\big)^k
\]
with an adjusted constant. In fact \(2^{-V(n)/2}\) is a product over consecutive scales of \(2^{-|n_i-n_{i-1}|/4}\), a summable kernel, and \(n_0=0\). By (25) and a sufficiently small bound on \(\beta^{1+\nu}L\), choose \(r_0\) so that the base in the last geometric estimate is below one. Subadditivity at power \(\nu\) in (16) proves
\[
                  \widehat{\mathbb E}[{\bf1}_{\mathcal G_K} F^\nu]
                              <\infty\quad\text{for every fixed }K .
\]
Equation (21) gives \(F<\infty\) almost surely. Sections 2–3 now prove the first implication of (3). No unconditional moment at power \(1+\nu\) is being asserted for continuum partition functions.

## 7. Degeneracy by balanced clusters

We prove the other implication. All small marks may be present in the environment. Use the original free-end time 1. A successful cluster will be an ordered chain of \(k\) inserted points, living near the origin in time. We first explain how to evaluate it in the **actual** environment.

### 7.1. Costs under Poisson insertion

For deterministic \(0=t_0<t_1<\cdots<t_k<1\), consider the ordinary size-biased construction at cutoff \(a\), then force additional inserted marks at \((t_i,B_{t_i})\) of sizes \(z_i\ge a\). In the size-biased environment before this extra insertion let \(K_i\) be the actual pinned cutoff kernel along the segment from \((t_{i-1},B_{t_{i-1}})\) to \((t_i,B_{t_i})\), using its interior marks. Write \(K_*\) for the free terminal segment. For \(g_i=t_i-t_{i-1}\) put
\[
            C_i=\left[-\log(g_i K_i^\nu)\right]_+,\qquad
            C_*=[-\nu\log K_*]_+ .
\]
There is a dimension-only \(C_0\ge1\) with
\[
             \widehat{\mathbb E}\left[\sum_i C_i+C_*\right]
                                         \le C_0(k+1).             \tag{26}
\]
In fact, condition on the spine endpoints of each pinned segment. Its environment, averaged over the Brownian bridge and the inserted Poisson process there, has density
\(Y=K_i/p_{g_i}(B_{t_i}-B_{t_{i-1}})\)
relative to ordinary noise, by Section 3. The mean of \([-\log Y]_+\) under this density is at most \(1/e\). The remaining heat-kernel cost has bounded mean since the normalized Brownian increments are standard Gaussians. For the final free segment use the same argument with density \(K_*\). The estimate is uniform in cutoff, times and forced sizes.

In the enlarged environment, (6) restricted to terms visiting all forced marks is \(\prod_i(\beta z_i K_i)\,K_*\). Hence when counting chains in the original inserted process, the total cost in the lower bound
\[
     \nu\log W^a\ \ge\
            \sum_i\big(\nu\log\beta+\log z_i^\nu-\log g_i\big)
                        -\sum_i C_i-C_*                             \tag{27}
\]
obeys (26) under the factorial moment formula, with the marks of the counted chain removed when forming its segment kernels. This is an estimate under insertion, not after conditioning on an adaptively chosen chain. The use of actual kernels keeps the small-mark compensation inside the bridges.

### 7.2. Words indexed by a tree

Take an integer \(m\) such that
\[
               8C_0+4\le m+\nu\log\beta<8C_0+5 .
\]
It may be negative. For large integers \(R\) take a power of two \(k\) in \([\log R,2\log R]\). Suppose
\[
              B_R\ge A/R,\qquad A=A_d\beta^{-(1+\nu)},             \tag{28}
\]
where \(A_d\) is a large dimension-only constant to be chosen. Independently color the inserted pairs of bins \(R\le r<2R\), selecting a fraction \(A/(R B_R)\) for constructing the chains. The selected Poisson intensities in the bins are \(\beta e^r\tilde b_r\) with \(\sum\tilde b_r=A/R\); unselected marks are **not** deleted from the environment.

Use the complete balanced binary tree with \(k\) leaves, in their order. Each leaf \(i\) has level \(s_i=r_i\), a mark label in this block. Independently in the enumeration, each internal node \(v\) of height \(h\ge1\) above the leaves is assigned any integer
\[
                 4^{-h}R\le s_v<2\cdot4^{-h}R .
\]
Write \(s_o\) for the root level, \(H=R/k^2\). Every child level exceeds its parent level by at least \(H\). Specify the incoming first gap label and the gaps at the splits of the internal nodes by
\[
             l_1=s_o+mk,\qquad l_{\mathrm{split}(v)}
                                      =s_{v_L}+s_{v_R}-s_v .       \tag{29}
\]
Here the split is the gap between the last leaf of the left subtree and the first leaf of the right subtree. These \(k-1\) splits account for all other gaps exactly once. In particular,
\[
                   \sum l_i=\sum r_i+mk .                          \tag{30}
\]
For sufficiently large \(R\) all gap labels are at least \(H/2\), so **every** choice of gaps \(e^{-l_i-1}<g_i\le e^{-l_i}\) fits in time 1. For fixed leaf labels the split labels recover the internal levels from the bottom up. Consequently a realized ordered tuple is counted at most once.

Let \(N_R\) count the selected chains satisfying (29). There are at least \((cR)^{k-1}\) choices of internal levels for an absolute \(c>0\), since there are \(k/2^h\) nodes at height \(h\), each with at least \(4^{-h}R/2\) choices, and \(\sum h/2^h<\infty\). The Poisson formula, the gap volumes \((1-e^{-1})e^{-l_i}\), and (30) give
\[
   \lambda_R:=\widehat{\mathbb E} N_R
      \ge (cR)^{k-1}\big((1-e^{-1})\beta e^{-m} A/R\big)^k
      \ge R^{-1}(c_d'\beta^{1+\nu} A)^k .                         \tag{31}
\]
Choose \(A_d\) so that \(c_d'A_d>e^3\). Thus \(\lambda_R\to\infty\) along any sequence satisfying (28).

### 7.3. Strict slack for every proper overlap

For any nonempty selection of retained leaves of a subtree \(v\), define its effective level to be the sum of retained leaf labels in it minus the sum of the projected gap labels **between** these leaves, using the minimum rule of Section 4. The effective level is at least \(s_v\), and is at least \(s_v+H\) if any leaf in that subtree was deleted. This follows by induction. If just one child is represented, use its separation above the parent. If both are represented, the cross gap in the projection has label at most the split label in (29), so the two child lower bounds combine by subtraction of at most \(s_{v_L}+s_{v_R}-s_v\). A strict gain in either child persists.

For a nonempty proper retained subset \(J\) of the full chain, include now the projected gap from the origin, which has label at most \(s_o+mk\). With \(l^J\) denoting the list of projected gaps,
\[
                       \sum_{i\in J}r_i-\sum l^J\ge H-mk .          \tag{32}
\]
This bound also handles a single shared vertex.

Compute the second moment by inserting a first chain and counting a second one. Disjoint pairs contribute \(\lambda_R^2\), identical pairs \(\lambda_R\). For an intermediate overlap, fix the indices matched in each chain, their order being forced, and fix the second word. Give the second chain's matched vertices their already specified times and marks. The volume in its remaining times is bounded by
\[
                         \exp\left(-\sum l_i+\sum l^J\right),
\]
where the labels refer to the second chain and \(J\) is its matched set. Indeed between successive fixed points (including the initial origin) omit one gap with smallest label and use the other gaps as integration variables, with absolute Jacobian one. In a terminal stretch after the last fixed point include all gaps. Multiply by the intensities for the unmatched vertices. Since \(\tilde b_r\le A/R\), by (30) and (32) the resulting bound for each such completion is
\[
    \max(1,\beta A)^k
       \exp\left(\sum_{i\notin J}r_i-\sum l_i+\sum l^J\right)
                       \le \max(1,\beta A)^k e^{-H}.
\]
There are at most \(4^k\) match patterns and \((C R^2)^k\) second words. Since \(H=R/k^2\gg k\log R\), their entire contribution per first chain is \(o(1)\), uniformly. Thus
\[
                  \widehat{\mathbb E}N_R^2
                  \le\lambda_R^2+(1+o(1))\lambda_R .                \tag{33}
\]
The auxiliary colors cause no change to (26): the factorial moment formula for the selected process leaves both its residual process and its independent complement with their original laws.

### 7.4. Realizing the gain

Take \(a=e^{-2R/\nu}\), so every counted mark is present. Call a counted chain good if its total cost in (27) is at most \(4C_0(k+1)\). By (26) and insertion its expected good count is at least \(3\lambda_R/4\). Its second moment is at most (33). Cauchy–Schwarz gives a probability bounded away from zero of at least one good chain. By (27), (30) and the bin definitions, such a chain realizes
\[
             \nu\log W^a
                     \ge k(m+\nu\log\beta-1)-4C_0(k+1)\ge k .
\]
Thus the size-biased cutoffs are not tight, i.e. the ordinary mean-one small-noise martingale is not uniformly integrable. By Section 2 this is degeneracy. Equations (14), (28) give arbitrarily large such \(R\) whenever \(\beta^{1+\nu}L>2A_d\). This proves Theorem 1, enlarging the upper constant as necessary.

## 8. The mild equation in the full nondegenerate regime

We include the stochastic integral argument because convergence of the positive series alone would not identify a mild solution. We need no moment assumption above order one on the conditional limits.

**A closure estimate.** Fix a Poisson measure with diffuse time coordinate on a finite time interval, with deterministic intensity \(\mu\). Suppose predictable \(J_n\) satisfy \(\mathbb E\int |J_n|\,d\mu<\infty\) and \(J_n\to J\) almost everywhere for \(\mathbb P\otimes\mu\). If the terminal compensated integrals \(Y_n=\int J_n(d\omega-d\mu)\) are Cauchy in \(L^1\), then
\[
 \int \phi(J)\,d\mu<\infty\ \text{a.s.},\qquad
 \int \phi(J_n-J)\,d\mu\longrightarrow0\ \text{in probability},
               \qquad \phi(w)=|w|^2\wedge |w| .                    \tag{34}
\]
Consequently the compensated integral of \(J\) exists and is the probability limit of \(Y_n\).

Here is a proof for the Poisson time-space intensities used here. Let \(M\) be the martingale with integrand \(J_n-J_m\) and terminal value \(Y_n-Y_m\). Stop at first exit from \([-1,1]\), or the terminal time if earlier. For \(g(x)=\sqrt{1+x^2}-1\) and \(|x|\le1\),
\[
                      g(x+w)-g(x)-g'(x)w\ge c\phi(w).
\]
This follows by strict convexity on bounded ranges and \(\sup_{|x|\le1}|g'(x)|<1\) at infinity. Apply the jump formula to \(g(M)\) up to this stop. The expectation of the linear integral is zero by bounded derivative and \(L^1\) integrability of the absolute integrand. The jump remainders are nonnegative, and their sum in expectation is at most \(\mathbb E|Y_n-Y_m|\) by optional sampling and \(g(x)\le |x|\). Compensation therefore bounds the expectation of the stopped integral of \(\phi(J_n-J_m)\) by \(C\mathbb E|Y_n-Y_m|\). The probability of an exit is at most \(\mathbb E|Y_n-Y_m|\) by Doob's inequality. It follows that for any \(\epsilon>0\),
\[
 \Pr\left(\int\phi(J_n-J_m)\,d\mu>\epsilon\right)
                           \le (1+C/\epsilon)\mathbb E|Y_n-Y_m|.
\]
Apply Fatou in the intensity variable and then to the strict exceedance event as \(m\to\infty\). This gives the second assertion of (34); the first follows since \(\phi(x+y)\le 4(\phi(x)+\phi(y))\) and each \(\int\phi(J_n)d\mu\) is finite almost surely.

For clarity, the integral in (34) is formed by compensating the part with \(|J|\le1\) in local \(L^2\) and the remaining part in local \(L^1\). The compensator integrals are continuous in the upper time by their time densities, so stopping when their sum reaches a deterministic bound gives the standard integrable pieces. Convergence of the difference integrals follows by stopping their \(\phi\)-integrals at \(\delta>0\), then using the isometry on the small part and the absolute first-moment bound on the large part, followed by \(\delta\downarrow0\). Equivalently this proves convergence in the Itô integrability-in-probability convention: the same bounds apply uniformly after multiplying an integrand by any predictable factor of modulus at most one, and the stopped pieces are approximable by predictable simple functions in their respective \(L^2,L^1\) norms.

**Application.** Use cutoffs \(a_n\downarrow0\) and let \(Z\) be the predictable limit where finite and existing, set to zero on the exceptional set. Predictability here follows from (6) with strictly earlier points: one can restrict the sum to bounded spatial regions, bounded marks, bounded numbers of terms and kernels evaluated with strictly positive final gap, then take measurable limits. In particular each earlier-point indicator \({\bf1}_{\{s>t_i\}}\) uses the mark only after its arrival. This representative agrees almost surely with the limit at each fixed \((s,y)\).

Fix \((t,x)\) and condition on all jumps \(z\ge1\). Denote by \(Z^\ge\) the series (6) using only these jumps and no compensation; use \(\mathbb E_<\) for averaging small jumps. We have
\[
              \mathbb E_< Z^{a_n}(s,y)=\mathbb E_< Z(s,y)=Z^\ge(s,y)
\]
with conditional \(L^1\) convergence at \((t,x)\), at almost every earlier time-space point, and at every earlier large-jump point \((s,y)\), for almost every conditioned configuration. The first two assertions use Section 2 and Fubini, the last the Poisson insertion formula since the kernel there uses only strictly earlier marks. By the last-jump decomposition and heat convolution,
\[
 \begin{split}
   \int_{s<t,z\ge1}\beta z p_{t-s}(x-y) Z^\ge(s,y)\,d\omega
      &=Z^\ge(t,x)-p_t(x),\\
   \int_0^t\int p_{t-s}(x-y) Z^\ge(s,y)\,dy\,ds
      &\le t Z^\ge(t,x).
 \end{split}                                                       \tag{35}
\]
For the inequality at fixed intermediate time one retains only terms with no later large jump. Both right sides are finite.

It follows that the large-jump term of the cutoff equation converges in conditional \(L^1\) to the one in (4), by summable domination of the conditional errors. Also
\[
      J_n(s,y,z)={\bf1}_{\{s<t,\ a_n\le z<1\}}
                            \beta z p_{t-s}(x-y) Z^{a_n}(s,y)
\]
has finite conditional expected absolute compensator integral by (35). The terminal compensated integral equals \(Z^{a_n}(t,x)\) minus the heat kernel and the large-jump term. These terminal values are therefore Cauchy in conditional \(L^1\). The integrands converge almost everywhere in the conditional product measure to the one in (4). Apply (34) to the small noise for almost every large-noise realization. Fubini gives the almost sure integrability condition and bounded convergence of conditional probabilities gives convergence in probability for the original space as well. The integrands are predictable also for the original filtration, and the compensated integrals there agree with the same probability limits. This proves (4) and Theorem 2.

## 9. Sources, distinctions and scope

* [Berger and Lacoin, *The continuum directed polymer in Lévy noise*, arXiv:2007.06484](https://arxiv.org/pdf/2007.06484), in particular §§2–3, Remarks 2.14–2.15, Lemma 3.7 and §§4.6–4.7, develop the cutoff model, its open gap, the size-biased Poisson insertion law and positivity from uniform integrability. We use those precedents. The additional step in Section 2 here is that a **single nonzero expectation of a limit**, without any assumed moment criterion for uniform integrability, implies that property at every time by splitting off a relay of arbitrary finite rate.
* [Berger, Chong and Lacoin, *The stochastic heat equation with multiplicative Lévy noise: Existence, moments, and intermittency*, arXiv:2111.07988](https://arxiv.org/pdf/2111.07988), §§1.3 and 2.1, especially (1.14), (1.19), Theorem 2.1, Proposition 2.2 and the statement directly following that proposition, are the immediate comparison. They prove sufficiency of the full logarithmic moment, a degeneracy criterion involving an additional denominator \((\log|\log z|)^{5+4/d+\epsilon}\), and indicate their expectation that the full logarithmic moment is necessary. Their result in dimension two is not at issue here. Their Theorem 2.5 gives a mild solution under their sufficient condition, in a wider initial-data formulation. See also their Lemma 4.1 and §§9.3–9.4, in particular (9.44) and (9.55): ordered Poisson chains, overlap integration and size-biased testing already appear there. We do not claim these general ideas. Here the upper argument uses projected loss on **all** subchains, with a dyadic variation saving despite unfixed lifts; the lower uses balanced tree levels with uniform strict slack on **every proper overlap**, plus the actual cutoff kernels under insertion. These give a different boundary and an amplitude transition.
* The elementary rank facts here are instances of standard submodular optimization; they have been proved directly to specify exactly which constraints the chain count uses.

Targeted searches of the indexed literature and public preprints did not reveal this cutoff trichotomy or a resolution of the indicated necessity prediction. No absolute priority is claimed. The results concern the positive-jump model (1), not signed jumps or Gaussian white noise, and apply pointwise in deterministic time and endpoint. No assertion about existence of a different, noncanonical mild solution in the degenerate regime is needed or made.
