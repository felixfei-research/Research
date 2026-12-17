# The optimal cost of an online spanning tree in random order

Felix Dongting Fei · December 17, 2026

## Abstract

The optimal expected cost of constructing a spanning tree of the complete graph from irrevocable, uniformly randomly ordered independent uniform edge offers converges. Its limit agrees with the analogous limit for independent Poisson offers on each edge. A finite-type deterministic control problem gives upper and lower enclosures whose difference tends to zero. The comparison uses a free contraction of large components, a penalty for unmerged components, and an online repair rule for the remaining genuine offers.



## Models and result
In the random-order model, every edge of \(K_n\) has an independent uniform weight on \([0,1]\) and is offered once, in independent uniformly random order. In the Poisson model, each unordered pair has independent offers with intensity \(dt\,dx\) on \([0,1]\times\mathbb R_+\), where an offer at \((t,x)\) costs \(x\). In either model, an online policy must make irrevocable decisions and produce a spanning tree by the terminal time almost surely. Independent policy randomization is allowed, but future genuine offers are not observed. Let \(D_n,F_n\) be the respective infima of expected cost.

**Theorem.**

There is a finite \(L\) such that \(D_n\to L\) and \(F_n\to L\). The finite-type control values \(J(h,K,M,A)\) defined below satisfy
\[
 \frac{h\,J(h,K,M,A)}{1+A/M}\le L\le J(h,K,M,A)+A/K,
 \qquad h=1-\epsilon,\quad A=4/\epsilon .
\]
The width tends to zero if \(\epsilon\downarrow0\) and \(K\epsilon,M\epsilon\to\infty\). For rational parameters each finite control value can be enclosed to arbitrary precision by rational time and control meshes.


Aldous, Angel and Berestycki [1] derive the finite Poisson equations and propose a fluid description; Aldous's problem page [2] asks whether the optimal random-order cost converges and what its limit is. Proposition 12 and §4.3 of [1] sketch the random-order upper comparison, without the reverse. The theorem gives convergence and an arbitrarily tight variational characterization rather than a numerical value or identification with their proposed infinite-dimensional equation.

## Poisson completion and finite-type truncation
A Poisson horizon \(h>0\) gives value \(F_n/h\), by rescaling time and cost marks. Starting with \(b+1\) components and with time \(\epsilon\) remaining, one can finish for expected cost at most \(4b/(n\epsilon)\) [1, Theorem 3(c), Corollary 4]. For completeness, with time \(s\) left accept offers between distinct components at price at most \(4/(ns)\). If \(C\) is the number of intercomponent vertex pairs, \(C\ge nb/2\): the sizes \(u_j\) satisfy \(u_j\le n-b\), so \(C=(n^2-\sum_j u_j^2)/2\ge nb/2\). The instantaneous expected cost rate plus drift of \(4b/(ns)\) is
\[
 \frac{4b}{ns^2}-\frac C2\left(\frac4{ns}\right)^2\le0.
\]
Apply this up to any positive time left, then take the terminal limit; if a nontrivial partition persists the acceptance hazard diverges. There are at most \(b\) merges, so completion occurs almost surely. In particular \(F_n\le4\).

Fix \(0<h<1\), \(K\ge1\) integer, \(M>0\) and \(A>0\). In an auxiliary model up to \(h\) only offers of weight at most \(M/n\) may be bought. Pay for selected offers joining different virtual components; merge any components of size greater than \(K\) into one virtual giant at no cost. Charge \(A/n\) at the end for each virtual component in excess of one. Write \(J_n^{\rm P}\) for the infimal expected paid cost plus penalty. The giant need not be connected physically.

Every virtual policy can be simulated with real edges: distinct virtual components are distinct physical components. Each real fragment first joining the giant has size \(>K\) upon its creation or becomes attached to a fragment of that size. Thus at most \(n/(K+1)\) physical components lie in the giant class, and other virtual components are physically connected. At the end there are at most the virtual count plus \(n/K\) physical components. Poisson completion on the independent remaining clocks gives, with \(h=1-\epsilon\) and \(A=4/\epsilon\),
\[
 F_n\le J_n^{\rm P}+A/K .
\]

For the opposite comparison run a nearly optimal unrestricted spanning policy on horizon \(h\) in a simulated forest. Follow each of its cheap accepted edges if it joins distinct virtual components. Ignored edges internal to a small virtual block change nothing. If both ends lie in different physical fragments of the same virtual giant, those fragments already have size \(>K\), so their merge changes no virtual component. Thus the terminal virtual partition is the closure under gratuitous large-component contraction of the forest obtained by deleting all expensive purchases. Deleting \(m\) edges from a tree leaves \(m+1\) components. The penalty is at most \(Am/n\), and each deleted edge costs \(>M/n\). Heavy clocks are independent of cheap clocks and can be supplied to the simulation by auxiliary randomness. For arbitrary \(A>0\) the infimum therefore satisfies
\[
 J_n^{\rm P}\le (1+A/M)F_n/h .
\]

## The common deterministic control problem
Let \(z_i\) count virtual components of size \(i\le K\), divided by \(n\), and set \(g=1-\sum_{i=1}^K iz_i\). Write \(0\) for the giant type; if \(g=0\) it has zero rate. For eligible marks \(a=nx\in[0,M]\), the Poisson type-pair intensities are \(n r_{ij}^{(n)}(z)\,da\). Here
\[
 r_{ij}=ijz_iz_j\quad(1\le i<j\le K),\qquad
 r_{ii}=i^2z_i^2/2,\qquad r_{0i}=giz_i .
\]
The finite-\(n\) correction is \(r_{ii}^{(n)}=r_{ii}-i^2z_i/(2n)\), with all other rates unchanged. Giant–giant edges are not used. The jumps are \(\Delta_{ij}/n\), where \(\Delta_{ij}=-e_i-e_j+\mathbf1_{\{i+j\le K\}}e_{i+j}\) for two positive types and \(\Delta_{0i}=-e_i\); an absent \(e_{i+j}\) term is omitted. Let the controls \(\theta_{ij}(t)\) be measurable with values in \([0,M]\), and let \(z\) solve
\[
 z'=\sum_{ij}r_{ij}(z)\theta_{ij}\Delta_{ij},\qquad z(0)=e_1 .
\]
The compact simplex \(z_i\ge0,\sum iz_i\le1\) is invariant: losses from a class vanish when it is absent, and no jump increases the mass in small components. The polynomial rates are Lipschitz on it, so the bounded measurable controlled ODE has a unique global solution there. Define
\[
 J(h,K,M,A)
 =\inf_\theta\left\{\int_0^h\sum_{ij}r_{ij}(z(t))
                            \frac{\theta_{ij}(t)^2}{2}\,dt
                   +A\sum_{i=1}^K z_i(h)\right\}.
\]

For each deterministic control accept precisely marks \(a\le\theta_{ij}\). State and cumulative-cost martingales have quadratic variations bounded by \(C/n\), as the rates are \(O(n)\) and the jumps \(O(1/n)\). The compensator equations and Gronwall show convergence in probability to the corresponding solution and cost. Paid cost is bounded by \(M\) because each purchase decreases the number of virtual components and costs at most \(M/n\). The terminal penalty differs from \(A\sum z_i(h)\) by at most \(A/n\). This proves the upper limit.

For the lower limit let \(\alpha_{ij,n}(t,a)\in[0,1]\) be the predictable acceptance probabilities averaged over eligible pair labels. They are obtained by integrating the rule for the next offer against its conditional label distribution given the past, and include any auxiliary randomization. Write \(\theta_{ij,n}=\int_0^M\alpha_{ij,n}(t,a)\,da\). That is the coefficient in the compensated state drift \(r_{ij}^{(n)}\theta_{ij,n}\Delta_{ij}\), while the cost drift is
\[
 r_{ij}^{(n)}\int_0^M a\,\alpha_{ij,n}(t,a)\,da
 \ \ge\ r_{ij}^{(n)}\theta_{ij,n}^2/2.
\]
The inequality is rearrangement toward the cheapest interval. State martingales vanish uniformly in probability, so tightness follows by bounded drift and the uniform Lipschitz bounds for integrated controls. Along a subsequence take a joint uniform-limit representation of the integrated controls and the state (the latter can be replaced by its continuous drift path within a uniform error tending to zero). The limiting integrated controls are absolutely continuous with derivative \(\theta\in[0,M]\). Uniform convergence of integrated controls and boundedness of derivatives give weak \(L^2\) convergence of the controls by distributional integration by parts. The rates converge uniformly. Pass the state compensator equations, and use weak lower semicontinuity of the rate-weighted sums of squared controls, with uniform convergence of the square-root weights. The terminal penalty converges and Fatou bounds the lower limit of expected cost by \(J\); on every limiting path the control is admissible for the deterministic infimum. This proves \(J_n^{\rm P}\to J\) without restricting the auxiliary policies to deterministic controls.

The comparisons in §2 now trap \(\liminf F_n\) and \(\limsup F_n\) between the two bounds of the theorem. Indeed \(J\le4(1+A/M)/h\), so their gap is at most
\[
 \left(1-\frac{h}{1+A/M}\right)\frac{4(1+A/M)}h+\frac AK .
\]
This tends to zero in the indicated order of scales and proves the Poisson limit.


### Finite approximation of the control value
For fixed \(h,K,M,A\), average an admissible control over each interval of a uniform mesh of size \(\Delta\), obtaining a piecewise constant control. All state paths have a uniform Lipschitz bound. For either control the state increment over one interval starting at \(t\) equals the drift with rates frozen at its starting state and the control integrated over the interval, up to \(C\Delta^2\). The integrated control is the same for the two paths. The Lipschitz constants of the rates and the discrete Gronwall inequality give a uniform \(C\Delta\) difference between the paths. The running cost on each interval may be computed with weights frozen at the original path's interval start, with total error \(C\Delta\) over all intervals. Nonnegative frozen weights and Jensen's inequality make the running cost of the averaged control no larger with those frozen weights. Its actual running cost and penalty therefore exceed those of the original control by at most \(C\Delta\), uniformly in the original policy.

Rounding the averaged controls to a rational mesh of spacing at most \(\rho\) changes the state and cost by at most \(C'\rho\), by the same drift and cost Lipschitz bounds. Thus the finite minimum of such piecewise constant controls lies between \(J\) and \(J+C\Delta+C'\rho\). For rational inputs a rational forward Euler computation for each of the finitely many controls gives a certified approximation: on each interval of constant control the vector field is polynomial, and the Lipschitz and size bounds on any fixed enlarged neighborhood of the compact feasible simplex bound the local Euler error by \(C''s^2\) for step \(s\); discrete Gronwall gives global error \(O(s)\). Taking \(s\) small enough keeps the approximants in that neighborhood by the same error estimate. One may include the accumulated cost as an additional ODE coordinate. The coefficients and bounds can all be bounded by explicit rational numbers on that neighborhood. Combining the finite-grid minimum with the mesh errors and the displayed bounds on \(L\) gives rational enclosures of arbitrary width. No numerical evaluation of the limit is needed for the theorem.

## A repair rule for genuine offers
Give each genuine edge an independent uniform arrival time on \([0,1]\), independent of the weights. This is equivalent to the random permutation: the ordered time vector is independent of edge permutation and weights and can be sampled as policy randomness with one time revealed at each offer. In the natural filtration, each edge still unseen at time \(t\) has an independent remaining uniform time in \((t,1)\) and independent uniform weight.

The following safeguard is imposed whenever the real policy must span. Accept an offer, provided it does not form a cycle, if rejecting it would disconnect the graph consisting of the already accepted forest and all other still unseen edges. That graph, with the current offer before a decision, stays connected. Initially it is complete, so the rule guarantees final feasibility for every arrival realization. No acceptance is forced while the unseen graph itself is connected.

Fix \(\eta>0\), put \(h=1-\eta\), and start repair there from an arbitrary history-adapted forest protected by the safeguard. Write \(R_0\) for its count minus one. We show that the expected additional cost is at most \(C_*\mathbb E R_0/(n\eta)+o(1)\), uniformly in such starting laws for fixed \(\eta\). Set \(\delta_j=\eta2^{-j}\), \(t_j=1-\delta_j\). Let \(J_*\) be maximal with \(\delta_{J_*}n\ge C_0\log n\). With probability \(1-o(n^{-2})\), at every \(t_j\), \(j\le J_*\), every cut with vertex sides of sizes \(s,n-s\) has at least \(\delta_j s(n-s)/2\) unseen edges. For a fixed time and cut apply binomial Chernoff, sum at most \(2n^s\) cuts for \(s\le n/2\), and then sum over \(O(\log n)\) stages, choosing \(C_0\) large. This is a statement about the genuine unseen graph, hence uniform over policies.

From \(t_j\) to \(t_{j+1}\), \(j<J_*\), accept intercomponent offers up to price \(b/(n\delta_j)\) as well as the safeguard, with fixed sufficiently large \(b\). The threshold is at most one for all such stages when \(n\) is large. Conditionally at \(t_j\), each unseen edge independently belongs to that stage and is below the threshold with probability \(b/(2n\delta_j)\). The final partition is at least as connected as that obtained by adding all those edges to the starting partition. Conditional on a good start, let the starting number minus one be \(R\), and the resulting number minus one \(r\). If \(R\ge1\) and \(r>q_0R\), split the resulting components by number into two groups as equal as possible. The cut is a union of starting components; its smaller vertex side has at least \(\max(1,r/2)\) vertices, and its other side at least \(n/2\). None of its at least \(\delta_j n\max(1,r/2)/4\) unseen edges is among the suitable arrivals. A union bound over at most \(2^{R+1}\) starting-component subsets gives conditional probability at most
\[
 2^{R+1}\exp\{-c b\max(1,q_0R)\}
\]
for that event. For fixed \(q_0>0\) this is at most \(q_0\) for every \(R\ge1\) by taking \(b\) large (small \(R\) included). Thus \(\mathbb E(r\mid\mathcal F_{t_j})\le 2q_0R\) on good starts. Take \(q=2q_0<1/4\). At any bad start use \(r\le n\). It follows, without conditioning on any future good event, that
\[
 \mathbb E R_j\le q^j\mathbb E R_0+
       \frac{n}{1-q}\mathbb P(\text{some bad start}).
\]
All threshold edges through \(t_{J_*}\) have expected cost at most
\[
 \sum_{j<J_*}\frac{b\,\mathbb E R_j}{n\delta_j}
 \le \frac{C_*\mathbb E R_0}{n\eta}+o(1),
\]
since each stage buys at most \(R_j\) edges. The safeguard need not trigger before \(t_{J_*}\) on the good event, so its early cost is \(o(1)\). After \(t_{J_*}\), accept only the safeguard, at total cost at most \(R_{J_*}\), whose expectation tends to zero since \(q<1/4\) and \(J_*=\log_2(n/\log n)+O_\eta(1)\). The desired repair bound follows. Starting repair from zero time with \(\eta=1\) also gives a uniform bound on \(D_n\).

## Random-order control and comparison
The genuine auxiliary value \(J_n^{\rm D}(h,K,M,A)\) uses the same virtual rule, cost cutoff and penalty as the Poisson auxiliary problem on a fixed horizon \(h<1\); it observes the actual past random-order graph and has no terminal spanning constraint. We first verify
\[
 J_n^{\rm D}(h,K,M,A)\longrightarrow J(h,K,M,A).
\]
With probability \(1-e^{-cn}\), simultaneously for all \(t\le h\) and all disjoint vertex sets \(U,V\), the number of unseen edges between them differs from \((1-t)|U||V|\) by at most \(C n^{3/2}\), and the analogous bound holds for the \(\binom{|U|}{2}\) internal edges of every set \(U\). Indeed at each deterministic time apply Hoeffding to independent arrival indicators, union bound over at most \(4^n\) choices, and use a time mesh of size at most \(n^{-2}\). Between mesh points the unseen count decreases, and its expectation changes by \(O(1)\). This makes the bound valid even for adaptive sets.

Apply it to the vertex sets of the present virtual type classes. For two distinct types all cross pairs are eligible. For a repeated positive type omit edges internal to small components, at most \(nK\) pairs. Each available unordered pair at time \(t\) has actual marked hazard \(da/[n(1-t)]\) with \(a=nx\in[0,M]\). Thus the type-pair rates are \(n r_{ij}(z)\,da+O_{h,K}(n^{1/2})\,da\) on the uniform event. On every realization they are bounded by \(C_h n\,da\), so the martingale quadratic variation remains \(O(1/n)\) even on the complement. The rate error divided by \(n\) vanishes uniformly in probability. The proof of §3 now applies: the deterministic cutoff rules realize the upper limit, and adapted probabilities averaged over the currently available labels give the same rearrangement and weak-compactness lower limit. In particular no independence between the block partition and genuine unseen graph is assumed.

### Upper comparison
Fix \(h=1-\eta\) and set \(A=C_*/\eta\). Simulate a near-optimal genuine virtual policy up to \(h\) in the actual forest, with the safeguard always enabled. Without the safeguard, real fragments belonging to the virtual giant all have size greater than \(K\) as in the Poisson argument. With the safeguard, the actual partition is only coarser: follow each simulated accepted edge in the real forest unless already internal, and use the safeguard's additional edges when necessary. Thus the actual residual component number minus one is at most the virtual number minus one plus \(n/K\). Early safeguard cost is \(o(1)\), since the unseen graph at \(h\) is connected except with probability \(o(n^{-2})\) by the cut estimate in §4. Repair with the genuinely remaining edges therefore gives
\[
 \limsup_n D_n\le J(h,K,M,A)+A/K
       \le (1+A/M)L/h+A/K .
\]
For the last step use the Poisson lower comparison, which holds for any \(A\). Take \(K,M\to\infty\) then \(\eta\downarrow0\).

### Lower comparison
Fix a separate reserve \(\epsilon_0>0\), put \(A=4/\epsilon_0\) and \(h_0=1-\epsilon_0\). Take \(h=1-\delta>h_0\) with \(\delta\) small, keeping \(A\) fixed. Simulate a nearly optimal genuine spanning policy, but in the auxiliary policy up to \(h\) follow only its early cheap purchases that merge virtual blocks. At time \(h\), the virtual count minus one is at most the number of forgotten edges of the full shadow tree, by the same closure argument as for the Poisson comparison. These forgotten edges consist of early expensive purchases and all late purchases. Their expected counts divided by \(n\) are bounded respectively by \(D_n/M+o(1)\) and
\[
 \frac{\delta b}{2}+\frac{D_n}{b}+o(1)\qquad(n\ge b>0).
\]
For the latter bound, all genuine late offers of weight at most \(b/n\) have expected count \(\binom{n}{2}\delta b/n\); remaining purchased offers are charged against their cost. With \(b=\delta^{-1/2}\) and uniform boundedness of \(D_n\), the late bound is \(O(\sqrt{\delta})+o(1)\). This is an analysis of the terminal penalty, not a policy using future offers. Passing to the finite-type limit along a \(\liminf D_n\) sequence gives
\[
 J(h,K,M,A)\le(1+A/M)\liminf_n D_n+C A\sqrt\delta .
\]

For comparison to the Poisson limit, compress a deterministic \(h\)-horizon control to \(h_0\) by time reparametrization and multiplication of its thresholds by \(h/h_0\). The terminal state and penalty are unchanged, and running cost is multiplied by \(h/h_0\). As the penalty is nonnegative,
\[
 J(h_0,K,(h/h_0)M,A)\le (h/h_0)J(h,K,M,A).
\]
The Poisson upper comparison at \(h_0\) gives \(L\le J(h_0,K,(h/h_0)M,A)+A/K\). Consequently \(J(h,K,M,A)\ge(h_0/h)(L-A/K)\). Let \(\delta\downarrow0\) first with fixed \(A\), then \(K,M\to\infty\), and finally \(\epsilon_0\downarrow0\). We obtain \(\liminf_n D_n\ge L\), completing the proof.

## References

1. D. Aldous, O. Angel and N. Berestycki. [Online random weight minimal spanning trees](https://www.stat.berkeley.edu/~aldous/Research/OP/Beres2008.pdf). Draft, 2008.
2. D. Aldous. [The online MST of the randomly-weighted complete graph](https://www.stat.berkeley.edu/~aldous/Research/OP/online_zeta3.html). Open problem page.
