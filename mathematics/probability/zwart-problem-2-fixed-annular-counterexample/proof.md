# Failure of the heavy-traffic process limit for a fixed symmetric queue

Felix Dongting Fei · December 17, 2026

The complete proof, including the Pareto processor-sharing input, is in the [native article](proof.pdf) and its [LaTeX source](proof.tex). This guide summarizes the theorem and how the proof fits together.

## Theorem

Fix $1<\alpha<2$, $d>0$, and service tail $\mathbb{P}(S>x)=(1+x)^{-\alpha}$. Write $h_n=n^{1/\alpha}$, $r_n=n/h_n$, $m=\mathbb{E}S$, and choose Poisson rates $\kappa_n m=1-d/r_n$. There is one fixed work-conserving symmetric positional discipline, used at every $n$, for which the rescaled empty-start queue length $Q_n(n\,\cdot)/r_n$ does not converge weakly in local $J_1$. This answers [Zwart’s Problem 2](https://arxiv.org/html/2202.02366v1#S2) in the negative for the full class he specifies. It does not show non-tightness or address all possible regularly varying input laws.

## Proof guide

1. Kelly’s stationary residual product law and coupled workload clearing compare stationary finite-window statistics to late empty-start statistics uniformly over all positional disciplines.
2. The article proves the needed two pure limits. The LCFS forest is Galton–Watson with mixed Poisson offspring; the scaled jump walk and extinction check give the drifted height limit by Duquesne–Le Gall. For processor sharing it proves Lambert–Simatos’s missing short-wide excursion criterion (12), treating the ordinary arriving root, not a size-biased equilibrium root. The conditional ordinary-root transfer in [Lambert–Simatos, Proposition 5.4](https://arxiv.org/html/1206.3800v2#S5) requires a hit-event normalizer; the article instead supplies a direct ordinary-root proof using the original Appendix A framework and the ordinary-root hit asymptotic in Lemma 3.3.
3. Killed-potential moments show positive probability of interior roughness for processor sharing at a Hölder exponent for which the height-process limit is regular. An excursion time-average argument yields distinct limiting stationary expectations for a common continuous test supported in a fixed positive size band.
4. A single queue-size table alternates processor sharing and LCFS on widely separated annuli. The test then samples the two different stationary limits along two sequences of traffic parameters. Uniform clearing transfers the discrepancy to the original empty-start convergence question.

Fralix–Zwart’s exact fixed-time insensitivity and the previously recognized distinction between pure process laws are both prior. The construction concerns nonconvergence under one fixed table, not switching disciplines with the traffic parameter.
