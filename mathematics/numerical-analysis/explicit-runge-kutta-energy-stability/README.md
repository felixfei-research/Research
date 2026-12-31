[Research](../../../README.md) / [Numerical analysis](../README.md) · [All papers](../../../catalog/index.md)

# Runge–Kutta energy stability: unbounded pointwise autonomous order and sharp uniform order-four barrier

Felix Dongting Fei · December 17, 2026

[**Paper**](proof.pdf) · [alphaXiv v4](https://www.alphaxiv.org/abs/2612.runge-kutta-energy-stability-orderv4.pdf) · [LaTeX](proof.tex) · [Earlier proof](proof.md) · [BibTeX](citation.bib) · [Exact arithmetic check](verify-rk4.py)

[Ranocha and Ketcheson (2020), §6](https://arxiv.org/html/1909.13215#S6) asked whether explicit energy-stable Runge–Kutta methods can attain order four or higher. For each fixed autonomous semibounded locally Lipschitz field and initial state, arbitrarily high order is possible when the step threshold may depend on both.

A uniform step restriction based on the state Lipschitz constant imposes a sharp order-four ceiling, attained by a ten-stage method. Order four is also sharp for pointwise stability in the nonautonomous class. Every higher-order tableau fails along a sequence of arbitrarily small steps for one fixed jointly C¹ field and initial state.

Run the arithmetic check with Python 3: `python3 verify-rk4.py`. It checks the ten-stage tableau’s rational identities, order conditions and stability constants, not the analytic proofs.

**Complete original five-theorem Lean formalization.** [Verified full-paper source and replay package](lean-full-paper/README.md), with final root [RKOriginalFiveTheorems.lean](lean-full-paper/RKOriginalFiveTheorems.lean). All original theorem claims are covered on one actual tableau/step model, including local-IVP classical order, real/complex exact fourth-order attainment, arbitrary-order pointwise autonomous construction, exact prescribed-radius criterion and bounded smooth necessity witnesses, and one jointly C1 compact fixed-field obstruction in the exact original dimension. New proof sources 32; 3 historical namespace relocations and 28 original modules are not new credit. Original manuscript and prior work unchanged.

<a name="formalization"></a>
<details>
<summary>Historical scopes of earlier individual Lean packages</summary>

[Lean: rational order-condition certificate](lean/) · [Lean: real and complex one-step stability (Part III)](lean-energy-stability/). The stability proof covers the real and complex ten-stage scheme under `hL ≤ 1/2048`. A [separate Lean proof of local order](lean-energy-stability/README-order.md) establishes fourth-order local accuracy for real C⁵ nonautonomous problems and rules out fifth order for this tableau. It does not prove complex accuracy, global convergence, or maximality among methods.

[Lean: uniform stability sufficiency for a fixed real tableau (Part II)](lean-uniform-certificate/). This proves (ii)⇒(i) of Theorem 2, not necessity or the general order ceiling.

[Lean: fifth-order obstruction to the uniform stability certificate (§4)](lean-uniform-certificate/README-order-five-certificate.md). This rules out the certificate, not fifth-order stability in general.

[Lean: uniform stability equivalence for original real tableaux](lean-uniform-certificate/README-chronological.md). The proof uses step-preserving chronological reduction and rules out order five or higher in this positive-radius uniform class. It does not cover the per-field question or the same-field sequence in §5.

The [Lean fixed-field supplement](lean-fixed-field/) verifies the Part II, §5 obstruction: for an original real explicit tableau of classical order at least five and any positive Lipschitz cap, one compactly supported, jointly C¹, semibounded nonautonomous field gives strict one-step norm growth from the same unit initial state along a decreasing sequence of positive step sizes tending to zero.

[Lean: fixed-step autonomous/nonautonomous equivalence](lean-fixed-step-autonomous/) verifies the equivalence in Part I for the original real explicit tableau with row-sum nodes and the stated smooth scalar local order-two hypothesis, at fixed positive step and state Lipschitz bound. It is not Theorem A or the separate one-field result with varying initial states.

[Lean: one autonomous field with varying starts](lean-fixed-step-autonomous/ONE-FIELD-AUTONOMOUS.md) verifies the Part I result for the original real explicit tableau under the stated smooth planar order-five test: a single small compactly supported semibounded C¹ field gives strict norm growth at dyadic steps from varying equal-norm initial states. It does not give a fixed initial state.

[Lean: pointwise autonomous energy stability at unbounded order (Theorem A)](lean-pointwise-unbounded-order/) verifies classical order exactly 2k+1 for every k ≥ 1, with energy nonincrease from each fixed initial state for sufficiently small steps under the stated assumptions. This is not a uniform step restriction.

</details>

<!-- proof packages -->

## Lean

<details>
<summary>7 proof packages</summary>

- [Lean certificate for the ten-stage Runge–Kutta tableau](lean/README.md)
- [Ten-stage Runge–Kutta one-step energy stability](lean-energy-stability/README.md)
- [Fixed-field obstruction for order-five explicit Runge–Kutta methods](lean-fixed-field/README.md)
- [Fixed-step autonomous and nonautonomous Runge–Kutta stability](lean-fixed-step-autonomous/README.md)
- [Complete original Runge–Kutta five-theorem manuscript](lean-full-paper/README.md)
- [Arbitrarily high order with pointwise autonomous energy stability](lean-pointwise-unbounded-order/README.md)
- [Sufficient certificate for uniform explicit Runge–Kutta energy stability](lean-uniform-certificate/README.md)

</details>

<!-- /proof packages -->
