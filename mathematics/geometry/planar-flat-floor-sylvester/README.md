# Sharp lower bound and a square-bound counterexample for the planar flat-floor Sylvester problem

Felix Dongting Fei · December 17, 2026

For a convex planar body whose exact intersection with a supporting line is a nondegenerate segment, include that floor in the hull of m uniform points. The probability that every sample point lies on the hull boundary is at least `2^m / (m!(m+1)!)`. For m ≥ 2, equality holds exactly for triangles based on the floor, even when horizontal overhang is allowed.

The same paper gives a rational pentagon that exceeds the square upper bound at m = 3 on the full class in [Marckert and Morin’s Conjecture 1.8](https://doi.org/10.1214/26-EJP1563). The counterexample is outside the subprism class. Neither result settles the ordinary Sylvester problem without a fixed floor.

[Paper (PDF)](proof.pdf) · [LaTeX source](proof.tex) · [Markdown source](proof.md) · [BibTeX](citation.bib) · [Exact rational replay](verify-pentagon.py)

Run `python3 verify-pentagon.py` to check the pentagon arithmetic. It verifies a probability lower bound, not an exact probability.

[Lean: exact quantitative flat-floor bound (Part II)](lean-flat-floor-quantitative/) verifies measurability of the whole anchored hull-boundary event and the lower bound 1644157209101 / 7881787089701 for three independent uniform points in the normalized pentagon. This is not the exact probability or a Part I result.
