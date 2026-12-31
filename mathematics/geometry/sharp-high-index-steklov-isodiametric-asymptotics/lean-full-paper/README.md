# Complete original sharp high-index Steklov isodiametric asymptotics

# Original manuscript crosswalk

The original manuscript (unchanged `manuscript.tex` and `manuscript.pdf`) concerns bounded open convex planar domains, equivalently interiors of compact convex planar bodies with nonempty interior. The spectral definitions use the actual weak H¹ space and one-dimensional Hausdorff boundary measure.

- Sharp diameter–Steklov asymptotic: `SharpSteklov.steklov_original_diameter_product_limit` proves the displayed limit over all compact convex planar bodies with interior; `steklov_original_alpha_exact` gives the unique positive solution α tanh α=1.
- Saturation geometry: `steklov_original_saturated_geometry` and `steklov_original_any_diameter_placement` cover Hausdorff collapse, local uniform rescaled width, maximum width and area, including arbitrary isometric diameter placements.
- Stronger printed nondegenerate perimeter lemma: `steklov_original_nondegenerate_limsup` applies to arbitrary Hausdorff-convergent nondegenerate convex bodies and arbitrary natural index sequence tending to infinity; limsup σ_k/k ≤ π/P(K), with actual Hausdorff boundary perimeter. The aligned form, actual fitted roof/floor windows and convergent normalization subsequence discharge the geometry without a continuity hypothesis on chosen diameter endpoints.
- Actual physical spectrum: the weak graph, smooth approximation and compact trace, harmonic spectral family, zero eigenvalue, positivity, monotonicity and multiplicity, exact minmax/negative-plane criterion and physical similarity covariance are supplied by the imported actual proofs (`steklov_actual_weak_eigen`, `steklovActualSpectralData`, `steklov_actual_negative_plane_iff`, `steklov_actual_body_scaling`). Rectangle lower-bound construction uses actual weak-form separation estimates rather than an assumed exterior spectral formula.

All displayed main conclusions and the stronger printed nondegenerate perimeter lemma are verified. Native kernel query is retained verbatim; there are 125 newly compiled proof modules and 259 named axiom audit events, not 259 distinct theorem claims. Historical 124 source modules (72 target +52 Jordan) /239 audit events were independently replayed with zero new credit. The actual main closure 248 comprises 125 new, 72 historical target and 51 Jordan providers. Original references and attribution remain unchanged.

## Replay

Use Lean 4.24.0 and Mathlib f897ebcf72cd16f89ab4577d0c826cd14afaafc7. Copy exact repository paths from FULL-PAPER-DEPENDENCY-CLOSURE.json into isolated module filenames; compile in BUILD-ORDER-FULL-PAPER.tsv order using pinned stock and fresh project output on LEAN_PATH. No private sources or historical duplicate paths. QueryOriginalManuscript.lean.txt is the actual kernel statement/axiom query. Independent native replay and original-scope hostile examination passed.
