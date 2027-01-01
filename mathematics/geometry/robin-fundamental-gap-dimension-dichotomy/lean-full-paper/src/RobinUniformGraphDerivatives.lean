import RobinLocalizedModeDerivatives
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1800000
theorem convex_interval_deriv_bound {f:ℝ→ℝ} {l r x δ:ℝ} (hδ:0<δ) (hx: x∈Icc (l+δ) (r-δ))
    (hC:ConvexOn ℝ (Icc l r) f) (hD:DifferentiableAt ℝ f x) {A B:ℝ}
    (hf:∀ y∈Icc l r,f y∈Icc A B) :
    |deriv f x|≤(B-A)/δ := by
  have hl:l<x:=by linarith [hx.1]
  have hr:x<r:=by linarith [hx.2]
  have hX:x∈Icc l r:=⟨hl.le,hr.le⟩
  have hL:l∈Icc l r:=⟨le_rfl,hl.le.trans hr.le⟩
  have hR:r∈Icc l r:=⟨hl.le.trans hr.le,le_rfl⟩
  have h1:=hC.slope_le_deriv hL hX hl hD
  have h2:=hC.deriv_le_slope hX hR hr hD
  have hF:=hf x hX
  have hFl:=hf l hL
  have hFr:=hf r hR
  have hAB:0≤B-A:=sub_nonneg.mpr (hF.1.trans hF.2)
  have hlow:-(B-A)/δ≤slope f l x:=by
    rw [slope_def_field]
    apply (le_div_iff₀ (sub_pos.mpr hl)).mpr
    have H:=mul_le_mul_of_nonneg_left (show δ≤x-l by linarith [hx.1]) (div_nonneg hAB hδ.le)
    rw [div_mul_cancel₀ _ hδ.ne'] at H
    rw [neg_div]
    nlinarith only [H,hF.1,hFl.2]
  have hup:slope f x r≤(B-A)/δ:=by
    rw [slope_def_field]
    apply (div_le_iff₀ (sub_pos.mpr hr)).mpr
    have H:=mul_le_mul_of_nonneg_left (show δ≤r-x by linarith [hx.2]) (div_nonneg hAB hδ.le)
    rw [div_mul_cancel₀ _ hδ.ne'] at H
    linarith only [H,hFr.2,hF.1]
  exact abs_le.mpr ⟨by convert hlow.trans h1 using 1 <;> ring,h2.trans hup⟩
theorem localized_graph_deriv_bound (K:DiameterAlignedBody) {β l r δ s:ℝ} (hβ:0<β)
    (hδ:0<δ) (hs:s∈Icc (l+δ) (r-δ))
    (hS:∀ x∈Icc l r,localizedAxial K β hβ x∈Ioo (0:ℝ) 1)
    (hR:DifferentiableAt ℝ (localizedRoof K β hβ) s)
    (hF:DifferentiableAt ℝ (localizedFloor K β hβ) s):
    |deriv (localizedRoof K β hβ) s|≤1/δ ∧ |deriv (localizedFloor K β hβ) s|≤1/δ := by
  obtain ⟨hC,hV,hB⟩:=localized_graphs_on_interval K hβ hS
  have H1:=convex_interval_deriv_bound hδ hs hC.neg hR.neg
    (A:= -1) (B:=0) (fun y hy=>⟨by change -1≤ -localizedRoof K β hβ y;linarith [(hB y hy).2.1],by change -localizedRoof K β hβ y≤0;linarith [(hB y hy).1]⟩)
  have H2:=convex_interval_deriv_bound hδ hs hV hF
    (A:= -1) (B:=0) (fun y hy=>⟨(hB y hy).2.2.1,(hB y hy).2.2.2⟩)
  constructor
  · simpa [deriv.neg,deriv_neg] using H1
  · simpa using H2
#print axioms convex_interval_deriv_bound
#print axioms localized_graph_deriv_bound
end RobinFull
