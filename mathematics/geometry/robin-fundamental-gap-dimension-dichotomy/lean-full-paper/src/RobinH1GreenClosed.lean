import RobinH1GreenBoundary
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 800000
theorem H1_green_boundary (K : CenteredRegion dim) (hd : 0<dim) (i : Fin dim)
    (u : H1 K.region) {φ : Point dim→ℝ} (hφ : ContDiff ℝ 1 φ) (hC : HasCompactSupport φ) :
    bulkPair K.region φ hφ.continuous (partialMap K.region.carrier i u.val)+
    bulkPair K.region (bulkPartial i φ) (partial_continuous hφ i) (H1Mass K.region u)=
    ⟪boundaryTestLp K i φ hφ.continuous,H1Trace K u⟫_ℝ := by
  obtain ⟨f,hf,ht⟩:=H1_smooth_dense_sequence K.region u
  let L : H1 K.region→ℝ := fun v=>bulkPair K.region φ hφ.continuous (partialMap K.region.carrier i v.val)+
    bulkPair K.region (bulkPartial i φ) (partial_continuous hφ i) (H1Mass K.region v)
  let R : H1 K.region→ℝ := fun v=>⟪boundaryTestLp K i φ hφ.continuous,H1Trace K v⟫_ℝ
  have hL : Continuous L := ((bulk_pair_cont K.region _ _).comp ((partialMap K.region.carrier i).continuous.comp continuous_subtype_val)).add
    ((bulk_pair_cont K.region _ _).comp (H1Mass K.region).continuous)
  have hR : Continuous R := continuous_const.inner (H1Trace K).continuous
  have hl := hL.continuousAt.tendsto.comp ht
  have hr := hR.continuousAt.tendsto.comp ht
  have he : L ∘ (fun n=>H1SmoothValue K.region (f n) (hf n)) =
      R ∘ (fun n=>H1SmoothValue K.region (f n) (hf n)) :=
    funext fun n=>smooth_H1_green_boundary K hd i (hf n) hφ hC
  rw [he] at hl
  exact tendsto_nhds_unique hl hr
theorem zero_trace_green (K : CenteredRegion dim) (hd : 0<dim) (i : Fin dim)
    (u : H1 K.region) (hT : H1Trace K u=0) {φ : Point dim→ℝ} (hφ : ContDiff ℝ 1 φ) (hC : HasCompactSupport φ) :
    (∫ x in K.region.carrier,(partialMap K.region.carrier i u.val) x*φ x)=
      -(∫ x in K.region.carrier,(H1Mass K.region u) x*bulkPartial i φ x) := by
  have H := H1_green_boundary K hd i u hφ hC
  rw [hT,inner_zero_right,bulk_pair_integral,bulk_pair_integral] at H
  simp_rw [mul_comm (φ _),mul_comm (bulkPartial i φ _)] at H
  exact eq_neg_of_add_eq_zero_left H
#print axioms H1_green_boundary
#print axioms zero_trace_green
end RobinFull
