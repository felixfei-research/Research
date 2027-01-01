import RobinUniformPoincareCore
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
open EndoConnected
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 800000
def constantH1 (K : Region dim) : H1 K := H1SmoothValue K (fun _=>1) contDiff_const
theorem constant_H1_mass (K : Region dim) : H1Mass K (constantH1 K)=constantBulk K := rfl
theorem constant_H1_partial (K : Region dim) (i : Fin dim) : partialMap K.carrier i (constantH1 K).val=0 := by
  unfold constantH1
  apply Lp.ext
  filter_upwards [H1_smooth_partial_ae K (fun _=>1) contDiff_const i,Lp.coeFn_zero (μ:=BulkMeasure K.carrier) (E:=ℝ) (p:=2)] with z hz hz0
  rw [hz,hz0]
  simp [bulkPartial]
theorem constant_bulk_norm_sq (K : Region dim) : ‖constantBulk K‖^2=(BulkMeasure K.carrier).real univ := by
  rw [endo_Lp_norm_sq]
  have H := (memLp_const (1:ℝ) : MemLp (fun _ : Point dim=>1:Point dim→ℝ) 2 (BulkMeasure K.carrier)).coeFn_toLp
  have he : (∫ z,(constantBulk K z)^2 ∂BulkMeasure K.carrier)=∫ _ : Point dim,(1:ℝ) ∂BulkMeasure K.carrier := by
    apply integral_congr_ae
    filter_upwards [H] with z hz
    change constantBulk K z=1 at hz
    rw [hz,one_pow]
  rw [he,integral_const,smul_eq_mul,mul_one]
theorem constant_trace_norm_sq (K : CenteredRegion dim) : ‖H1Trace K (constantH1 K.region)‖^2=(surfaceMeasure K).real univ := by
  change ‖H1Trace K (H1SmoothValue K.region (fun _=>1) contDiff_const)‖^2=_
  rw [smooth_H1_trace_norm_sq K contDiff_const]
  simp only [one_pow,integral_const,smul_eq_mul,mul_one]
theorem constant_bulk_pos (K : Region dim) : 0<‖constantBulk K‖ := by
  have H := constant_bulk_norm_sq K
  have hvol : 0<(BulkMeasure K.carrier).real univ := by
    unfold Measure.real BulkMeasure
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact ENNReal.toReal_pos (K.open_carrier.measure_pos volume K.nonempty).ne' ((measure_mono subset_closure).trans_lt K.compactClosure.measure_lt_top).ne
  nlinarith [norm_nonneg (constantBulk K)]
#print axioms constant_H1_mass
#print axioms constant_H1_partial
#print axioms constant_bulk_norm_sq
#print axioms constant_trace_norm_sq
#print axioms constant_bulk_pos
end RobinFull
