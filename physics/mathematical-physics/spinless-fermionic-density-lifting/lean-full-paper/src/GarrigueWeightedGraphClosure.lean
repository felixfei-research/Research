import GarrigueWeightedL2Operator

noncomputable section
open scoped ENNReal NNReal Topology BigOperators
open MeasureTheory Filter Set
namespace GarrigueFull
variable {X H I:Type*} [MeasurableSpace X] {μ:Measure X} [Fintype I]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "Z" => Lp H 2 μ × (I→Lp H 2 μ)

def graphSquaredBound (D:ℝ≥0∞) (z:Z) : ℝ≥0∞ :=
  ‖z.1‖ₑ^(2:ℝ)+D*∑ i,‖z.2 i‖ₑ^(2:ℝ)

theorem graphSquaredBound_finite {D:ℝ≥0∞} (hD:D≠⊤) (z:Z) :
    graphSquaredBound D z≠⊤ := by
  unfold graphSquaredBound
  rw [ENNReal.rpow_ofNat]
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.pow_ne_top enorm_ne_top,
    ENNReal.mul_ne_top hD (ENNReal.sum_ne_top.mpr fun i _=>by
      rw [ENNReal.rpow_ofNat]; exact ENNReal.pow_ne_top enorm_ne_top)⟩

theorem graphSquaredBound_continuous {D:ℝ≥0∞} (hD:D≠⊤) :
    Continuous (graphSquaredBound (μ:=μ) (H:=H) (I:=I) D) := by
  unfold graphSquaredBound
  apply Continuous.add
  · exact ENNReal.continuous_rpow_const.comp continuous_fst.enorm
  · exact ENNReal.continuous_const_mul hD |>.comp
      (continuous_finset_sum _ fun i _=>ENNReal.continuous_rpow_const.comp (continuous_apply i |>.comp continuous_snd).enorm)

theorem weighted_graph_closure_bound (w:X→ℝ≥0∞)
    (hw:AEMeasurable w μ) (hfin:∀ᵐ x ∂μ,w x≠⊤)
    {C D:ℝ≥0∞} (hC:C≠⊤) (hD:D≠⊤) {S:Set Z}
    (hb:∀ z∈S,weightedSquareLIntegral (μ:=μ) w z.1≤C*graphSquaredBound D z)
    {z:Z} (hz:z∈closure S) :
    weightedSquareLIntegral (μ:=μ) w z.1≤C*graphSquaredBound D z := by
  obtain ⟨u,hu,huz⟩ := mem_closure_iff_seq_limit.mp hz
  exact weightedSquareLp_fatou_bound w hw hfin (fun n=>(u n).1) z.1
    (continuous_fst.continuousAt.tendsto.comp huz) _ _
    ((ENNReal.continuous_const_mul hC).continuousAt.tendsto.comp
      ((graphSquaredBound_continuous hD).continuousAt.tendsto.comp huz))
    (fun n=>hb (u n) (hu n))

#print axioms graphSquaredBound_finite
#print axioms graphSquaredBound_continuous
#print axioms weighted_graph_closure_bound
end GarrigueFull
