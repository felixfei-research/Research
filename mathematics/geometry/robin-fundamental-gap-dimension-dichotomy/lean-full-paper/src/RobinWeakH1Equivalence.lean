import RobinWeakH1Lift

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace RobinFull
set_option maxHeartbeats 2000000
variable {dim : ℕ}

theorem weak_H1_lift (K : Region dim)
    (f : Point dim → ℝ) (g : Fin dim → Point dim → ℝ)
    (hf : MemLp f 2 (BulkMeasure K.carrier))
    (hg : ∀ i, MemLp (g i) 2 (BulkMeasure K.carrier))
    (hw : ∀ i, RobinWeakPartial dim K.carrier f (g i) i) :
    graphTuple K (hf.toLp f) (fun i => (hg i).toLp (g i)) ∈ H1 K := by
  obtain ⟨c,hc⟩ := K.nonempty
  have hF := dilation_allL2_strong K hc (hf.toLp f)
  have hG (i : Fin dim) := dilation_allL2_strong K hc ((hg i).toLp (g i))
  have hG' (i : Fin dim) := SharpSteklov.steklov_scale_tendsto.smul (hG i)
  simp only [one_smul] at hG'
  apply (Submodule.isClosed_topologicalClosure (smoothCore K)).mem_of_tendsto (graphTuple_tendsto K hF hG')
  exact Eventually.of_forall fun n => weak_dilated_lift K hc (SharpSteklov.steklov_scale_pos n)
    (SharpSteklov.steklov_scale_lt_one n) f g hf hg hw

theorem actual_H1_equivalence (K : Region dim)
    (f : Point dim → ℝ) (g : Fin dim → Point dim → ℝ)
    (hf : MemLp f 2 (BulkMeasure K.carrier))
    (hg : ∀ i, MemLp (g i) 2 (BulkMeasure K.carrier)) :
    graphTuple K (hf.toLp f) (fun i => (hg i).toLp (g i)) ∈ H1 K ↔
      ∀ i, RobinWeakPartial dim K.carrier f (g i) i := by
  constructor
  · intro h i φ hφ hC hD
    let v : H1 K := ⟨graphTuple K (hf.toLp f) (fun i => (hg i).toLp (g i)),h⟩
    have H := graph_weak K v i φ hφ hC hD
    change bulkPair K φ hφ.continuous ((hg i).toLp (g i)) =
       -bulkPair K (bulkPartial i φ) (partial_continuous hφ i) (hf.toLp f) at H
    rw [bulk_pair_actual,bulk_pair_actual] at H
    simpa only [mul_comm (φ _) (g i _),mul_comm (bulkPartial i φ _) (f _)] using H
  · exact weak_H1_lift K f g hf hg

#print axioms weak_H1_lift
#print axioms actual_H1_equivalence
end RobinFull
