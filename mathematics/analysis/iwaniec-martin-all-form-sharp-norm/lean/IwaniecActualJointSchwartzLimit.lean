import IwaniecActualJointSchwartzApprox
set_option maxHeartbeats 2200000
noncomputable section
open MeasureTheory Filter Set Metric Topology
open scoped ENNReal SchwartzMap
namespace IwaniecMartin
variable {V E:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem actual_joint_Schwartz_limit (f:V→E) (p q:ℝ≥0∞) [Fact (1≤p)] [Fact (1≤q)]
    (hpt:p≠⊤) (hqt:q≠⊤) (hf:MemLp f p volume) (hfq:MemLp f q volume) :
    ∃ g:ℕ→𝓢(V,E), (∀ j,HasCompactSupport (g j)) ∧
      Tendsto (fun j=>(g j).toLp p volume) atTop (𝓝 (hf.toLp f)) ∧
      Tendsto (fun j=>(g j).toLp q volume) atTop (𝓝 (hfq.toLp f)) := by
  have hex (j:ℕ) := actual_joint_Schwartz_approx f p q Fact.out hpt Fact.out hqt hf hfq
    (1/((j:ℝ)+1)) (by positivity)
  choose g hg hgp hgq using hex
  have hε := ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  rw [ENNReal.ofReal_zero] at hε
  refine ⟨g,hg,?_,?_⟩
  · apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun j=>(g j:V→E)) (fun j=>(g j).memLp p volume) f hf).mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε (fun _=>zero_le _)
    intro j
    change eLpNorm ((g j:V→E)-f) p volume≤_
    rw [←eLpNorm_neg,neg_sub]
    exact hgp j
  · apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun j=>(g j:V→E)) (fun j=>(g j).memLp q volume) f hfq).mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε (fun _=>zero_le _)
    intro j
    change eLpNorm ((g j:V→E)-f) q volume≤_
    rw [←eLpNorm_neg,neg_sub]
    exact hgq j

#print axioms IwaniecMartin.actual_joint_Schwartz_limit
end IwaniecMartin
