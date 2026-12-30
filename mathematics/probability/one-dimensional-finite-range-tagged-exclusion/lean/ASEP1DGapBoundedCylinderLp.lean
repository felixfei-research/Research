import ASEP1DGapSetApproximationFull
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
def gapBoundedCylinderLp (μ:Measure (ℤ→ℕ)):Submodule ℝ (Lp ℝ 1 μ) where
  carrier:={u|∃F:(ℤ→ℕ)→ℝ,∃V:Finset ℤ,∃C:ℝ,Measurable F∧gapCylinderSupport V F∧(∀g,|F g|≤C)∧(u:_->ℝ)=ᵐ[μ]F}
  zero_mem':=⟨fun _=>0,∅,0,measurable_const,fun _ _ _=>rfl,fun _=>by simp,Lp.coeFn_zero _ _ _⟩
  add_mem':=by
    rintro u v ⟨F,V,C,hF,hV,hC,hU⟩ ⟨G,W,D,hG,hW,hD,hVV⟩
    refine ⟨F+G,V∪W,C+D,hF.add hG,?_,?_,?_⟩
    · intro g h E
      change F g+G g=F h+G h
      rw [hV g h (fun i hi=>E i (Finset.mem_union_left _ hi)),hW g h (fun i hi=>E i (Finset.mem_union_right _ hi))]
    · intro g
      exact (abs_add_le _ _).trans (add_le_add (hC g) (hD g))
    · exact (Lp.coeFn_add u v).trans (hU.add hVV)
  smul_mem':=by
    rintro c u ⟨F,V,C,hF,hV,hC,hU⟩
    refine ⟨c•F,V,|c| *C,measurable_const.mul hF,?_,?_,?_⟩
    · intro g h E
      change c*F g=c*F h
      rw [hV g h E]
    · intro g
      change |c*F g|≤_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hC g) (abs_nonneg _)
    · exact (Lp.coeFn_smul c u).trans (hU.const_smul c)
theorem gapFiniteEvent_indicatorMem (μ:Measure (ℤ→ℕ)) [IsFiniteMeasure μ] (A:Set (ℤ→ℕ)) (hA:MeasurableSet A) (hF:finiteCoordEvent A) (c:ℝ):
    indicatorConstLp (μ:=μ) 1 hA (measure_ne_top _ _) c∈gapBoundedCylinderLp μ:=by
  obtain ⟨V,hV⟩:=hF
  refine ⟨A.indicator (fun _=>c),V,|c|,measurable_const.indicator hA,?_,?_,indicatorConstLp_coeFn⟩
  · intro g h E
    by_cases hg:g∈A
    · rw [Set.indicator_of_mem hg,Set.indicator_of_mem ((hV g h E).mp hg)]
    · rw [Set.indicator_of_notMem hg,Set.indicator_of_notMem (fun hh=>hg ((hV g h E).mpr hh))]
  · intro g
    by_cases hg:g∈A <;> simp [Set.indicator_of_mem,Set.indicator_of_notMem,hg]
theorem gapIndicator_distance (μ:Measure (ℤ→ℕ)) [IsFiniteMeasure μ] (A B:Set (ℤ→ℕ)) (hA:MeasurableSet A) (hB:MeasurableSet B) (c:ℝ):
    dist (indicatorConstLp (μ:=μ) 1 hA (measure_ne_top _ _) c) (indicatorConstLp (μ:=μ) 1 hB (measure_ne_top _ _) c)=|c| *μ.real (symmDiff A B):=by
  rw [LpOne_dist_integral]
  have E:∀g:ℤ→ℕ,|A.indicator (fun _=>c) g-B.indicator (fun _=>c) g|=(symmDiff A B).indicator (fun _=>|c|) g:=by
    intro g
    by_cases ha:g∈A <;> by_cases hb:g∈B <;> simp [Set.indicator_of_mem,Set.indicator_of_notMem,ha,hb,symmDiff_def]
  have he:(∫g,|indicatorConstLp (μ:=μ) 1 hA (measure_ne_top _ _) c g-indicatorConstLp (μ:=μ) 1 hB (measure_ne_top _ _) c g|∂μ)=∫g,(symmDiff A B).indicator (fun _=>|c|) g∂μ:=by
    apply integral_congr_ae
    filter_upwards [indicatorConstLp_coeFn (p:=1) (μ:=μ) (hs:=hA) (hμs:=measure_ne_top _ _) (c:=c),indicatorConstLp_coeFn (p:=1) (μ:=μ) (hs:=hB) (hμs:=measure_ne_top _ _) (c:=c)] with g h1 h2
    rw [h1,h2,E]
  have hS:MeasurableSet (symmDiff A B):=(hA.diff hB).union (hB.diff hA)
  rw [he,integral_indicator hS,setIntegral_const,smul_eq_mul,mul_comm]
#print axioms gapFiniteEvent_indicatorMem
#print axioms gapIndicator_distance
end
end ASEP1D
