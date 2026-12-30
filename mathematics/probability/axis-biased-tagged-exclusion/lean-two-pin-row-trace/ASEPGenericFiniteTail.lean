import ASEPGenericFiniteLinearGaussian
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000
theorem asepGenericFiniteTailMeasurable {I:Type*} [Fintype I] (R:ℝ):MeasurableSet {x:I→ℝ|∃i:I,R < |x i|}:=by
  rw [show {x:I→ℝ|∃i:I,R < |x i|}=(⋃i:I,{x:I→ℝ|R < |x i|}) by ext x;simp]
  apply MeasurableSet.iUnion
  intro i
  exact measurableSet_lt measurable_const (continuous_abs.comp (continuous_apply i)).measurable
theorem asepGenericFiniteTailDecay {I:Type*} [Fintype I] (ν:Measure (I→ℝ)) [IsProbabilityMeasure ν]:
    Tendsto (fun n:ℕ=>ν.real {x|∃i:I,(n:ℝ) < |x i|}) atTop (𝓝 0):=by
  let S:=fun n:ℕ=>{x:I→ℝ|∃i:I,(n:ℝ) < |x i|}
  have hs:∀n,NullMeasurableSet (S n) ν:=fun n=>(asepGenericFiniteTailMeasurable (I:=I) n).nullMeasurableSet
  have hm:Antitone S:=by intro a b hab x hx;obtain ⟨i,hi⟩:=hx;exact ⟨i,lt_of_le_of_lt (by exact_mod_cast hab) hi⟩
  have hE:(⋂n:ℕ,S n)=∅:=by
    ext x
    simp only [Set.mem_iInter,Set.mem_empty_iff_false,iff_false]
    intro hx
    obtain ⟨n,hn⟩:=exists_nat_ge (∑i:I,|x i|)
    obtain ⟨i,hi⟩:=hx n
    have H:|x i|≤∑j:I,|x j|:=Finset.single_le_sum (fun j _=>abs_nonneg (x j)) (Finset.mem_univ i)
    exact (not_lt_of_ge (H.trans hn)) hi
  have H:=tendsto_measure_iInter_atTop hs hm (show ∃n,ν (S n)≠⊤ from ⟨0,measure_ne_top _ _⟩)
  rw [hE,measure_empty] at H
  exact (ENNReal.tendsto_toReal (by simp: (0:ENNReal)≠⊤)).comp H
theorem asepGenericFiniteTailMoment {I:Type*} [Fintype I] (μ:Measure (I→ℝ)) [IsProbabilityMeasure μ]
    (hI:∀i:I,Integrable (fun x:I→ℝ=>(x i)^2) μ) (R:ℝ) (hR:0<R):
    μ.real {x|∃i:I,R < |x i|}≤(∑i:I,∫x,(x i)^2 ∂μ)/R^2:=by
  let S:Set (I→ℝ):={x|∃i:I,R < |x i|}
  have hS:MeasurableSet S:=asepGenericFiniteTailMeasurable R
  have he:∀x,S.indicator (fun _=>R^2) x≤∑i:I,(x i)^2:=by
    intro x
    by_cases hx:x∈S
    · rw [Set.indicator_of_mem hx]
      obtain ⟨i,hi⟩:=hx
      have hh:R^2≤(x i)^2:=by nlinarith [sq_abs (x i),sq_nonneg (|x i|-R),abs_nonneg (x i)]
      exact hh.trans (Finset.single_le_sum (fun j _=>sq_nonneg (x j)) (Finset.mem_univ i))
    · rw [Set.indicator_of_notMem hx];exact Finset.sum_nonneg fun i _=>sq_nonneg (x i)
  have H:=integral_mono ((integrable_const (R^2)).indicator hS) (integrable_finset_sum _ fun i _=>hI i) he
  rw [integral_indicator hS,integral_const,integral_finset_sum _ (fun i _=>hI i)] at H
  simp only [measureReal_def,Measure.restrict_apply_univ,smul_eq_mul] at H
  exact (le_div_iff₀ (sq_pos_of_pos hR)).mpr (by simpa [S] using H)
#print axioms asepGenericFiniteTailMeasurable
#print axioms asepGenericFiniteTailDecay
#print axioms asepGenericFiniteTailMoment
end
end ASEPTwoPin
