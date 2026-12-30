import ASEP1DHeightBlockAverageEstimates
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
namespace ASEP1D
noncomputable section
theorem heightTwoProcess_maximal {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) (ρ:ℝ) (hρ:0≤ρ)
    (f g:Ω→NNReal→ℝ) (T:NNReal) (ε A B:ℝ) (hε:0<ε) (hA:0≤A) (hB:0≤B)
    (hf:ENNReal.ofReal ρ*μ {a|∃t:NNReal,t≤T∧ε/2 < |f a t|}≤ENNReal.ofReal A)
    (hg:ENNReal.ofReal ρ*μ {a|∃t:NNReal,t≤T∧ε/2 < |g a t|}≤ENNReal.ofReal B):
    ENNReal.ofReal ρ*μ {a|∃t:NNReal,t≤T∧ε < |f a t+g a t|}≤ENNReal.ofReal (A+B):=by
  let U:={a|∃t:NNReal,t≤T∧ε/2 < |f a t|}
  let V:={a|∃t:NNReal,t≤T∧ε/2 < |g a t|}
  have hsub:{a|∃t:NNReal,t≤T∧ε < |f a t+g a t|}⊆U∪V:=by
    intro a ha
    obtain ⟨t,ht,ha⟩:=ha
    by_cases h:ε/2 < |f a t|
    · exact Or.inl ⟨t,ht,h⟩
    · apply Or.inr
      exact ⟨t,ht,by linarith [abs_add_le (f a t) (g a t)]⟩
  calc
    _ ≤ ENNReal.ofReal ρ*μ (U∪V):=mul_le_mul_left' (measure_mono hsub) _
    _ ≤ ENNReal.ofReal ρ*(μ U+μ V):=mul_le_mul_left' (measure_union_le _ _) _
    _ = ENNReal.ofReal ρ*μ U+ENNReal.ofReal ρ*μ V:=by rw [mul_add]
    _ ≤ ENNReal.ofReal A+ENNReal.ofReal B:=add_le_add hf hg
    _ = _:=by rw [ENNReal.ofReal_add hA hB]
#print axioms heightTwoProcess_maximal
end
end ASEP1D
