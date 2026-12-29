import ASEPActualPalmBoundedTestTransfer
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

def actualPalmScaledVectorPath {Ω:Type*} (X Y:NNReal→Ω→ℝ) (T:NNReal) (a:Ω):NNReal→ℝ×ℝ:=
  fun s=>((Real.sqrt (T:ℝ))⁻¹*X (T*s) a,(Real.sqrt (T:ℝ))⁻¹*Y (T*s) a)

theorem actualPalmScaledVectorBoundedTestTransfer {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (X Y P Q:NNReal→Ω→ℝ)
    (h:∀ε:ℝ,0<ε→Tendsto (fun T:NNReal=>μ {a|∃t:NNReal,t≤T∧ε*Real.sqrt (T:ℝ) <
      max |P t a-X t a| |Q t a-Y t a|}) atTop (𝓝 0))
    (F:(NNReal→ℝ×ℝ)→ℝ) (C:ℝ) (hC:0≤C) (hF:∀f,|F f|≤C)
    (hl:∀f g:NNReal→ℝ×ℝ,∀ε:ℝ,0<ε→
      (∀s≤1,max |(f s).1-(g s).1| |(f s).2-(g s).2|≤ε)→|F f-F g|≤ε)
    (hf:∀T,Measurable (fun a=>F (actualPalmScaledVectorPath P Q T a)))
    (hg:∀T,Measurable (fun a=>F (actualPalmScaledVectorPath X Y T a))):
    Tendsto (fun T:NNReal=>(∫a,F (actualPalmScaledVectorPath P Q T a) ∂μ)-
      (∫a,F (actualPalmScaledVectorPath X Y T a) ∂μ)) atTop (𝓝 0):=by
  apply actualPalmBoundedTestTransfer μ _ _ C hC hf hg (fun T a=>⟨hF _,hF _⟩)
  intro ε hε
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ζ hζ
  filter_upwards [ENNReal.tendsto_nhds_zero.mp (h ε hε) ζ hζ,eventually_ge_atTop (1:NNReal)] with T hT hpos
  apply le_trans (b:=μ {a|∃t:NNReal,t≤T∧ε*Real.sqrt (T:ℝ) <
      max |P t a-X t a| |Q t a-Y t a|}) _ hT
  apply measure_mono
  intro a ha
  by_contra hb
  have ht:0<(T:ℝ):=by exact_mod_cast zero_lt_one.trans_le hpos
  have hs:0<Real.sqrt (T:ℝ):=Real.sqrt_pos.2 ht
  have H(s:NNReal)(hs1:s≤1):max |P (T*s) a-X (T*s) a| |Q (T*s) a-Y (T*s) a|≤ε*Real.sqrt (T:ℝ):=by
    apply le_of_not_gt
    intro hh
    exact hb ⟨T*s,by simpa using mul_le_mul_left' hs1 T,hh⟩
  have K:=hl (actualPalmScaledVectorPath P Q T a) (actualPalmScaledVectorPath X Y T a) ε hε ?_
  · exact (not_lt_of_ge K) ha
  · intro s hs1
    unfold actualPalmScaledVectorPath
    simp only
    rw [←mul_sub,←mul_sub,abs_mul,abs_mul,abs_of_nonneg (inv_nonneg.mpr hs.le)]
    apply max_le
    · rw [inv_mul_eq_div,div_le_iff₀ hs]
      exact (le_max_left _ _).trans (H s hs1)
    · rw [inv_mul_eq_div,div_le_iff₀ hs]
      exact (le_max_right _ _).trans (H s hs1)
#print axioms actualPalmScaledVectorPath
#print axioms actualPalmScaledVectorBoundedTestTransfer
end
end ASEPTwoPin
