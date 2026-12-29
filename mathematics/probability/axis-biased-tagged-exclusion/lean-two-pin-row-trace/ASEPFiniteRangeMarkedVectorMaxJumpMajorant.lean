import ASEPActualPalmMarkedVectorMaxJumpMajorant
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem asepFiniteRangeMarkedVectorMaxJumpMajorant {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (X Y:NNReal→Ω→ℝ)
    (hXY:∀ε η:ℝ,0<ε→0<η→∃T₀:NNReal,0<T₀∧∀T≥T₀,
        ∃H:Ω→ℝ≥0∞,Measurable H∧
          (∀ᵐa∂μ,ENNReal.ofReal ((T:ℝ)⁻¹)*actualPalmVectorLargeJumpSquareSum (fun t=>X t a) (fun t=>Y t a) T (ε*Real.sqrt T)≤H a)∧
          (∫⁻a,H a ∂μ)≤ENNReal.ofReal η):
    ∀η:ℝ,0<η→∃T₀:NNReal,0<T₀∧∀T≥T₀,
      ∃H:Ω→ℝ≥0∞,Measurable H∧
        (∀ᵐa∂μ,ENNReal.ofReal ((T:ℝ)⁻¹)*actualPalmVectorMaxJumpSquare (fun t=>X t a) (fun t=>Y t a) T≤H a)∧
        (∫⁻a,H a ∂μ)≤ENNReal.ofReal η:=by
  intro η hη
  let ε:=Real.sqrt (η/2)
  have he:0<ε:=Real.sqrt_pos.2 (by positivity)
  obtain ⟨T₀,hT₀,h0⟩:=hXY ε (η/2) he (by positivity)
  refine ⟨T₀,hT₀,?_⟩
  intro T hT
  obtain ⟨H,hH,HA,HI⟩:=h0 T hT
  refine ⟨fun a=>ENNReal.ofReal (η/2)+H a,measurable_const.add hH,?_,?_⟩
  · filter_upwards [HA] with a ha
    have ht:0<(T:ℝ):=by exact_mod_cast hT₀.trans_le hT
    have H0:=actualPalmVectorMaxJumpSquareBound (fun t=>X t a) (fun t=>Y t a) T (ε*Real.sqrt T) (by positivity)
    apply (mul_le_mul_left' H0 _).trans
    rw [mul_add,←ENNReal.ofReal_mul (by positivity),show ((T:ℝ)⁻¹*(ε*Real.sqrt T)^2)=η/2 by
      rw [mul_pow,Real.sq_sqrt ht.le,show ε^2=η/2 by exact Real.sq_sqrt (by positivity)]
      field_simp]
    exact add_le_add_left ha _
  · rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
    apply (add_le_add_left HI _).trans
    rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
#print axioms asepFiniteRangeMarkedVectorMaxJumpMajorant
end
end ASEPTwoPin
