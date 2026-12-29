import ASEPActualPalmScaledVectorBoundedTestTransfer
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

def actualPalmVectorMaxJumpSquare (M N:NNReal→ℝ) (T:NNReal):ℝ≥0∞:=
  ⨆t:NNReal,if 0<t∧t≤T then ENNReal.ofReal ((actualPalmRealJump M t)^2+(actualPalmRealJump N t)^2) else 0

theorem actualPalmVectorMaxJumpSquareBound (M N:NNReal→ℝ) (T:NNReal) (δ:ℝ) (hδ:0<δ):
    actualPalmVectorMaxJumpSquare M N T≤ENNReal.ofReal (δ^2)+actualPalmVectorLargeJumpSquareSum M N T δ:=by
  unfold actualPalmVectorMaxJumpSquare
  apply iSup_le
  intro t
  split_ifs with ht
  · by_cases h:δ < Real.sqrt ((actualPalmRealJump M t)^2+(actualPalmRealJump N t)^2)
    · have H:=ENNReal.le_tsum (f:=fun s:NNReal=>if 0<s∧s≤T∧δ < Real.sqrt ((actualPalmRealJump M s)^2+(actualPalmRealJump N s)^2)
          then ENNReal.ofReal ((actualPalmRealJump M s)^2+(actualPalmRealJump N s)^2) else 0) t
      rw [if_pos ⟨ht.1,ht.2,h⟩] at H
      exact H.trans (le_add_left le_rfl)
    · have hs:Real.sqrt ((actualPalmRealJump M t)^2+(actualPalmRealJump N t)^2)≤δ:=le_of_not_gt h
      have hx:(actualPalmRealJump M t)^2+(actualPalmRealJump N t)^2≤δ^2:=by
        have H1:=Real.sq_sqrt (show 0≤(actualPalmRealJump M t)^2+(actualPalmRealJump N t)^2 by positivity)
        have H2:0≤Real.sqrt ((actualPalmRealJump M t)^2+(actualPalmRealJump N t)^2):=Real.sqrt_nonneg _
        nlinarith only [hs,H1,H2,hδ,mul_self_le_mul_self H2 hs]
      exact (ENNReal.ofReal_le_ofReal hx).trans (le_add_right le_rfl)
  · exact zero_le _

theorem actualPalmMarkedVectorMaxJumpMajorant (μ:Measure ActualPalmMarkedRealTimePath) [IsProbabilityMeasure μ]
    (X Y:NNReal→ActualPalmMarkedRealTimePath→ℝ)
    (hXY:∀ε η:ℝ,0<ε→0<η→∃T₀:NNReal,0<T₀∧∀T≥T₀,
        ∃H:ActualPalmMarkedRealTimePath→ℝ≥0∞,Measurable H∧
          (∀ᵐa∂μ,ENNReal.ofReal ((T:ℝ)⁻¹)*actualPalmVectorLargeJumpSquareSum (fun t=>X t a) (fun t=>Y t a) T (ε*Real.sqrt T)≤H a)∧
          (∫⁻a,H a ∂μ)≤ENNReal.ofReal η):
    ∀η:ℝ,0<η→∃T₀:NNReal,0<T₀∧∀T≥T₀,
      ∃H:ActualPalmMarkedRealTimePath→ℝ≥0∞,Measurable H∧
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
#print axioms actualPalmVectorMaxJumpSquare
#print axioms actualPalmVectorMaxJumpSquareBound
#print axioms actualPalmMarkedVectorMaxJumpMajorant
end
end ASEPTwoPin
