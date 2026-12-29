import ASEPActualPalmMarkedTaggedKVVectorCrossBracket
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

def actualPalmVectorLargeJumpSquareSum (M N:NNReal→ℝ) (T:NNReal) (δ:ℝ):ℝ≥0∞:=
  ∑'t:NNReal,if 0<t∧t≤T∧δ < Real.sqrt ((actualPalmRealJump M t)^2+(actualPalmRealJump N t)^2) then
      ENNReal.ofReal ((actualPalmRealJump M t)^2+(actualPalmRealJump N t)^2) else 0

theorem actualPalmVectorLargeJumpSquareBound (M N:NNReal→ℝ) (T:NNReal) (δ:ℝ) (hδ:0<δ):
    actualPalmVectorLargeJumpSquareSum M N T δ≤2*actualPalmLargeJumpSquareSum M T (δ/2)+2*actualPalmLargeJumpSquareSum N T (δ/2):=by
  unfold actualPalmVectorLargeJumpSquareSum actualPalmLargeJumpSquareSum
  rw [←ENNReal.tsum_mul_left,←ENNReal.tsum_mul_left,←ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro t
  split_ifs with h hM hN hN hM hN hN
  all_goals try { simp }
  · rw [show (2:ENNReal)=ENNReal.ofReal 2 by norm_num,←ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),
      ←ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),←ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (actualPalmRealJump M t),sq_nonneg (actualPalmRealJump N t)])
  · have hy:|actualPalmRealJump N t|≤δ/2:=le_of_not_gt fun h'=>hN ⟨h.1,h.2.1,h'⟩
    have hx:δ/2< |actualPalmRealJump M t| :=hM.2.2
    have hsq:|actualPalmRealJump N t|^2≤|actualPalmRealJump M t|^2:=
      (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr (hy.trans hx.le)
    simp only [sq_abs] at hsq
    rw [show (2:ENNReal)=ENNReal.ofReal 2 by norm_num,←ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ))]
    simp only [mul_zero,add_zero,zero_add]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · have hx:|actualPalmRealJump M t|≤δ/2:=le_of_not_gt fun h'=>hM ⟨h.1,h.2.1,h'⟩
    have hy:δ/2< |actualPalmRealJump N t| :=hN.2.2
    have hsq:|actualPalmRealJump M t|^2≤|actualPalmRealJump N t|^2:=
      (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr (hx.trans hy.le)
    simp only [sq_abs] at hsq
    rw [show (2:ENNReal)=ENNReal.ofReal 2 by norm_num,←ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ))]
    simp only [mul_zero,add_zero,zero_add]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · exfalso
    have hx:|actualPalmRealJump M t|≤δ/2:=le_of_not_gt fun h'=>hM ⟨h.1,h.2.1,h'⟩
    have hy:|actualPalmRealJump N t|≤δ/2:=le_of_not_gt fun h'=>hN ⟨h.1,h.2.1,h'⟩
    have h1:= (sq_le_sq₀ (abs_nonneg _) (by positivity:0≤δ/2)).mpr hx
    have h2:= (sq_le_sq₀ (abs_nonneg _) (by positivity:0≤δ/2)).mpr hy
    simp only [sq_abs] at h1 h2
    have H:Real.sqrt ((actualPalmRealJump M t)^2+(actualPalmRealJump N t)^2)≤δ:=by
      rw [←Real.sqrt_sq hδ.le]
      apply Real.sqrt_le_sqrt
      nlinarith
    exact (not_lt_of_ge H) h.2.2

theorem actualPalmMarkedVectorLindeberg (μ:Measure ActualPalmMarkedRealTimePath)
    (X Y:NNReal→ActualPalmMarkedRealTimePath→ℝ)
    (hX:∀ε η:ℝ,0<ε→0<η→∃T₀:NNReal,0<T₀∧∀T≥T₀,
        ∃H:ActualPalmMarkedRealTimePath→ℝ≥0∞,Measurable H∧
          (∀ᵐa∂μ,ENNReal.ofReal ((T:ℝ)⁻¹)*actualPalmLargeJumpSquareSum (fun t=>X t a) T (ε*Real.sqrt T)≤H a)∧
          (∫⁻a,H a ∂μ)≤ENNReal.ofReal η)
    (hY:∀ε η:ℝ,0<ε→0<η→∃T₀:NNReal,0<T₀∧∀T≥T₀,
        ∃H:ActualPalmMarkedRealTimePath→ℝ≥0∞,Measurable H∧
          (∀ᵐa∂μ,ENNReal.ofReal ((T:ℝ)⁻¹)*actualPalmLargeJumpSquareSum (fun t=>Y t a) T (ε*Real.sqrt T)≤H a)∧
          (∫⁻a,H a ∂μ)≤ENNReal.ofReal η):
    ∀ε η:ℝ,0<ε→0<η→∃T₀:NNReal,0<T₀∧∀T≥T₀,
      ∃H:ActualPalmMarkedRealTimePath→ℝ≥0∞,Measurable H∧
      (∀ᵐa∂μ,ENNReal.ofReal ((T:ℝ)⁻¹)*actualPalmVectorLargeJumpSquareSum (fun t=>X t a) (fun t=>Y t a) T (ε*Real.sqrt T)≤H a)∧
      (∫⁻a,H a ∂μ)≤ENNReal.ofReal η:=by
  intro ε η hε hη
  obtain ⟨a,ha,hA⟩:=hX (ε/2) (η/4) (by positivity) (by positivity)
  obtain ⟨b,hb,hB⟩:=hY (ε/2) (η/4) (by positivity) (by positivity)
  refine ⟨max a b,ha.trans_le (le_max_left _ _),?_⟩
  intro T hT
  obtain ⟨P,hP,hPA,hPI⟩:=hA T ((le_max_left _ _).trans hT)
  obtain ⟨Q,hQ,hQA,hQI⟩:=hB T ((le_max_right _ _).trans hT)
  refine ⟨fun x=>2*P x+2*Q x,(measurable_const.mul hP).add (measurable_const.mul hQ),?_,?_⟩
  · filter_upwards [hPA,hQA] with x hp hq
    have ht:0<(T:ℝ):=by exact_mod_cast ha.trans_le ((le_max_left _ _).trans hT)
    have HD:=actualPalmVectorLargeJumpSquareBound (fun t=>X t x) (fun t=>Y t x) T (ε*Real.sqrt T) (by positivity)
    rw [show ε*Real.sqrt (T:ℝ)/2=ε/2*Real.sqrt (T:ℝ) by ring] at HD
    apply (mul_le_mul_left' HD _).trans
    rw [mul_add,←mul_assoc,←mul_assoc,mul_comm (ENNReal.ofReal ((T:ℝ)⁻¹)) 2]
    exact add_le_add (by simpa only [mul_assoc] using mul_le_mul_left' hp 2) (by simpa only [mul_assoc] using mul_le_mul_left' hq 2)
  · rw [lintegral_add_left (measurable_const.mul hP),lintegral_const_mul _ hP,lintegral_const_mul _ hQ]
    apply (add_le_add (mul_le_mul_left' hPI 2) (mul_le_mul_left' hQI 2)).trans
    rw [show (2:ENNReal)=ENNReal.ofReal 2 by norm_num,←ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),←ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)

#print axioms actualPalmVectorLargeJumpSquareSum
#print axioms actualPalmVectorLargeJumpSquareBound
#print axioms actualPalmMarkedVectorLindeberg
end
end ASEPTwoPin
