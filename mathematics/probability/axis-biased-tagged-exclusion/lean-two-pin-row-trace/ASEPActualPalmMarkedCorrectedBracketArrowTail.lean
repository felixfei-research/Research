import ASEPActualPalmMarkedCorrectedBracketMaximalDifference
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 6000000

theorem actualPalmMarkedArrowYoungTail {E:Type*} [NormedAddCommGroup E] (A u:E) (F:ℕ→E)
    (hF:Tendsto F atTop (𝓝 u)) (ε:ℝ) (hε:0<ε):
    ∃e:ℝ,0<e∧∃N:ℕ,∀m≥N,∀n≥N,
      e*(‖A+F m‖^2+‖A+F n‖^2)+e⁻¹*‖F m-F n‖^2<ε:=by
  let R:=‖A+u‖^2+1
  have hR:0<R:=by unfold R;positivity
  let e:=ε/(4*R)
  have he:0<e:=div_pos hε (by positivity)
  have hN:Tendsto (fun n=>‖A+F n‖^2) atTop (𝓝 (‖A+u‖^2)):=(tendsto_const_nhds.add hF).norm.pow 2
  obtain ⟨N,HN⟩:=eventually_atTop.mp (hN.eventually (eventually_lt_nhds (show ‖A+u‖^2<R by unfold R;linarith)))
  obtain ⟨M,HM⟩:=Metric.cauchySeq_iff.mp hF.cauchySeq (Real.sqrt (ε*e/2)) (Real.sqrt_pos.2 (by positivity))
  refine ⟨e,he,max N M,fun m hm n hn=>?_⟩
  have h1:=HN m (by omega);have h2:=HN n (by omega)
  have h3:=HM m (by omega) n (by omega)
  rw [dist_eq_norm] at h3
  have hs:Real.sqrt (ε*e/2)^2=ε*e/2:=Real.sq_sqrt (by positivity)
  have h4:‖F m-F n‖^2<ε*e/2:=by nlinarith [norm_nonneg (F m-F n),Real.sqrt_nonneg (ε*e/2)]
  have h5:e⁻¹*‖F m-F n‖^2<ε/2:=by
    rw [inv_mul_lt_iff₀ he]
    nlinarith
  have h6:e*(‖A+F m‖^2+‖A+F n‖^2)<ε/2:=by
    have hE:e*(4*R)=ε:=div_mul_cancel₀ _ (by positivity)
    have hS:=mul_lt_mul_of_pos_left (add_lt_add h1 h2) he
    nlinarith
  linarith

#print axioms actualPalmMarkedArrowYoungTail
end
end ASEPTwoPin
