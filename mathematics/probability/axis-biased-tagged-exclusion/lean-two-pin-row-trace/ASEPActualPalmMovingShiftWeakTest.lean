import ASEPActualPalmCompletedPackedWeakEquation
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3500000

theorem actualPalmMovingShiftWeakTest (n:ℕ) (f:ℕ→GlobalCloudL2) (source:GlobalCloudL2)
    (hWeak:∀u:GlobalCloudL2,(∀B,B.card≠n→u B=0)→
      Tendsto (fun j=>inner ℂ (actualPalmTotalShiftLaplacian u) (f j)) atTop
        (𝓝 (-inner ℂ (actualPalmTotalShiftLaplacian u) source)))
    (hUni:ActualPalmUniformTestBound n (fun j u=>inner ℂ (actualPalmTotalShiftLaplacian u) (f j)))
    (u:ℕ→GlobalCloudL2) (hu:∀j B,B.card≠n→u j B=0)
    (v:GlobalCloudL2) (hlim:Tendsto u atTop (𝓝 v)):
    Tendsto (fun j=>inner ℂ (actualPalmTotalShiftLaplacian (u j)) (f j)+
      inner ℂ (actualPalmTotalShiftLaplacian (u j)) source) atTop (𝓝 0):=by
  obtain ⟨C,hC,hU⟩:=hUni
  let S:=actualPalmTotalShiftLaplacian
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let δ:=ε/(6*(C+8*‖source‖+1))
  have hδ:0<δ:=by unfold δ;positivity
  obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp hlim δ hδ
  obtain ⟨M,hM⟩:=Metric.tendsto_atTop.mp (hWeak (u N) (hu N)) (ε/3) (by positivity)
  refine ⟨max N M,fun j hj=>?_⟩
  have hN0:‖u N-v‖<δ:=by simpa [dist_eq_norm] using hN N le_rfl
  have hj0:‖u j-v‖<δ:=by simpa [dist_eq_norm] using hN j ((le_max_left _ _).trans hj)
  have hd:‖u j-u N‖<2*δ:=by
    rw [show u j-u N=(u j-v)-(u N-v) by abel]
    linarith [norm_sub_le (u j-v) (u N-v)]
  have hdiff:∀B,B.card≠n→(u j-u N) B=0:=by
    intro B hB
    rw [lp.coeFn_sub,Pi.sub_apply,hu j _ hB,hu N _ hB,sub_zero]
  have h1:‖inner ℂ (S (u j)) (f j)-inner ℂ (S (u N)) (f j)‖≤C*‖u j-u N‖:=by
    rw [←inner_sub_left,←map_sub]
    exact hU j _ hdiff
  have h2:‖inner ℂ (S (u N)) (f j)+inner ℂ (S (u N)) source‖<ε/3:=by
    simpa [dist_eq_norm,sub_neg_eq_add] using hM j ((le_max_right _ _).trans hj)
  have h3:‖inner ℂ (S (u j)) source-inner ℂ (S (u N)) source‖≤8*‖u j-u N‖*‖source‖:=by
    rw [←inner_sub_left,←map_sub]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (actualPalmTotalShiftLaplacianNorm _) (norm_nonneg _))
  rw [dist_eq_norm,sub_zero]
  have he:inner ℂ (S (u j)) (f j)+inner ℂ (S (u j)) source=
      (inner ℂ (S (u j)) (f j)-inner ℂ (S (u N)) (f j))+
      (inner ℂ (S (u N)) (f j)+inner ℂ (S (u N)) source)+
      (inner ℂ (S (u j)) source-inner ℂ (S (u N)) source):=by ring
  change ‖inner ℂ (S (u j)) (f j)+inner ℂ (S (u j)) source‖<ε
  rw [he]
  apply (norm_add_le _ _).trans_lt
  have hq:0<6*(C+8*‖source‖+1):=by positivity
  have hh:(C+8*‖source‖)*‖u j-u N‖≤(C+8*‖source‖)*(2*δ):=mul_le_mul_of_nonneg_left hd.le (by positivity)
  have hδ':(C+8*‖source‖)*(2*δ)≤ε/3:=by
    unfold δ
    rw [show (C+8*‖source‖)*(2*(ε/(6*(C+8*‖source‖+1))))=(C+8*‖source‖)*2*ε/(6*(C+8*‖source‖+1)) by ring,div_le_iff₀ hq]
    nlinarith
  linarith [norm_add_le (inner ℂ (S (u j)) (f j)-inner ℂ (S (u N)) (f j))
    (inner ℂ (S (u N)) (f j)+inner ℂ (S (u N)) source)]

#print axioms actualPalmMovingShiftWeakTest
end
end ASEPTwoPin
