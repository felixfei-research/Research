import IwaniecActualJointContinuousApprox
set_option maxHeartbeats 2500000
noncomputable section
open MeasureTheory Filter Set Metric Topology
open scoped ENNReal SchwartzMap
namespace IwaniecMartin
variable {V E:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem actual_common_support_eLpNorm_error (f g:V→E) (R δ:ℝ) (hδ:0≤δ)
    (herr:∀ x,‖f x-g x‖≤δ) (hout:∀ x∉closedBall (0:V) R,f x=0 ∧ g x=0)
    (p:ℝ≥0∞) (hp0:p≠0) (hpt:p≠⊤) :
    eLpNorm (f-g) p volume≤ENNReal.ofReal δ*(volume (closedBall (0:V) R))^(1/p.toReal) := by
  calc
    _≤eLpNorm ((closedBall (0:V) R).indicator (fun _=>δ)) p volume := by
      apply eLpNorm_mono_real
      intro x
      by_cases hx:x∈closedBall (0:V) R
      · rw [indicator_of_mem hx]; exact herr x
      · rw [indicator_of_notMem hx]
        obtain ⟨hf,hg⟩:=hout x hx
        simp [hf,hg]
    _=_ := by
      rw [eLpNorm_indicator_const isClosed_closedBall.measurableSet hp0 hpt]
      simp only [enorm_eq_nnnorm,Real.nnnorm_of_nonneg hδ,ENNReal.ofReal_eq_coe_nnreal hδ]

theorem actual_compact_joint_smooth_approx (f:V→E) (hf:Continuous f) (hK:HasCompactSupport f)
    (p q:ℝ≥0∞) (hp0:p≠0) (hpt:p≠⊤) (hq0:q≠0) (hqt:q≠⊤) (ε:ℝ) (hε:0<ε) :
    ∃ g:𝓢(V,E), HasCompactSupport g ∧ eLpNorm (f-(g:V→E)) p volume≤ENNReal.ofReal ε ∧
      eLpNorm (f-(g:V→E)) q volume≤ENNReal.ofReal ε := by
  obtain ⟨R,hR,h⟩:=actual_compact_smooth_uniform_approx f hf hK
  let K:=closedBall (0:V) R
  let A:=(volume K)^(1/p.toReal)
  let B:=(volume K)^(1/q.toReal)
  have hA:A≠⊤:=ENNReal.rpow_ne_top_of_nonneg (by positivity) (isCompact_closedBall _ _).measure_lt_top.ne
  have hB:B≠⊤:=ENNReal.rpow_ne_top_of_nonneg (by positivity) (isCompact_closedBall _ _).measure_lt_top.ne
  let δ:=ε/(A.toReal+B.toReal+1)
  have hδ:0<δ:=div_pos hε (by positivity)
  obtain ⟨s,hs,hsk,herr,hout⟩:=h δ hδ
  let g:𝓢(V,E):=hsk.toSchwartzMap hs
  refine ⟨g,hsk,?_,?_⟩
  · change eLpNorm (f-s) p volume≤_
    apply (actual_common_support_eLpNorm_error f s R δ hδ.le herr hout p hp0 hpt).trans
    change ENNReal.ofReal δ*A≤_
    rw [←ENNReal.ofReal_toReal hA,←ENNReal.ofReal_mul hδ.le]
    apply ENNReal.ofReal_le_ofReal
    dsimp [δ]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [ENNReal.toReal_nonneg (a:=A),ENNReal.toReal_nonneg (a:=B)]
  · change eLpNorm (f-s) q volume≤_
    apply (actual_common_support_eLpNorm_error f s R δ hδ.le herr hout q hq0 hqt).trans
    change ENNReal.ofReal δ*B≤_
    rw [←ENNReal.ofReal_toReal hB,←ENNReal.ofReal_mul hδ.le]
    apply ENNReal.ofReal_le_ofReal
    dsimp [δ]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [ENNReal.toReal_nonneg (a:=A),ENNReal.toReal_nonneg (a:=B)]

#print axioms IwaniecMartin.actual_common_support_eLpNorm_error
#print axioms IwaniecMartin.actual_compact_joint_smooth_approx
end IwaniecMartin
