import ASEPActualPalmFactorialTaylorDecay
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
open Filter Topology Set ENNReal
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmTaylorEnvelopeScale (m:ℕ) (C r:ℝ) (n:ℕ):
    actualPalmTaylorEnvelope m C n*r^n=actualPalmTaylorEnvelope m (C*r) n:=by
  unfold actualPalmTaylorEnvelope
  rw [mul_pow]
  ring

theorem actualPalmTaylorSeriesSummable (m:ℕ) (C K y:ℝ) (hC:0≤C) (hK:0≤K) (hy:C*|y|<1)
    (c:ℕ→ℝ) (hc:∀n,|c n|≤K*actualPalmTaylorEnvelope m C n):
    Summable (fun n=>c n*y^n):=by
  apply (actualPalmTaylorEnvelopeSummable m (C*|y|) (mul_nonneg hC (abs_nonneg _)) hy).mul_left K |>.of_norm_bounded
  intro n
  rw [Real.norm_eq_abs,abs_mul,abs_pow]
  calc
    _≤(K*actualPalmTaylorEnvelope m C n)*|y|^n:=mul_le_mul_of_nonneg_right (hc n) (pow_nonneg (abs_nonneg _) _)
    _=_:=by rw [mul_assoc,actualPalmTaylorEnvelopeScale]

theorem actualPalmTaylorSeriesHasSum (m:ℕ) (C K y:ℝ) (hC:0≤C) (hK:0≤K) (hy:C*|y|<1)
    (c:ℕ→ℝ) (hc:∀n,|c n|≤K*actualPalmTaylorEnvelope m C n) (v:ℝ)
    (hTaylor:∀k,|v-∑n∈Finset.range k,c n*y^n|≤K*actualPalmTaylorEnvelope m (C*|y|) k):
    HasSum (fun n=>c n*y^n) v:=by
  have hs:=actualPalmTaylorSeriesSummable m C K y hC hK hy c hc
  have ht:Tendsto (fun k:ℕ=>∑n∈Finset.range k,c n*y^n) atTop (𝓝 v):=by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero (f:=fun k:ℕ=>‖(∑ n∈Finset.range k,c n*y^n)-v‖) (g:=fun k=>K*actualPalmTaylorEnvelope m (C*|y|) k) (fun _=>norm_nonneg _) ?_ ?_
    · intro k
      dsimp only
      rw [Real.norm_eq_abs,abs_sub_comm]
      exact hTaylor k
    · simpa using (actualPalmTaylorEnvelopeDecay m (C*|y|) (mul_nonneg hC (abs_nonneg _)) hy).const_mul K
  have he:=tendsto_nhds_unique hs.hasSum.tendsto_sum_nat ht
  rw [←he]
  exact hs.hasSum

theorem actualPalmScalarTaylorAnalyticAt (m:ℕ) (C K:ℝ) (hC:0≤C) (hK:0≤K)
    (F:ℝ→ℝ) (t:ℝ) (r:NNReal) (hr:0<r) (hCr:C*(r:ℝ)<1)
    (c:ℕ→ℝ) (hc:∀n,|c n|≤K*actualPalmTaylorEnvelope m C n)
    (hTaylor:∀y:ℝ,|y|<(r:ℝ)→∀k,|F (t+y)-∑n∈Finset.range k,c n*y^n|≤
      K*actualPalmTaylorEnvelope m (C*|y|) k):
    AnalyticAt ℝ F t:=by
  let p:=FormalMultilinearSeries.ofScalars ℝ c
  have hdec:Tendsto (fun n:ℕ=>‖p n‖*(r:ℝ)^n) atTop (𝓝 0):=by
    apply squeeze_zero (f:=fun n:ℕ=>‖p n‖*(r:ℝ)^n) (g:=fun n=>K*actualPalmTaylorEnvelope m (C*(r:ℝ)) n) (fun n=>mul_nonneg (norm_nonneg _) (pow_nonneg r.coe_nonneg _)) ?_ ?_
    · intro n
      dsimp only
      unfold p
      rw [FormalMultilinearSeries.ofScalars_norm,Real.norm_eq_abs]
      calc
        _≤(K*actualPalmTaylorEnvelope m C n)*(r:ℝ)^n:=mul_le_mul_of_nonneg_right (hc n) (pow_nonneg r.coe_nonneg _)
        _=_:=by rw [mul_assoc,actualPalmTaylorEnvelopeScale]
    · simpa using (actualPalmTaylorEnvelopeDecay m (C*(r:ℝ)) (mul_nonneg hC r.coe_nonneg) hCr).const_mul K
  have hp:HasFPowerSeriesOnBall F p t r:=by
    refine ⟨FormalMultilinearSeries.le_radius_of_tendsto p hdec,ENNReal.coe_pos.mpr hr,?_⟩
    intro y hy
    have hy':|y|<(r:ℝ):=by
      rw [EMetric.mem_ball,edist_dist,Real.dist_eq,sub_zero] at hy
      have he:ENNReal.ofReal (r:ℝ)=(r:ℝ≥0∞):=by simp
      rw [←he,ENNReal.ofReal_lt_ofReal_iff (by exact_mod_cast hr)] at hy
      exact hy
    have hCy:C*|y|<1:=(mul_le_mul_of_nonneg_left hy'.le hC).trans_lt hCr
    unfold p
    simp_rw [FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul]
    exact actualPalmTaylorSeriesHasSum m C K y hC hK hCy c hc _ (hTaylor y hy')
  exact hp.analyticAt

#print axioms actualPalmTaylorSeriesHasSum
#print axioms actualPalmScalarTaylorAnalyticAt
end
end ASEPTwoPin
