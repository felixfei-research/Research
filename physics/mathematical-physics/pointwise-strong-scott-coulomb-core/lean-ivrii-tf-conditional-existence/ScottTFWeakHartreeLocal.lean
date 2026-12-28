import ScottTFWeakKinetic

namespace ScottKinetic
noncomputable section
open ScottActual MeasureTheory Set Filter Metric
open scoped ENNReal Topology BigOperators
local notation "X" => Space 3
set_option maxHeartbeats 1400000

theorem tf_bounded_finite_test {g:X→ℝ} (hg:Measurable g)(S:Set X)(hS:MeasurableSet S)
    (hSfin:(volume:Measure X) S≠⊤){C:ℝ}(hC:0≤C)(hB:∀ x,‖g x‖≤C):
    MemLp (S.indicator g) (ENNReal.ofReal (5/2:ℝ)) volume:=by
  apply (memLp_indicator_const (p:=ENNReal.ofReal (5/2:ℝ)) hS C (Or.inr hSfin)).mono'
    (hg.indicator hS).aestronglyMeasurable
  filter_upwards with x
  by_cases hx:x∈S
  · simpa [Set.indicator_of_mem hx] using hB x
  · simp [Set.indicator_of_notMem hx]

/-- On every finite-measure set, pointwise convergence of uniformly
bounded actual screened fields improves to L^{5/2} convergence. -/
theorem tf_screen_local_power_limit {u:ℕ→X→ℝ}{f:X→ℝ}
    (hu:∀ n,TFDensity (u n))(hf:TFDensity f)
    (hpoint:∀ x:X,Tendsto (fun n=>tfScreen (u n) x) atTop (𝓝 (tfScreen f x)))
    {C:ℝ}(hC:0≤C)(hU:∀ n x,‖tfScreen (u n) x‖≤C)(hF:∀ x,‖tfScreen f x‖≤C)
    (S:Set X)(hS:MeasurableSet S)(hSfin:(volume:Measure X) S≠⊤):
    Tendsto (fun n:ℕ=>∫ x,‖S.indicator (fun y=>tfScreen (u n) y-tfScreen f y) x‖^((5:ℝ)/2)) atTop (𝓝 0):=by
  let G:=fun n:ℕ=>S.indicator (fun y=>tfScreen (u n) y-tfScreen f y)
  let B:=S.indicator (fun _=> (2*C)^((5:ℝ)/2))
  have hg:∀ n,Measurable (G n):=fun n=>((tf_screen_measurable (u n) (hu n).meas).sub (tf_screen_measurable f hf.meas)).indicator hS
  have hB:Integrable B:=by
    unfold B
    apply (integrable_indicator_iff hS).mpr
    exact integrableOn_const hSfin
  have hD:∀ n x,‖‖G n x‖^((5:ℝ)/2)‖≤B x:=by
    intro n x
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    by_cases hx:x∈S
    · dsimp [G,B]
      rw [Set.indicator_of_mem hx,Set.indicator_of_mem hx]
      change ‖tfScreen (u n) x-tfScreen f x‖^((5:ℝ)/2)≤(2*C)^((5:ℝ)/2)
      exact Real.rpow_le_rpow (norm_nonneg _) ((norm_sub_le (tfScreen (u n) x) (tfScreen f x)).trans (by linarith only [hU n x,hF x])) (by norm_num)
    · simp [G,B,Set.indicator_of_notMem hx,Real.zero_rpow (by norm_num:(5/2:ℝ)≠0)]
  have hL:∀ᵐ x:X ∂volume,Tendsto (fun n=>‖G n x‖^((5:ℝ)/2)) atTop (𝓝 (0:ℝ)):=by
    filter_upwards with x
    have HH:Tendsto (fun n=>G n x) atTop (𝓝 (0:ℝ)):=by
      by_cases hx:x∈S
      · simp only [G,Set.indicator_of_mem hx]
        simpa using (hpoint x).sub_const (tfScreen f x)
      · simp [G,Set.indicator_of_notMem hx]
    have HN:=HH.norm
    rw [norm_zero] at HN
    have HR:ContinuousAt (fun y:ℝ=>y^((5:ℝ)/2)) 0:=(Real.continuous_rpow_const (by norm_num)).continuousAt
    have HT:=HR.tendsto.comp HN
    rw [Real.zero_rpow (by norm_num)] at HT
    exact HT
  have H:=tendsto_integral_of_dominated_convergence B
    (F:=fun n x=>‖G n x‖^((5:ℝ)/2)) (f:=fun _=>0)
    (fun n=>((hg n).norm.pow_const _).aestronglyMeasurable)
    hB (fun n=>ae_of_all _ (hD n)) hL
  simpa [G] using H

/-- Pairing the local difference with a uniformly L^{5/3}-bounded
sequence tends to zero by actual Holder, with no assumed local
uniform convergence of the Coulomb field. -/
theorem tf_screen_local_difference_pair_limit {u:ℕ→X→ℝ}{f:X→ℝ}
    (hu:∀ n,TFDensity (u n))(hf:TFDensity f)
    (hpoint:∀ x:X,Tendsto (fun n=>tfScreen (u n) x) atTop (𝓝 (tfScreen f x)))
    {C K:ℝ}(hC:0≤C)(hK:0≤K)(hU:∀ n x,‖tfScreen (u n) x‖≤C)(hF:∀ x,‖tfScreen f x‖≤C)
    (hkin:∀ n,tfKineticNorm (u n)≤K)
    (S:Set X)(hS:MeasurableSet S)(hSfin:(volume:Measure X) S≠⊤):
    Tendsto (fun n:ℕ=>∫ x,u n x*S.indicator (fun y=>tfScreen (u n) y-tfScreen f y) x) atTop (𝓝 0):=by
  let G:=fun n:ℕ=>S.indicator (fun y=>tfScreen (u n) y-tfScreen f y)
  have hG:∀ n,MemLp (G n) (ENNReal.ofReal (5/2:ℝ)) volume:=by
    intro n
    apply tf_bounded_finite_test ((tf_screen_measurable (u n) (hu n).meas).sub (tf_screen_measurable f hf.meas)) S hS hSfin
      (show 0≤2*C by positivity)
    intro x
    exact (norm_sub_le _ _).trans (by linarith [hU n x,hF x])
  have hD:=tf_screen_local_power_limit hu hf hpoint hC hU hF S hS hSfin
  have hT:Tendsto (fun n:ℕ=>(∫ x,‖G n x‖^((5:ℝ)/2))^((2:ℝ)/5)) atTop (𝓝 0):=by
    have H:ContinuousAt (fun t:ℝ=>t^((2:ℝ)/5)) 0:=(Real.continuous_rpow_const (by norm_num)).continuousAt
    have HT:=H.tendsto.comp hD
    rw [Real.zero_rpow (by norm_num)] at HT
    exact HT
  have hT':Tendsto (fun n:ℕ=>K*(∫ x,‖G n x‖^((5:ℝ)/2))^((2:ℝ)/5)) atTop (𝓝 0):=by
    simpa using (tendsto_const_nhds (x:=K)).mul hT
  have HH:Tendsto (fun n:ℕ=>‖∫ x,u n x*G n x‖) atTop (𝓝 0):=by
    apply squeeze_zero' (g:=fun n=>K*(∫ x,‖G n x‖^((5:ℝ)/2))^((2:ℝ)/5)) (Filter.Eventually.of_forall (fun _=>norm_nonneg _)) ?_ hT'
    filter_upwards with n
    have H:=integral_mul_le_Lp_mul_Lq_of_nonneg ((Real.holderConjugate_iff.mpr (by norm_num)):(5/3:ℝ).HolderConjugate (5/2:ℝ))
      (ae_of_all _ (hu n).nonneg) (ae_of_all _ (fun x=>norm_nonneg (G n x))) (hu n).lp (hG n).norm
    simp only [show (1/(5/3:ℝ))=3/5 by norm_num,show (1/(5/2:ℝ))=2/5 by norm_num] at H
    calc
      _≤∫ x,‖u n x*G n x‖:=norm_integral_le_integral_norm _
      _=∫ x,u n x*‖G n x‖:=by apply integral_congr_ae;filter_upwards with x;rw [norm_mul,Real.norm_of_nonneg ((hu n).nonneg x)]
      _≤tfKineticNorm (u n)*(∫ x,‖G n x‖^((5:ℝ)/2))^((2:ℝ)/5):=H
      _≤_:=mul_le_mul_of_nonneg_right (hkin n) (Real.rpow_nonneg (integral_nonneg (fun x=>Real.rpow_nonneg (norm_nonneg _) _)) _)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr HH

end
end ScottKinetic
#print axioms ScottKinetic.tf_bounded_finite_test
#print axioms ScottKinetic.tf_screen_local_power_limit
#print axioms ScottKinetic.tf_screen_local_difference_pair_limit
