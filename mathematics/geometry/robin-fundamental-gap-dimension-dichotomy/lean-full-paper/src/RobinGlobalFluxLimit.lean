import RobinGlobalWeakAxial
import RobinLocalizedFluxSmall
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology NNReal ENNReal InnerProductSpace ContDiff
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1500000
theorem global_weighted_product_limit {X:Type*} [MeasurableSpace X] (μ:Measure X)
    (u v:ℕ→Lp ℝ 2 μ) (U V:Lp ℝ 2 μ)
    (hU:Tendsto u atTop (𝓝 U)) (hV:∀ L:Lp ℝ 2 μ→L[ℝ]ℝ,Tendsto (fun n=>L (v n)) atTop (𝓝 (L V)))
    {C M:ℝ} (hC:0≤C) (hM:0≤M) (hB:∀ n,‖v n‖≤C)
    {f:X→ℝ} (hf:AEStronglyMeasurable f μ) (hF:∀ᵐ z ∂μ,|f z|≤M) :
    Tendsto (fun n=>∫ z,f z*u n z*v n z ∂μ) atTop (𝓝 (∫ z,f z*U z*V z ∂μ)) := by
  let T:=robinMulCLM μ f hf M hM hF
  have hStrong:Tendsto (fun n=>T (u n)) atTop (𝓝 (T U)):=T.continuous.continuousAt.tendsto.comp hU
  have H:=real_weak_strong_inner (fun n=>T (u n)) v (T U) V C hC hStrong hV hB
  have he (p q:Lp ℝ 2 μ):⟪T p,q⟫_ℝ=∫ z,f z*p z*q z ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [robin_mul_ae μ f hf M hM hF p] with z hz
    change T p z=f z*p z at hz
    rw [hz]
    simp [RCLike.inner_apply,mul_comm]
  simpa only [he] using H
theorem global_flux_term_readout (D:Region 2) (u v:H1 D) (g:ℝ→ℝ) :
    (∫ z,g (euclideanX z)*globalH1Mass D u z*globalPartial D v 0 z)=
    ∫ z,g (euclideanX z)*H1Mass D u z*partialMap D.carrier 0 v.val z ∂BulkMeasure D.carrier := by
  rw [←integral_indicator D.open_carrier.measurableSet]
  apply integral_congr_ae
  filter_upwards [zero_extend_ae D (H1Mass D u),zero_extend_ae D (partialMap D.carrier 0 v.val)] with z hu hv
  change globalH1Mass D u z=D.carrier.indicator (H1Mass D u) z at hu
  change globalPartial D v 0 z=D.carrier.indicator (partialMap D.carrier 0 v.val) z at hv
  rw [hu,hv]
  by_cases hz:z∈D.carrier <;> simp [hz]
theorem global_flux_limit_zero (K:ℕ→DiameterAlignedBody) (β:ℕ→ℝ) (hβ:∀ n,0<β n) (E:ℕ→Fin 2→ℝ)
    (u:∀ n,Fin 2→H1 (alignedRobinRegion (K n))) (hu:∀ n i,WeakRobinEigen (alignedRobinCentered (K n)) (β n) (E n i) (u n i))
    (hm:∀ n i,‖H1Mass (alignedRobinRegion (K n)) (u n i)‖=1)
    (hGap:Tendsto (fun n=>E n 1-E n 0) atTop (𝓝 0))
    (V P:Fin 2→Lp ℝ 2 (volume:Measure (Point 2)))
    (hV:∀ i,Tendsto (fun n=>globalH1Mass (localizedRegion (K n) (β n) (hβ n))
      (localizedLift (K n) (β n) (hβ n) (u n i))) atTop (𝓝 (V i)))
    (hP:∀ i (L:Lp ℝ 2 (volume:Measure (Point 2))→L[ℝ]ℝ),
      Tendsto (fun n=>L (globalPartial (localizedRegion (K n) (β n) (hβ n)) (localizedLift (K n) (β n) (hβ n) (u n i)) 0)) atTop (𝓝 (L (P i))))
    {C:ℝ} (hC:0≤C) (hB:∀ n i,‖localizedLift (K n) (β n) (hβ n) (u n i)‖≤C)
    {g:ℝ→ℝ} (hg:ContDiff ℝ ∞ g) (hc:HasCompactSupport g) :
    (∫ z,g (euclideanX z)*V 0 z*P 1 z)=∫ z,g (euclideanX z)*V 1 z*P 0 z := by
  let D (n:ℕ):=localizedRegion (K n) (β n) (hβ n)
  let U (n:ℕ) (i:Fin 2):=localizedLift (K n) (β n) (hβ n) (u n i)
  obtain ⟨M,hM,hG⟩:=continuous_compact_abs_bound hg.continuous hc
  have H (i j:Fin 2):=global_weighted_product_limit (volume:Measure (Point 2))
    (fun n=>globalH1Mass (D n) (U n i)) (fun n=>globalPartial (D n) (U n j) 0)
    (V i) (P j) (hV i) (hP j) hC hM (fun n=>(global_partial_norm _ _ _).trans (hB n j))
    (hg.continuous.comp euclideanX_lipschitz.continuous).aestronglyMeasurable (ae_of_all _ fun z=>hG (euclideanX z))
  have hL: Tendsto (fun n=>∫ z,g (euclideanX z)*planarFluxField (D n) (U n 0) (U n 1) z ∂BulkMeasure (D n).carrier)
      atTop (𝓝 ((∫ z,g (euclideanX z)*V 0 z*P 1 z)-(∫ z,g (euclideanX z)*V 1 z*P 0 z))) := by
    apply ((H 0 1).sub (H 1 0)).congr
    intro n
    change (∫ z,g (euclideanX z)*globalH1Mass (D n) (U n 0) z*globalPartial (D n) (U n 1) 0 z)-(∫ z,g (euclideanX z)*globalH1Mass (D n) (U n 1) z*globalPartial (D n) (U n 0) 0 z)=_
    rw [global_flux_term_readout,global_flux_term_readout]
    have hI (i j:Fin 2):Integrable (fun z=>g (euclideanX z)*H1Mass (D n) (U n i) z*partialMap (D n).carrier 0 (U n j).val z) (BulkMeasure (D n).carrier):=by
      have h:=((Lp.memLp (H1Mass (D n) (U n i))).integrable_mul (Lp.memLp (partialMap (D n).carrier 0 (U n j).val))).bdd_mul'
        (hg.continuous.comp euclideanX_lipschitz.continuous).aestronglyMeasurable (Eventually.of_forall fun z=>hG (euclideanX z))
      exact h.congr (ae_of_all _ fun z=>by simp only [Function.comp_apply,Pi.mul_apply];ring)
    rw [←integral_sub (hI 0 1) (hI 1 0)]
    apply integral_congr_ae
    exact ae_of_all _ fun z=>by unfold planarFluxField;ring
  have hZero:Tendsto (fun n=>∫ z,g (euclideanX z)*planarFluxField (D n) (U n 0) (U n 1) z ∂BulkMeasure (D n).carrier)
      atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _=>norm_nonneg _) _ (by simpa using hGap.abs.mul_const (∫ x,|g x|))
    intro n
    rw [Real.norm_eq_abs]
    have h:=localized_flux_small (K n) (hβ n) (hu n 0) (hu n 1) (hm n 0) (hm n 1) hg hc
    have hr:0<alignedLocalizationRadius (K n) (β n):=aligned_localization_radius_pos (K n) (hβ n)
    have hr':(alignedLocalizationRadius (K n) (β n))^2≤1:=by nlinarith [aligned_localization_radius_le_one (K n) (β n),mul_nonneg hr.le (sub_nonneg.mpr (aligned_localization_radius_le_one (K n) (β n)))]
    have h1:=mul_le_mul_of_nonneg_right hr' (abs_nonneg (E n 1-E n 0))
    have h2:=mul_le_mul_of_nonneg_right h1 (integral_nonneg (μ:=(volume:Measure ℝ)) fun x=>abs_nonneg (g x))
    exact h.trans (by simpa only [one_mul] using h2)
  exact sub_eq_zero.mp (tendsto_nhds_unique hL hZero)
#print axioms global_weighted_product_limit
#print axioms global_flux_term_readout
#print axioms global_flux_limit_zero
end RobinFull
