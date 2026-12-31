import SemidiskRoofScaleParameter
noncomputable section
open Set Filter MeasureTheory Metric SharpSteklov
open scoped NNReal ENNReal Topology ContDiff
namespace SemidiskPhysical

theorem actual_roof_deriv_ae {Ω:Set Point} (P:PhysicalDiameterChart Ω) {e:ℝ} (he:0<e) :
    ∀ᵐ t ∂(volume:Measure ℝ),t∈Ioo e (1-e)→HasDerivAt P.body.roof (deriv P.body.roof t) t := by
  have hL:=steklov_roof_trim_lip P.body he
  filter_upwards [hL.ae_differentiableWithinAt_of_mem (μ:=volume)] with t ht hti
  have H:=ht (Ioo_subset_Icc_self hti)
  exact (H.differentiableAt (mem_of_superset (Ioo_mem_nhds hti.1 hti.2) Ioo_subset_Icc_self)).hasDerivAt

theorem roof_weight_good_ae {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty)
    (hconv:Convex ℝ Ω) (u:H10 Ω) (hu:WeakGround u) (P:PhysicalDiameterChart Ω) {e:ℝ} (he:0<e) :
    let w:=actualRoofWeight ho hb hn hconv u hu P e
    ∀ᵐ t ∂(volume:Measure ℝ),t∈Ioo e (1-e)→
      HasDerivAt P.body.roof (deriv P.body.roof t) t ∧
      w t=(P.D*graphSpeed (deriv P.body.roof t))*actualEuclideanFlux ho hb hn hconv u hu (actualRoofCurve P e t) ∧
      ∀ L:ℝ,0<L→Tendsto (fun r:ℝ=>∫ x in Icc (-L) L,|w (t+r*x)-w t|) (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [actual_roof_deriv_ae P he,actualRoofWeight_AE ho hb hn hconv u hu P he,
    ae_scaled_density_L1 (actualRoofWeight_integrable ho hb hn hconv u hu P he).locallyIntegrable] with t ht hD hL hti
  exact ⟨ht hti,hD hti _ (ht hti),hL⟩

theorem actual_roof_tangent_measure {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty)
    (hconv:Convex ℝ Ω) (u:H10 Ω) (hu:WeakGround u) (P:PhysicalDiameterChart Ω) {e:ℝ} (he:0<e) :
    ∀ᵐ t ∂(volume:Measure ℝ),t∈Ioo e (1-e)→
      let o:=coordLinear (actualRoofCurve P e t)
      let m:=deriv P.body.roof t
      let v:=roofVelocity P m
      let g:=actualNormalFlux ho hb hn hconv u hu o
      ∀ φ:Point→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→
        Tendsto (fun r:ℝ=>(∫ q,φ (r⁻¹•(q-o)) ∂greenBoundaryMeasure ho hb hn hconv u hu)/r)
          (𝓝[>] 0) (𝓝 ((P.D*graphSpeed m)*g*(∫ x:ℝ,φ (x•v)))) := by
  filter_upwards [roof_weight_good_ae ho hb hn hconv u hu P he] with t ht hti
  let o:=coordLinear (actualRoofCurve P e t)
  let m:=deriv P.body.roof t
  let v:=roofVelocity P m
  let g:=actualNormalFlux ho hb hn hconv u hu o
  let γ:ℝ→Point:=fun s=>coordLinear (actualRoofCurve P e s)
  let w:=actualRoofWeight ho hb hn hconv u hu P e
  obtain ⟨hd,hw,hLeb⟩:=ht hti
  have hγd:HasDerivAt γ v t:=roof_curve_spatial_deriv P hti hd
  have hγ:Measurable γ:=coordLinear.continuous.measurable.comp (roofCurve_measurable P he)
  have hv:0<‖v‖:=by
    apply norm_pos_iff.mpr
    intro h0
    have H:=roof_velocity_length P m
    change v.1^2+v.2^2=(P.D*graphSpeed m)^2 at H
    rw [h0] at H
    simp at H
    exact (pow_pos (mul_pos P.positive (graphSpeed_pos m)) 2).ne' H.symm
  change ∀ φ:Point→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→
    Tendsto (fun r:ℝ=>(∫ q,φ (r⁻¹•(q-o)) ∂greenBoundaryMeasure ho hb hn hconv u hu)/r)
      (𝓝[>] 0) (𝓝 ((P.D*graphSpeed m)*g*(∫ x:ℝ,φ (x•v))))
  intro φ hφ hc
  obtain ⟨M,hM⟩:=hc.isBounded.exists_norm_le
  let R:=max M 1
  have hR:0<R:=zero_lt_one.trans_le (le_max_right _ _)
  have hS:tsupport φ⊆closedBall 0 R:=fun x hx=>by rw [mem_closedBall,dist_zero_right];exact (hM x hx).trans (le_max_left _ _)
  let L:=2*R/P.D+R/‖v‖+1
  have hDpos:=P.positive
  have hL:0<L:=by dsimp [L];positivity
  have hLR:2*R<P.D*L:=by
    apply (div_lt_iff₀' P.positive).mp
    dsimp [L]
    linarith [div_pos hR hv]
  have hLV:R<‖v‖*L:=by
    apply (div_lt_iff₀' hv).mp
    dsimp [L]
    linarith [div_pos (mul_pos (by norm_num : (0:ℝ)<2) hR) P.positive]
  obtain ⟨C,hLip⟩:=hφ.lipschitzWith_of_hasCompactSupport hc (by simp)
  have hSup:∃ B:ℝ,0≤B∧∀ p,|φ p|≤B:=by
    obtain ⟨B,hB⟩:=(hc.image hφ.continuous).isBounded.exists_norm_le
    refine ⟨max B 0,le_max_right _ _,fun p=>?_⟩
    by_cases hp:φ p=0
    · simp [hp]
    · exact (hB _ (mem_image_of_mem _ (subset_tsupport φ hp))).trans (le_max_left _ _)
  have H:=scaledCurve_test_limit hγd hγ (actualRoofWeight_integrable ho hb hn hconv u hu P he).locallyIntegrable
    hL (hLeb L hL) hLip hSup
  have hWhole:(∫ x in Icc (-L) L,φ (x•v))=∫ x:ℝ,φ (x•v):=by
    rw [←integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx:x∈Icc (-L) L
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      have h0:φ (x•v)=0:=by
        by_contra hnz
        have HH:=hS (subset_tsupport φ hnz)
        rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs] at HH
        have H1:|x|<L:=(lt_of_mul_lt_mul_right (HH.trans_lt (by rwa [mul_comm])) hv.le)
        exact hx (abs_le.mp H1.le)
      exact h0.symm
  rw [hWhole] at H
  change Tendsto _ _ (𝓝 ((P.D*graphSpeed m)*g*(∫ x:ℝ,φ (x•v))))
  have hWt:w t=(P.D*graphSpeed m)*g:=hw
  rw [←hWt]
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin,roof_scaled_source_localize ho hb hn hconv u hu P he hti φ hφ.continuous hc] with r hr hLocal
  have hr:0<r:=hr
  have HParam:=roof_scaled_parameter ho hb hn hconv u hu P he hti φ hφ.continuous hR hS hL hLR hr
  have HCurve:=actualRoofWeight_boundary_integral ho hb hn hconv u hu P he (fun z=>φ (r⁻¹•(coordLinear z-o)))
    (hφ.continuous.measurable.comp (measurable_const.smul (coordLinear.continuous.measurable.sub measurable_const)))
  change _ = (∫ q,φ (r⁻¹•(q-o)) ∂greenBoundaryMeasure ho hb hn hconv u hu)/r
  rw [hLocal,HCurve]
  exact HParam.symm

#print axioms actual_roof_deriv_ae
#print axioms roof_weight_good_ae
#print axioms actual_roof_tangent_measure
end SemidiskPhysical
