import ChasmanActualCenterGeometry

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory Metric
open scoped BigOperators Topology
set_option maxHeartbeats 1000000

lemma actual_primitive_derivative {ρ:ℝ→ℝ} (hc:Continuous ρ) (r:ℝ):
    HasDerivAt (actualRadialPrimitive ρ) (ρ r) r:=
  intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 r)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem actual_primitive_interval_lipschitz {ρ:ℝ→ℝ} (hc:Continuous ρ) {R C a b:ℝ}
    (hB:∀ r∈Icc (0:ℝ) R,|ρ r|≤C) (ha:a∈Icc (0:ℝ) R) (hb:b∈Icc (0:ℝ) R):
    |actualRadialPrimitive ρ a-actualRadialPrimitive ρ b|≤C*|a-b|:=by
  unfold actualRadialPrimitive
  rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable 0 a) (hc.intervalIntegrable 0 b)]
  have H:=intervalIntegral.norm_integral_le_of_norm_le_const (f:=ρ) (a:=b) (b:=a) (C:=C) (by
    intro t ht
    rw [Real.norm_eq_abs]
    apply hB
    have ht':t∈uIcc b a:=uIoc_subset_uIcc ht
    exact ⟨(le_min hb.1 ha.1).trans ht'.1,ht'.2.trans (max_le hb.2 ha.2)⟩)
  simpa [Real.norm_eq_abs] using H

lemma actual_center_coordinate_difference {d:ℕ} (x y:Fin d→ℝ) (j:Fin d) (t:ℝ):
    x-actualRadialCoordinate y j t=actualRadialCoordinate (x-y) j (-t):=by
  funext i
  unfold actualRadialCoordinate
  simp only [Pi.sub_apply]
  ring

lemma actual_center_point_derivative {d:ℕ} {ρ:ℝ→ℝ} (hc:Continuous ρ)
    (x y:Fin d→ℝ) (j:Fin d) (hxy:x≠y):
    HasDerivAt (fun t=>actualRadialPrimitive ρ (actualRadius (x-actualRadialCoordinate y j t)))
      (-actualRadialTrial ρ (x-y) j) 0 := by
  have hr:0<actualRadius (x-y):=
    (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)).trans_le (actual_radius_dominates_norm _)
  have H:HasDerivAt (fun t=>actualRadius (x-actualRadialCoordinate y j t))
      (-actualUnit (x-y) j) 0:=by
    have Hbase:HasDerivAt (fun t=>actualRadius (actualRadialCoordinate (x-y) j t)) (actualUnit (x-y) j) ((-id) (0:ℝ)):=by
      simpa only [Pi.neg_apply,id_eq,neg_zero] using (actual_radius_coordinate_deriv (x-y) j hr)
    have H':= Hbase.comp 0 ((hasDerivAt_id (0:ℝ)).neg)
    convert H' using 1
    · funext t;rw [actual_center_coordinate_difference];rfl
    · simp
  have H0:HasDerivAt (actualRadialPrimitive ρ) (ρ (actualRadius (x-y)))
      (actualRadius (x-actualRadialCoordinate y j 0)):=by
    rw [actual_radial_coordinate_zero];exact actual_primitive_derivative hc _
  have D:=H0.comp 0 H
  convert D using 1
  · unfold actualRadialTrial;ring

theorem actual_center_integral_coordinate_derivative {d:ℕ}
    {μ:Measure (Fin d→ℝ)} [IsFiniteMeasure μ] [NoAtoms μ]
    {ρ:ℝ→ℝ} (hc:Continuous ρ) {R:ℝ} (hR:0≤R)
    (hSupport:∀ᵐ x ∂μ,actualRadius x≤R) (y:Fin d→ℝ) (j:Fin d):
    Integrable (fun x=>actualRadialTrial ρ (x-y) j) μ ∧
    HasDerivAt (fun t=>actualCenterPotential μ (actualRadialPrimitive ρ) (actualRadialCoordinate y j t))
      (-(∫ x,actualRadialTrial ρ (x-y) j ∂μ)) 0 := by
  let F(t:ℝ)(x:Fin d→ℝ):ℝ:=actualRadialPrimitive ρ (actualRadius (x-actualRadialCoordinate y j t))
  let F'(x:Fin d→ℝ):ℝ:= -actualRadialTrial ρ (x-y) j
  have hΨc:=actual_primitive_continuous hc
  obtain ⟨C,hC,hBound⟩:=actual_continuous_interval_bound hc
    (show 0≤R+actualRadius y+1 by linarith [actual_radius_nonneg y])
  have hMeas:∀ᶠ t in 𝓝 (0:ℝ),AEStronglyMeasurable (F t) μ:=by
    apply Eventually.of_forall
    intro t
    exact (hΨc.comp (actual_radius_continuous.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
  have hI:Integrable (F 0) μ:=by
    unfold F
    rw [actual_radial_coordinate_zero]
    exact actual_center_integrable hΨc hR hSupport y
  have hF'm: AEStronglyMeasurable F' μ:=by
    have hrr:Measurable (fun x:Fin d→ℝ=>actualRadius (x-y)):=
      (actual_radius_continuous.comp (continuous_id.sub continuous_const)).measurable
    have hcoord:Measurable (fun x:Fin d→ℝ=>(x-y) j):=
      ((continuous_apply j).comp (continuous_id.sub continuous_const)).measurable
    unfold F' actualRadialTrial actualUnit
    exact ((hc.measurable.comp hrr).mul (hcoord.div hrr)).neg.aestronglyMeasurable
  have hLip:∀ᵐ x ∂μ,LipschitzOnWith (Real.nnabs C) (fun t=>F t x) (Metric.ball (0:ℝ) 1):=by
    filter_upwards [hSupport] with x hx
    apply LipschitzOnWith.of_dist_le_mul
    intro t ht u hu
    have ht':|t|<1:=by simpa [Metric.mem_ball,Real.dist_eq] using ht
    have hu':|u|<1:=by simpa [Metric.mem_ball,Real.dist_eq] using hu
    have htR:actualRadius (x-actualRadialCoordinate y j t)≤R+actualRadius y+1:=by
      have Hd:=actual_radius_coord_displacement y j t 0
      rw [actual_radial_coordinate_zero,sub_zero] at Hd
      have Hy:actualRadius (actualRadialCoordinate y j t)≤|t|+actualRadius y:=by
        have K:=actual_radius_triangle (actualRadialCoordinate y j t-y) y
        rw [sub_add_cancel,Hd] at K
        exact K
      have Z:=actual_radius_triangle x (-actualRadialCoordinate y j t)
      rw [←sub_eq_add_neg,actual_radius_neg] at Z
      linarith only [hx,Hy,Z,ht']
    have huR:actualRadius (x-actualRadialCoordinate y j u)≤R+actualRadius y+1:=by
      have Hd:=actual_radius_coord_displacement y j u 0
      rw [actual_radial_coordinate_zero,sub_zero] at Hd
      have K:=actual_radius_triangle (actualRadialCoordinate y j u-y) y
      rw [sub_add_cancel,Hd] at K
      have Z:=actual_radius_triangle x (-actualRadialCoordinate y j u)
      rw [←sub_eq_add_neg,actual_radius_neg] at Z
      linarith only [hx,K,Z,hu']
    have H:=actual_primitive_interval_lipschitz hc hBound
      ⟨actual_radius_nonneg _,htR⟩ ⟨actual_radius_nonneg _,huR⟩
    have Hdist:=actual_radius_dist_diff (x-actualRadialCoordinate y j t) (x-actualRadialCoordinate y j u)
    have E:(x-actualRadialCoordinate y j t)-(x-actualRadialCoordinate y j u)=
      -(actualRadialCoordinate y j t-actualRadialCoordinate y j u):=by abel
    rw [E,actual_radius_neg,actual_radius_coord_displacement] at Hdist
    rw [Real.dist_eq,Real.dist_eq,Real.coe_nnabs,abs_of_nonneg hC]
    unfold F
    exact H.trans (mul_le_mul_of_nonneg_left Hdist hC)
  have hne:∀ᵐ x ∂μ,x≠y:=by
    rw [ae_iff]
    have E:{x:Fin d→ℝ | ¬x≠y}={y}:=by ext x;simp only [mem_setOf_eq,mem_singleton_iff,not_not]
    rw [E,measure_singleton]
  have hDiff:∀ᵐ x ∂μ,HasDerivAt (fun t=>F t x) (F' x) 0:=by
    filter_upwards [hne] with x hx
    exact actual_center_point_derivative hc x y j hx
  have H:=hasDerivAt_integral_of_dominated_loc_of_lip (μ:=μ) (bound:=fun _=>C)
    (by norm_num : (0:ℝ)<1) hMeas hI hF'm hLip (integrable_const C) hDiff
  refine ⟨?_,?_⟩
  · have E:Integrable (fun x=> -actualRadialTrial ρ (x-y) j) μ:=H.1
    exact (integrable_neg_iff.mp E)
  · have E:(∫ x,F' x ∂μ)= -(∫ x,actualRadialTrial ρ (x-y) j ∂μ):=by unfold F';rw [integral_neg]
    rw [E] at H
    simpa [F,actualCenterPotential] using H.2

/-- The genuine centered coordinate-trial existence theorem: minimizes
the radial primitive integral, differentiates under the integral, and
obtains all actual coordinate means zero. -/
theorem actual_center_all_coordinate_means_zero {d:ℕ}
    {μ:Measure (Fin d→ℝ)} [IsFiniteMeasure μ] [NoAtoms μ]
    {ρ:ℝ→ℝ} (hc:Continuous ρ) {R b:ℝ} (hR:0≤R) (hb:0<b)
    (hSupport:∀ᵐ x ∂μ,actualRadius x≤R)
    (hn:∀ r,0≤r→0≤ρ r) (hl:∀ r,1≤r→b≤ρ r)
    (hMass:0<(μ Set.univ).toReal):
    ∃ y:Fin d→ℝ,∀ j,Integrable (fun x=>actualRadialTrial ρ (x-y) j) μ ∧
      (∫ x,actualRadialTrial ρ (x-y) j ∂μ)=0 := by
  obtain ⟨y,hmin⟩:=actual_center_minimizer (actual_primitive_continuous hc) hR hb hSupport
    (fun r hr=>actual_primitive_lower hc hb hn hl hr) hMass
  refine ⟨y,?_⟩
  intro j
  obtain ⟨hi,hd⟩:=actual_center_integral_coordinate_derivative hc hR hSupport y j
  refine ⟨hi,?_⟩
  have hloc:IsLocalMin (fun t=>actualCenterPotential μ (actualRadialPrimitive ρ) (actualRadialCoordinate y j t)) 0:=by
    apply Eventually.of_forall
    intro t
    change actualCenterPotential μ (actualRadialPrimitive ρ) (actualRadialCoordinate y j 0)≤_
    rw [actual_radial_coordinate_zero]
    exact hmin _
  have hz:=hloc.deriv_eq_zero
  rw [hd.deriv] at hz
  linarith

#print axioms actual_primitive_interval_lipschitz
#print axioms actual_center_point_derivative
#print axioms actual_center_integral_coordinate_derivative
#print axioms actual_center_all_coordinate_means_zero
end
end ChasmanFreePlate
