import ChasmanActualTrialDensities
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.LocalExtr.Basic

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory Metric
open scoped BigOperators Topology
set_option maxHeartbeats 1200000

lemma actual_radius_nonneg {d:ℕ} (x:Fin d→ℝ):0≤actualRadius x:=Real.sqrt_nonneg _
lemma actual_radius_sq {d:ℕ} (x:Fin d→ℝ):actualRadius x^2=∑ i,(x i)^2:=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _=>sq_nonneg _)
lemma actual_radius_neg {d:ℕ} (x:Fin d→ℝ):actualRadius (-x)=actualRadius x:=by
  simp [actualRadius,Pi.neg_apply,neg_sq]
lemma actual_radius_zero {d:ℕ}:actualRadius (0:Fin d→ℝ)=0:=by simp [actualRadius]
lemma actual_radius_continuous {d:ℕ}:Continuous (actualRadius : (Fin d→ℝ)→ℝ):=by
  unfold actualRadius
  fun_prop

theorem actual_radius_triangle {d:ℕ} (x y:Fin d→ℝ):actualRadius (x+y)≤actualRadius x+actualRadius y:=by
  have hC:=Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ:Finset (Fin d)) x y
  rw [←actual_radius_sq x,←actual_radius_sq y,←mul_pow] at hC
  have hdot: (∑ i,x i*y i)≤actualRadius x*actualRadius y:=by
    have H:=sq_le_sq.mp hC
    rw [abs_of_nonneg (mul_nonneg (actual_radius_nonneg x) (actual_radius_nonneg y))] at H
    exact (le_abs_self _).trans H
  have he:actualRadius (x+y)^2=actualRadius x^2+actualRadius y^2+2*(∑ i,x i*y i):=by
    rw [actual_radius_sq,actual_radius_sq,actual_radius_sq]
    have H(i:Fin d):((x+y) i)^2=(x i)^2+(y i)^2+2*(x i*y i):=by simp only [Pi.add_apply];ring
    simp_rw [H,Finset.sum_add_distrib,←Finset.mul_sum]
  have hsq:actualRadius (x+y)^2≤(actualRadius x+actualRadius y)^2:=by rw [he];nlinarith only [hdot]
  simpa only [abs_of_nonneg (actual_radius_nonneg _),abs_of_nonneg (add_nonneg (actual_radius_nonneg _) (actual_radius_nonneg _))] using sq_le_sq.mp hsq

theorem actual_radius_dominates_norm {d:ℕ} (x:Fin d→ℝ):‖x‖≤actualRadius x:=by
  apply (pi_norm_le_iff_of_nonneg (actual_radius_nonneg x)).2
  intro i
  rw [Real.norm_eq_abs]
  have H:(x i)^2≤actualRadius x^2:=by
    rw [actual_radius_sq]
    exact Finset.single_le_sum (fun _ _=>sq_nonneg _) (Finset.mem_univ i)
  simpa only [abs_of_nonneg (actual_radius_nonneg x)] using sq_le_sq.mp H

lemma actual_radius_coord_displacement {d:ℕ} (x:Fin d→ℝ) (j:Fin d) (t u:ℝ):
    actualRadius (actualRadialCoordinate x j t-actualRadialCoordinate x j u)=|t-u|:=by
  have H:actualRadius (actualRadialCoordinate x j t-actualRadialCoordinate x j u)^2=(t-u)^2:=by
    rw [actual_radius_sq]
    have E(i:Fin d):((actualRadialCoordinate x j t-actualRadialCoordinate x j u) i)^2=
      actualDelta i j*(t-u)^2:=by
      unfold actualRadialCoordinate
      simp only [Pi.sub_apply]
      by_cases H:i=j<;>simp [actualDelta,H]<;>ring
    simp_rw [E,←Finset.sum_mul,actual_delta_symm _ j,actual_delta_sum_one,one_mul]
  apply (sq_eq_sq₀ (actual_radius_nonneg _) (abs_nonneg _)).mp
  rw [sq_abs]
  exact H

lemma actual_radius_dist_diff {d:ℕ} (x y:Fin d→ℝ):
    |actualRadius x-actualRadius y|≤actualRadius (x-y):=by
  have H1:=actual_radius_triangle (x-y) y
  rw [sub_add_cancel] at H1
  have H2:=actual_radius_triangle (y-x) x
  rw [sub_add_cancel,show y-x= -(x-y) by abel,actual_radius_neg] at H2
  exact abs_le.mpr ⟨by linarith only [H2],by linarith only [H1]⟩

def actualRadialPrimitive (ρ:ℝ→ℝ) (r:ℝ):ℝ:=∫ t in (0:ℝ)..r,ρ t

theorem actual_primitive_lower {ρ:ℝ→ℝ} (hc:Continuous ρ) {b:ℝ} (hb:0<b)
    (hn:∀ r,0≤r→0≤ρ r) (hl:∀ r,1≤r→b≤ρ r)
    {r:ℝ} (hr:0≤r):
    b*(r-1)≤actualRadialPrimitive ρ r := by
  by_cases H:r≤1
  · have hI:0≤actualRadialPrimitive ρ r:=intervalIntegral.integral_nonneg hr (fun x hx=>hn x hx.1)
    exact (mul_nonpos_of_nonneg_of_nonpos hb.le (sub_nonpos.mpr H)).trans hI
  · have hr1:1≤r:=(lt_of_not_ge H).le
    have h01:0≤∫ t in (0:ℝ)..1,ρ t:=intervalIntegral.integral_nonneg (by norm_num) (fun t ht=>hn t ht.1)
    have h1r:(∫ t in (1:ℝ)..r,b)≤∫ t in (1:ℝ)..r,ρ t:=
      intervalIntegral.integral_mono_on hr1 (intervalIntegrable_const) (hc.intervalIntegrable _ _) (fun t ht=>hl t ht.1)
    rw [intervalIntegral.integral_const] at h1r
    unfold actualRadialPrimitive
    rw [←intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 1) (hc.intervalIntegrable 1 r)]
    simp only [smul_eq_mul] at h1r
    nlinarith only [h01,h1r]

lemma actual_primitive_continuous {ρ:ℝ→ℝ} (hc:Continuous ρ):Continuous (actualRadialPrimitive ρ):=by
  apply continuous_iff_continuousAt.mpr
  intro r
  have H:=intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 r)
    (hc.aestronglyMeasurable.stronglyMeasurableAtFilter) hc.continuousAt
  exact H.continuousAt

lemma actual_continuous_interval_bound {Ψ:ℝ→ℝ} (hc:Continuous Ψ) {M:ℝ} (hM:0≤M):
    ∃ C:ℝ,0≤C∧∀ r∈Icc (0:ℝ) M,|Ψ r|≤C:=by
  obtain ⟨x,hx,hmax⟩:=isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hM) (hc.abs.continuousOn)
  exact ⟨|Ψ x|,abs_nonneg _,fun r hr=>hmax hr⟩

def actualCenterPotential {d:ℕ} (μ:Measure (Fin d→ℝ)) (Ψ:ℝ→ℝ) (y:Fin d→ℝ):ℝ:=
  ∫ x, Ψ (actualRadius (x-y)) ∂μ

lemma actual_center_integrable {d:ℕ} {μ:Measure (Fin d→ℝ)} [IsFiniteMeasure μ]
    {Ψ:ℝ→ℝ} (hc:Continuous Ψ) {R:ℝ} (hR:0≤R)
    (hSupport:∀ᵐ x ∂μ,actualRadius x≤R) (y:Fin d→ℝ):
    Integrable (fun x=>Ψ (actualRadius (x-y))) μ:=by
  obtain ⟨C,hC,H⟩:=actual_continuous_interval_bound hc (add_nonneg hR (actual_radius_nonneg y))
  apply (integrable_const C).mono'
  · exact (hc.comp (actual_radius_continuous.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
  · filter_upwards [hSupport] with x hx
    rw [Real.norm_eq_abs]
    apply H
    refine ⟨actual_radius_nonneg _,?_⟩
    have h:=actual_radius_triangle x (-y)
    rw [←sub_eq_add_neg,actual_radius_neg] at h
    linarith only [h,hx]

theorem actual_center_continuous {d:ℕ} {μ:Measure (Fin d→ℝ)} [IsFiniteMeasure μ]
    {Ψ:ℝ→ℝ} (hc:Continuous Ψ) {R:ℝ} (hR:0≤R) (hSupport:∀ᵐ x ∂μ,actualRadius x≤R):
    Continuous (actualCenterPotential μ Ψ):=by
  apply continuous_iff_continuousAt.mpr
  intro y
  obtain ⟨C,hC,H⟩:=actual_continuous_interval_bound hc (show 0≤R+actualRadius y+1 by linarith [actual_radius_nonneg y])
  have hnear:∀ᶠ z in 𝓝 y,actualRadius z<actualRadius y+1:=
    actual_radius_continuous.continuousAt.eventually (gt_mem_nhds (by linarith))
  unfold actualCenterPotential
  apply tendsto_integral_filter_of_dominated_convergence (fun _=>C)
  · exact Eventually.of_forall (fun z=>(hc.comp (actual_radius_continuous.comp (continuous_id.sub continuous_const))).aestronglyMeasurable)
  · filter_upwards [hnear] with z hz
    filter_upwards [hSupport] with x hx
    rw [Real.norm_eq_abs]
    apply H
    refine ⟨actual_radius_nonneg _,?_⟩
    have h:=actual_radius_triangle x (-z)
    rw [←sub_eq_add_neg,actual_radius_neg] at h
    linarith only [h,hx,hz]
  · exact integrable_const C
  · apply Eventually.of_forall
    intro x
    exact (hc.comp (actual_radius_continuous.comp (continuous_const.sub continuous_id))).continuousAt

theorem actual_center_coercive_lower {d:ℕ} {μ:Measure (Fin d→ℝ)} [IsFiniteMeasure μ]
    {Ψ:ℝ→ℝ} (hc:Continuous Ψ) {R b:ℝ} (hR:0≤R) (hb:0<b)
    (hSupport:∀ᵐ x ∂μ,actualRadius x≤R)
    (hΨ:∀ r,0≤r→b*(r-1)≤Ψ r) (y:Fin d→ℝ):
    b*(‖y‖-R-1)*(μ Set.univ).toReal≤actualCenterPotential μ Ψ y:=by
  have hI:=actual_center_integrable hc hR hSupport y
  have hAE:∀ᵐ x ∂μ,b*(‖y‖-R-1)≤Ψ (actualRadius (x-y)):=by
    filter_upwards [hSupport] with x hx
    have h:=actual_radius_triangle (y-x) x
    rw [sub_add_cancel,show y-x= -(x-y) by abel,actual_radius_neg] at h
    have hN:=actual_radius_dominates_norm y
    have H:‖y‖-R-1≤actualRadius (x-y)-1:=by linarith only [h,hx,hN]
    exact (mul_le_mul_of_nonneg_left H hb.le).trans (hΨ _ (actual_radius_nonneg _))
  have H:=integral_mono_ae (integrable_const (b*(‖y‖-R-1))) hI hAE
  rw [integral_const] at H
  simpa [actualCenterPotential,Measure.real,smul_eq_mul,mul_comm] using H

theorem actual_center_minimizer {d:ℕ} {μ:Measure (Fin d→ℝ)} [IsFiniteMeasure μ]
    {Ψ:ℝ→ℝ} (hc:Continuous Ψ) {R b:ℝ} (hR:0≤R) (hb:0<b)
    (hSupport:∀ᵐ x ∂μ,actualRadius x≤R)
    (hΨ:∀ r,0≤r→b*(r-1)≤Ψ r) (hMass:0<(μ Set.univ).toReal):
    ∃ y:Fin d→ℝ,∀ z,actualCenterPotential μ Ψ y≤actualCenterPotential μ Ψ z := by
  let F:=actualCenterPotential μ Ψ
  let S:=R+1+(|F 0|+1)/(b*(μ Set.univ).toReal)
  have hS:0≤S:=by unfold S;positivity
  have h0:(0:Fin d→ℝ)∈Metric.closedBall 0 S:=by simpa using hS
  obtain ⟨y,hy,hymin⟩:=(isCompact_closedBall (0:Fin d→ℝ) S).exists_isMinOn ⟨0,h0⟩
    (actual_center_continuous hc hR hSupport).continuousOn
  refine ⟨y,?_⟩
  intro z
  by_cases hz:z∈Metric.closedBall 0 S
  · exact hymin hz
  · have hz':S<‖z‖:=by simpa [Metric.mem_closedBall,dist_zero_right] using hz
    have H:=actual_center_coercive_lower hc hR hb hSupport hΨ z
    have hB:b*(S-R-1)*(μ Set.univ).toReal=|F 0|+1:=by
      unfold S;field_simp [hb.ne',hMass.ne'];ring
    have hStrict:b*(S-R-1)*(μ Set.univ).toReal<b*(‖z‖-R-1)*(μ Set.univ).toReal:=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (by linarith only [hz']) hb) hMass
    change F y≤F z
    exact (hymin h0).trans ((le_abs_self (F 0)).trans
      ((by rw [hB];linarith : |F 0|≤b*(S-R-1)*(μ Set.univ).toReal).trans (hStrict.le.trans H)))

#print axioms actual_radius_triangle
#print axioms actual_radius_dominates_norm
#print axioms actual_radius_coord_displacement
#print axioms actual_primitive_lower
#print axioms actual_center_continuous
#print axioms actual_center_coercive_lower
#print axioms actual_center_minimizer
end
end ChasmanFreePlate
