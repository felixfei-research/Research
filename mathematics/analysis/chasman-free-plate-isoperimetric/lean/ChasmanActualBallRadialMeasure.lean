import ChasmanActualRayleighInfimum
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory Metric
open scoped BigOperators Topology ENNReal
set_option maxHeartbeats 2600000

def actualOriginBall (d:ℕ) : Set (Fin d→ℝ):=actualCenteredUnitBall (0:Fin d→ℝ)
def actualBallVolume (d:ℕ) : ℝ:= (volume (actualOriginBall d)).toReal
private def toEuclidean (d:ℕ) : (Fin d→ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d=>ℝ)).symm

private lemma actualRadius_eq_euclidean_norm {d:ℕ} (x:Fin d→ℝ) :
    actualRadius x=‖toEuclidean d x‖:=by
  rw [EuclideanSpace.norm_eq]
  unfold actualRadius
  apply congrArg Real.sqrt
  apply Finset.sum_congr rfl
  intro i _
  simp [toEuclidean,Real.norm_eq_abs,sq_abs]

theorem actual_originBall_measurable (d:ℕ):MeasurableSet (actualOriginBall d):=
  actual_unit_ball_measurable _
theorem actual_originBall_bounded (d:ℕ):Bornology.IsBounded (actualOriginBall d):=by
  apply Metric.isBounded_ball.subset (s:=actualOriginBall d)
  intro x hx
  change actualRadius (x-0)<1 at hx
  rw [Metric.mem_ball,dist_eq_norm]
  exact (actual_radius_dominates_norm _).trans_lt hx

theorem actual_ball_measure_finite (d:ℕ):volume (actualOriginBall d)≠⊤:=
  (actual_originBall_bounded d).measure_lt_top.ne

theorem actual_ball_measure_positive (d:ℕ):0<volume (actualOriginBall d):=by
  apply IsOpen.measure_pos volume
  · unfold actualOriginBall actualCenteredUnitBall
    exact isOpen_lt (actual_radius_continuous.comp (continuous_id.sub continuous_const)) continuous_const
  · refine ⟨0,?_⟩
    simp [actualOriginBall,actualCenteredUnitBall,actual_radius_zero]

theorem actual_ball_volume_positive (d:ℕ):0<actualBallVolume d:=
  ENNReal.toReal_pos (actual_ball_measure_positive d).ne' (actual_ball_measure_finite d)

theorem actual_closed_radial_volume {d:ℕ} {r:ℝ} (hr:0≤r):
    volume {x:Fin d→ℝ|actualRadius x≤r}=ENNReal.ofReal (r^d)*volume (actualOriginBall d):=by
  let e:=toEuclidean d
  let μ:Measure (EuclideanSpace ℝ (Fin d)):=Measure.map e volume
  letI : μ.IsAddHaarMeasure := e.isAddHaarMeasure_map volume
  have H := μ.addHaar_closedBall 0 hr
  rw [finrank_euclideanSpace_fin] at H
  change (Measure.map e volume) (closedBall 0 r)=ENNReal.ofReal (r^d)*(Measure.map e volume) (ball 0 1) at H
  rw [Measure.map_apply e.continuous.measurable measurableSet_closedBall,
    Measure.map_apply e.continuous.measurable measurableSet_ball] at H
  have E1:{x:Fin d→ℝ|actualRadius x≤r}=e ⁻¹' closedBall 0 r:=by
    ext x
    simp [actualRadius_eq_euclidean_norm,dist_eq_norm,e]
  have E2:actualOriginBall d=e ⁻¹' ball 0 1:=by
    ext x
    simp [actualOriginBall,actualCenteredUnitBall,actualRadius_eq_euclidean_norm,dist_eq_norm,e]
  rw [E1,E2]
  exact H

def actualRadialDensity (d:ℕ) (r:ℝ):ℝ := (d:ℝ)*actualBallVolume d*r^(d-1)
def actualRadialBallMeasure (d:ℕ):Measure ℝ :=
  (volume.restrict (Ioc (0:ℝ) 1)).withDensity (fun r=>ENNReal.ofReal (actualRadialDensity d r))

private lemma actual_radial_density_integral {d:ℕ} (hd:0<d) {u:ℝ} (hu:0≤u):
    (∫ r in Ioc (0:ℝ) u,actualRadialDensity d r)=actualBallVolume d*u^d:=by
  rw [← intervalIntegral.integral_of_le hu]
  unfold actualRadialDensity
  rw [intervalIntegral.integral_const_mul,integral_pow]
  have hnat:d-1+1=d:=by omega
  rw [hnat,show (0:ℝ)^d=0 by exact zero_pow hd.ne']
  have hreal:(↑(d-1):ℝ)+1=(d:ℝ):=by exact_mod_cast hnat
  rw [hreal]
  have hd' : (d:ℝ)≠0 :=by exact_mod_cast hd.ne'
  field_simp [hd'] <;> ring

private lemma actual_radial_density_lintegral {d:ℕ} (hd:0<d) {u:ℝ} (hu:0≤u):
    (∫⁻ r in Ioc (0:ℝ) u,ENNReal.ofReal (actualRadialDensity d r))=
      ENNReal.ofReal (u^d)*volume (actualOriginBall d):=by
  have hc:Continuous (actualRadialDensity d):=by unfold actualRadialDensity;fun_prop
  have hi:IntegrableOn (actualRadialDensity d) (Ioc (0:ℝ) u) volume :=
    (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hn:0≤ᵐ[volume.restrict (Ioc (0:ℝ) u)] actualRadialDensity d:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    unfold actualRadialDensity
    exact mul_nonneg (mul_nonneg (by positivity) (actual_ball_volume_positive d).le) (pow_nonneg hr.1.le _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,actual_radial_density_integral hd hu]
  rw [mul_comm,ENNReal.ofReal_mul (pow_nonneg hu _),actualBallVolume,ENNReal.ofReal_toReal (actual_ball_measure_finite d)]

/-- The ordinary unit-ball radial volume distribution, with actual
Lebesgue measure and exact normalization, derived from Haar dilation. -/
theorem actual_radial_measure_pushforward {d:ℕ} (hd:0<d):
    Measure.map actualRadius (volume.restrict (actualOriginBall d))=actualRadialBallMeasure d:=by
  letI:IsFiniteMeasure (volume.restrict (actualOriginBall d)):=⟨by
    rw [Measure.restrict_apply_univ];exact (actual_ball_measure_finite d).lt_top⟩
  letI:IsFiniteMeasure (Measure.map actualRadius (volume.restrict (actualOriginBall d))):=
    Measure.isFiniteMeasure_map _ _
  apply Measure.ext_of_Iic
  intro a
  rw [Measure.map_apply actual_radius_continuous.measurable measurableSet_Iic,
    Measure.restrict_apply (actual_radius_continuous.measurable measurableSet_Iic)]
  unfold actualRadialBallMeasure
  rw [withDensity_apply _ measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic]
  have E:Iic a ∩ Ioc (0:ℝ) 1=Ioc 0 (min a 1):=by ext r;simp [le_min_iff,and_left_comm,and_assoc]
  rw [E]
  by_cases ha:a<0
  · have F:actualRadius ⁻¹' Iic a ∩ actualOriginBall d=∅:=by
      ext x
      simp only [mem_inter_iff,mem_preimage,mem_Iic,mem_empty_iff_false,iff_false]
      intro hx
      exact (not_le_of_gt ha) ((actual_radius_nonneg x).trans hx.1)
    rw [F,measure_empty,Ioc_eq_empty (not_lt_of_ge (le_trans (min_le_left _ _) ha.le))]; simp
  · have ha0:0≤a:=le_of_not_gt ha
    by_cases h1:a<1
    · have F:actualRadius ⁻¹' Iic a ∩ actualOriginBall d={x|actualRadius x≤a}:=by
        ext x
        simp only [mem_inter_iff,mem_preimage,mem_Iic,mem_setOf_eq]
        constructor
        · exact And.left
        · intro hx;refine ⟨hx,?_⟩
          unfold actualOriginBall actualCenteredUnitBall
          simp only [sub_zero,mem_setOf_eq]
          exact hx.trans_lt h1
      rw [F,actual_closed_radial_volume ha0,min_eq_left h1.le,actual_radial_density_lintegral hd ha0]
    · have ha1:1≤a:=le_of_not_gt h1
      have F:actualRadius ⁻¹' Iic a ∩ actualOriginBall d=actualOriginBall d:=by
        ext x
        simp only [mem_inter_iff,mem_preimage,mem_Iic]
        constructor
        · exact And.right
        · intro hx
          have hy:actualRadius (x-0)<1:=hx
          rw [sub_zero] at hy
          exact ⟨hy.le.trans ha1,hx⟩
      rw [F,min_eq_right ha1,actual_radial_density_lintegral hd zero_le_one]
      simp

/-- Radial integration of every measurable real profile (zero convention
for nonintegrable functions is shared under the proved pushforward). -/
theorem actual_radial_ball_integral {d:ℕ} (hd:0<d) (f:ℝ→ℝ) (hf:Measurable f):
    (∫ x in actualOriginBall d,f (actualRadius x))=
      ∫ r in Ioc (0:ℝ) 1,actualRadialDensity d r*f r:=by
  rw [← integral_map actual_radius_continuous.measurable.aemeasurable hf.aestronglyMeasurable]
  rw [actual_radial_measure_pushforward hd]
  unfold actualRadialBallMeasure
  have hm:Measurable (fun r=>ENNReal.ofReal (actualRadialDensity d r)):=by unfold actualRadialDensity;fun_prop
  rw [integral_withDensity_eq_integral_toReal_smul hm (by simp) f]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have hn:0≤actualRadialDensity d r:=by
    unfold actualRadialDensity
    exact mul_nonneg (mul_nonneg (by positivity) (actual_ball_volume_positive d).le) (pow_nonneg hr.1.le _)
  simp [ENNReal.toReal_ofReal hn]

#print axioms actual_radial_measure_pushforward
#print axioms actual_radial_ball_integral
end
end ChasmanFreePlate
