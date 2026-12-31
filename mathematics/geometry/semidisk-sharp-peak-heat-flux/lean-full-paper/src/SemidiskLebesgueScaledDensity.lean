import SemidiskCurveSourceIntegral
import Mathlib.MeasureTheory.Covering.DensityTheorem
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal Topology
namespace SemidiskPhysical

theorem ae_scaled_density_L1 {w:ℝ→ℝ} (hw:LocallyIntegrable w volume) :
    ∀ᵐ t ∂(volume:Measure ℝ),∀ L:ℝ,0<L→
      Tendsto (fun r:ℝ=>∫ x in Icc (-L) L,|w (t+r*x)-w t|) (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub (μ:=volume) hw 1] with t ht L hL
  have hR:Tendsto (fun r:ℝ=>r*L) (𝓝[>] 0) (𝓝[>] 0):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using (((tendsto_id : Tendsto (id:ℝ→ℝ) (𝓝 0) (𝓝 0)).mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ)≤𝓝 (0:ℝ))).mul_const L),?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact mul_pos hr hL
  have H:=ht (fun _ :ℝ=>t) (fun r:ℝ=>r*L) hR
    (by filter_upwards [self_mem_nhdsWithin] with r hr; exact mem_closedBall_self (mul_nonneg zero_le_one (mul_nonneg (show 0<r from hr).le hL.le)))
  have H2:Tendsto (fun r:ℝ=>(2*L)*⨍ x in closedBall t (r*L),‖w x-w t‖) (𝓝[>] 0) (𝓝 0):=by
    simpa using H.const_mul (2*L)
  refine H2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr:0<r:=hr
  rw [setAverage_eq,Real.closedBall_eq_Icc,Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith [mul_pos hr hL]),smul_eq_mul]
  rw [←restrict_Ioc_eq_restrict_Icc,←intervalIntegral.integral_of_le (by linarith [mul_pos hr hL] : t-r*L≤t+r*L)]
  rw [←restrict_Ioc_eq_restrict_Icc,←intervalIntegral.integral_of_le (by linarith : -L≤L)]
  have HE:=intervalIntegral.integral_comp_add_right (f:=fun y:ℝ=>|w y-w t|) (a:= -(r*L)) (b:=r*L) t
  have HM:=intervalIntegral.integral_comp_mul_left (f:=fun y:ℝ=>|w (y+t)-w t|) (a:= -L) (b:=L) hr.ne'
  simp only [Real.norm_eq_abs,smul_eq_mul,mul_neg,neg_mul] at *
  have HInt:(∫ x in (-L)..L,|w (t+r*x)-w t|)=r⁻¹*(∫ x in (t-r*L)..(t+r*L),|w x-w t|) := by
    rw [show (fun x:ℝ=>|w (t+r*x)-w t|)=(fun x=>|w (r*x+t)-w t|) from by funext x;rw [add_comm t]]
    rw [HM,HE]
    simp only [neg_add_eq_sub,add_comm (r*L) t]
  rw [HInt]
  have hEq:t+r*L-(t-r*L)=2*r*L:=by ring
  rw [hEq]
  field_simp [hr.ne',hL.ne']
  <;> ring

#print axioms ae_scaled_density_L1
end SemidiskPhysical
