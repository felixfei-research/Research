import LuRowlettActualHarmonicMollification
import Mathlib.Analysis.Complex.Harmonic.MeanValue
open MeasureTheory Filter Set Real Metric ENNReal InnerProductSpace
open scoped Topology InnerProductSpace ENNReal Convolution
namespace LuRowlettLogPotential
noncomputable section

theorem circleMapPolar (x:ℂ) (r θ:ℝ) : circleMap x r θ=x+polarPoint r θ := by
  simp [circleMap,polarPoint,Complex.polarCoord_symm_apply,Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin]

theorem actualHarmonicAngleIntegral (H:ℂ→ℝ) (x:ℂ) (r:ℝ) (hr:0≤r)
    (hh:HarmonicOnNhd H (closedBall x r)) :
    (∫ θ in Ioo (-Real.pi) Real.pi,H (x+polarPoint r θ))=2*Real.pi*H x := by
  have hc:circleAverage H x r=H x:=HarmonicOnNhd.circleAverage_eq (by simpa [abs_of_nonneg hr] using hh)
  rw [circleAverage_eq_integral_add (-Real.pi),smul_eq_mul] at hc
  rw [intervalIntegral.integral_comp_add_right (fun θ=>H (circleMap x r θ)) (-Real.pi)] at hc
  rw [show (0:ℝ)+ -Real.pi= -Real.pi by ring,show 2*Real.pi+ -Real.pi=Real.pi by ring] at hc
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),integral_Ioc_eq_integral_Ioo] at hc
  simp_rw [circleMapPolar] at hc
  have hp:2*Real.pi≠0:=by positivity
  exact (inv_mul_eq_iff_eq_mul₀ hp).mp hc

def polarWeightedIntegrand (H:ℂ→ℝ) (x:ℂ) (q:ℝ→ℝ) (p:ℝ×ℝ):ℝ :=
  p.1*q p.1*H (x+polarPoint p.1 p.2)

theorem polarWeightedIntegrandContinuous (H:ℂ→ℝ) (x:ℂ) (q:ℝ→ℝ)
    (hH:Continuous H) (hq:Continuous q):Continuous (polarWeightedIntegrand H x q):=by
  have hp:Continuous (fun p:ℝ×ℝ=>polarPoint p.1 p.2):=by
    simp only [polarPoint,Complex.polarCoord_symm_apply]
    fun_prop
  unfold polarWeightedIntegrand
  exact (continuous_fst.mul (hq.comp continuous_fst)).mul (hH.comp (continuous_const.add hp))

theorem actualRadialWeightedIntegral (H:ℂ→ℝ) (x:ℂ) (q:ℝ→ℝ) (R:ℝ)
    (hH:Continuous H) (hq:Continuous q) (hR:0<R) (hz:∀ r≥R,q r=0) :
    (∫ z:ℂ,q ‖z‖*H (x+z))=
      ∫ r in Ioo 0 R,r*q r*(∫ θ in Ioo (-Real.pi) Real.pi,H (x+polarPoint r θ)) := by
  rw [←Complex.integral_comp_polarCoord_symm]
  have he:(∫ p in polarCoord.target,p.1 • (q ‖Complex.polarCoord.symm p‖*H (x+Complex.polarCoord.symm p)))=
      ∫ p in polarCoord.target,polarWeightedIntegrand H x q p := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem polarCoord.open_target.measurableSet] with p hp
    have hr:0<p.1:=by rw [polarCoord_target] at hp; exact hp.1
    simp [polarWeightedIntegrand,polarPoint,abs_of_pos hr,smul_eq_mul,mul_assoc]
  rw [he,polarCoord_target]
  have hs:Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi ⊆ Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi:=
    prod_mono Ioo_subset_Ioi_self (subset_refl _)
  rw [setIntegral_eq_of_subset_of_ae_diff_eq_zero (measurableSet_Ioi.prod measurableSet_Ioo).nullMeasurableSet hs
    (Eventually.of_forall (fun p hp=>by
      have hr:R≤p.1:=by
        by_contra! hn
        exact hp.2 ⟨⟨hp.1.1,hn⟩,hp.1.2⟩
      simp [polarWeightedIntegrand,hz p.1 hr]))]
  change (∫ p in Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi,polarWeightedIntegrand H x q p ∂((volume:Measure ℝ).prod volume))=_
  rw [←Measure.prod_restrict]
  have hI:IntegrableOn (polarWeightedIntegrand H x q) (Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi) volume:=
    (ContinuousOn.integrableOn_compact (K:=Icc 0 R ×ˢ Icc (-Real.pi) Real.pi) (isCompact_Icc.prod isCompact_Icc)
      (polarWeightedIntegrandContinuous H x q hH hq).continuousOn).mono_set (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hi:Integrable (polarWeightedIntegrand H x q)
      ((volume.restrict (Ioo 0 R)).prod (volume.restrict (Ioo (-Real.pi) Real.pi))):=by
    rwa [Measure.prod_restrict]
  rw [integral_prod _ hi]
  simp only [polarWeightedIntegrand,integral_const_mul]

/-- The exact polar/circle average proof gives the convolution mean identity
for every continuous radial compactly supported kernel, and does not assume
a disk-average or harmonic-smoothing theorem. -/
theorem actualHarmonicRadialMean (H:ℂ→ℝ) (x:ℂ) (q:ℝ→ℝ) (R:ℝ)
    (hH:Continuous H) (hq:Continuous q) (hR:0<R) (hz:∀ r≥R,q r=0)
    (hh:HarmonicOnNhd H (closedBall x R)) :
    (∫ z:ℂ,q ‖z‖*H (x+z))=H x*(∫ z:ℂ,q ‖z‖) := by
  rw [actualRadialWeightedIntegral H x q R hH hq hR hz]
  have h1: (∫ z:ℂ,q ‖z‖)=∫ r in Ioo 0 R,r*q r*(2*Real.pi):=by
    have he:=actualRadialWeightedIntegral (fun _=>1) x q R continuous_const hq hR hz
    simp only [mul_one] at he
    rw [he]
    apply integral_congr_ae
    filter_upwards with r
    congr 1
    rw [integral_const,smul_eq_mul,mul_one,measureReal_restrict_apply MeasurableSet.univ,univ_inter]
    rw [Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
    ring
  rw [h1,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  rw [actualHarmonicAngleIntegral H x r hr.1.le (hh.mono (closedBall_subset_closedBall hr.2.le))]
  ring

#print axioms actualHarmonicAngleIntegral
#print axioms actualHarmonicRadialMean
end
end LuRowlettLogPotential
