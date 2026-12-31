import BaurActualExplicitPlaneWitness
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Function.L2Space

/-! Actual square integrability of the three modes and their physical
magnetic directional derivatives on the annulus. The computed Bochner
mass and energy integrals are both strictly positive, so the use of those
integrals cannot rely on the undefined-integral convention. This is
the L² regularity of the classical fields; the weak Dirichlet boundary
condition is a separate theorem. -/
set_option maxHeartbeats 7000000
noncomputable section
open MeasureTheory Set Real Filter intervalIntegral
open scoped ComplexConjugate ENNReal
namespace BaurAnnulus

def actualExplicitAnnulus (B:ℝ):Set ℂ:=
  actualAnnulus (actualRadius B a) (actualRadius B b)
def actualExplicitMeasure (B:ℝ):Measure ℂ:=
  volume.restrict (actualExplicitAnnulus B)

theorem actual_explicit_annulus_measurable (B:ℝ):MeasurableSet (actualExplicitAnnulus B):=
  actual_annulus_measurable _ _

theorem actual_explicit_radial_energy_pos (B:ℝ) (hB:0<B) (m:Fin 3):
    0<actualExplicitRadialEnergy B m:=by
  have hN:0<actualExplicitRadialNorm B m:=(actual_explicit_physical_radial_strict B hB m).1
  by_cases hm:(m:ℕ)=0
  · rw [hm] at hN ⊢
    have h:=actual_explicit_log_energy_norm B hB
    rw [h.1] at hN
    rw [h.2]
    have hq1:0≤∫ x in a..1,qDensity 0 logEta logD x:=by
      apply intervalIntegral.integral_nonneg a_lt_one.le
      intro x hx
      unfold qDensity p
      have hp:=a_pos.trans_le hx.1
      positivity
    have hq2:0≤∫ x in 1..b,qDensity 0 (fun _=>1) (fun _=>0) x:=by
      apply intervalIntegral.integral_nonneg (by linarith [b_bounds.1])
      intro x hx
      unfold qDensity p
      have hp:=zero_lt_one.trans_le hx.1
      positivity
    have hfac:0<((2/B)^0/B):=by positivity
    have hn':0<∫ x in Icc a b,nDensity 0 eta0 x:=pos_of_mul_pos_right hN hfac.le
    positivity
  · have h:=actual_explicit_tail_energy_norm B hB (m:ℕ) hm
    rw [h.1] at hN
    rw [h.2]
    have hq:0≤∫ x in Icc a b,qDensity m etaTail tailD x:=by
      apply setIntegral_nonneg measurableSet_Icc
      intro x hx
      unfold qDensity p
      have hp:=a_pos.trans_le hx.1
      positivity
    have hfac:0<((2/B)^(m:ℕ)/B):=by positivity
    have hn':0<∫ x in Icc a b,nDensity m etaTail x:=pos_of_mul_pos_right hN hfac.le
    positivity

theorem actual_explicit_plane_energy_pos (B:ℝ) (hB:0<B) (m:Fin 3):
    0<∫ z,actualMagneticEnergyDensity B (actualExplicitPlaneMode B m) z ∂actualExplicitMeasure B:=by
  change 0<∫ z in actualAnnulus (actualRadius B a) (actualRadius B b),
    actualMagneticEnergyDensity B (actualExplicitPlaneMode B m) z
  rw [(actual_explicit_plane_mass_energy B hB m).2]
  exact mul_pos (by positivity) (actual_explicit_radial_energy_pos B hB m)

theorem actual_explicit_eta_measurable (m:ℕ):Measurable (actualExplicitEta m):=by
  by_cases hm:m=0
  · rw [actualExplicitEta,if_pos hm]
    unfold eta0
    exact measurable_const.min ((Real.measurable_log.comp (measurable_id.div_const a)).div_const L)
  · rw [actualExplicitEta,if_neg hm]
    unfold etaTail
    exact measurable_const.sub (measurable_const.div measurable_id)

theorem actual_explicit_radial_measurable (B:ℝ) (m:ℕ):Measurable (actualExplicitU B m):=by
  have hG:Measurable (actualG B m):=by unfold actualG; fun_prop
  have hX:Measurable (actualX B):=by unfold actualX; fun_prop
  have hh:Measurable h:=h_continuous.measurable
  exact hG.mul ((hh.mul (actual_explicit_eta_measurable m)).comp hX)

theorem actual_explicit_mode_measurable (B:ℝ) (m:ℕ):Measurable (actualExplicitPlaneMode B m):=by
  have hP:Measurable (actualAngularPhase (m:ℤ)):=by unfold actualAngularPhase; fun_prop
  unfold actualExplicitPlaneMode actualPlaneMode
  exact (Complex.continuous_ofReal.measurable.comp ((actual_explicit_radial_measurable B m).comp measurable_norm)).mul
    (hP.comp Complex.measurable_arg)

theorem actual_magnetic_directional_measurable (B:ℝ) (f:ℂ→ℂ) (hf:Measurable f) (v:ℂ):
    Measurable (fun z=>actualMagneticDirectional B f z v):=by
  have hD:=measurable_fderiv_apply_const ℝ f v
  have hA:Measurable (fun z:ℂ=>((B/2*(z.re*v.im-z.im*v.re):ℝ):ℂ)):=by fun_prop
  unfold actualMagneticDirectional
  exact (measurable_const.mul hD).add (hA.mul hf)

theorem actual_explicit_mode_memLp (B:ℝ) (hB:0<B) (m:Fin 3):
    MemLp (actualExplicitPlaneMode B m) 2 (actualExplicitMeasure B):=by
  apply (memLp_two_iff_integrable_sq_norm (actual_explicit_mode_measurable B m).aestronglyMeasurable).mpr
  exact Integrable.of_integral_ne_zero (actual_explicit_plane_strict B hB m).1.ne'

theorem actual_explicit_energy_integrable (B:ℝ) (hB:0<B) (m:Fin 3):
    Integrable (actualMagneticEnergyDensity B (actualExplicitPlaneMode B m)) (actualExplicitMeasure B):=
  Integrable.of_integral_ne_zero (actual_explicit_plane_energy_pos B hB m).ne'

theorem actual_explicit_magnetic_memLp (B:ℝ) (hB:0<B) (m:Fin 3):
    MemLp (fun z=>actualMagneticDirectional B (actualExplicitPlaneMode B m) z 1)
        2 (actualExplicitMeasure B) ∧
    MemLp (fun z=>actualMagneticDirectional B (actualExplicitPlaneMode B m) z Complex.I)
        2 (actualExplicitMeasure B):=by
  have h1:=actual_magnetic_directional_measurable B _ (actual_explicit_mode_measurable B m) 1
  have hi:=actual_magnetic_directional_measurable B _ (actual_explicit_mode_measurable B m) Complex.I
  have he:=actual_explicit_energy_integrable B hB m
  constructor
  · apply (memLp_two_iff_integrable_sq_norm h1.aestronglyMeasurable).mpr
    apply he.mono' (h1.norm.pow_const 2).aestronglyMeasurable
    apply ae_of_all _
    intro z
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    unfold actualMagneticEnergyDensity
    linarith [sq_nonneg ‖actualMagneticDirectional B (actualExplicitPlaneMode B m) z Complex.I‖]
  · apply (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mpr
    apply he.mono' (hi.norm.pow_const 2).aestronglyMeasurable
    apply ae_of_all _
    intro z
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    unfold actualMagneticEnergyDensity
    linarith [sq_nonneg ‖actualMagneticDirectional B (actualExplicitPlaneMode B m) z 1‖]

theorem actual_plane_norm_seam_null (s:ℝ):
    ∀ᵐ z:ℂ ∂volume,‖z‖≠s:=by
  rw [ae_iff]
  change volume {z:ℂ | ¬‖z‖≠s}=0
  have hSet:{z:ℂ | ¬‖z‖≠s}=Metric.sphere (0:ℂ) s:=by
    ext z
    simp
  rw [hSet]
  exact Measure.addHaar_sphere (volume:Measure ℂ) 0 s

theorem actual_explicit_modes_differentiable_ae (B:ℝ) (hB:0<B):
    ∀ᵐ z:ℂ ∂actualExplicitMeasure B,∀ m:ℕ,DifferentiableAt ℝ (actualExplicitPlaneMode B m) z:=by
  filter_upwards [ae_restrict_mem (actual_explicit_annulus_measurable B),
    ae_restrict_of_ae (actual_plane_norm_seam_null (actualRadius B 1))] with z hz hs
  intro m
  have hr:‖z‖∈Ioo (actualRadius B a) (actualRadius B b):=hz
  have hp:0<‖z‖:=(actual_radius_positive B a hB a_pos).trans hr.1
  apply actual_plane_mode_differentiable m _ z (norm_pos_iff.mp hp)
  exact ((actual_explicit_radial_derivative B hB m ‖z‖ hr hs).ofReal_comp).differentiableAt

theorem actual_complex_conj_memLp_two {μ:Measure ℂ} {f:ℂ→ℂ} (hf:MemLp f 2 μ):
    MemLp (fun z=>(starRingEnd ℂ) (f z)) 2 μ:=by
  have hm:=Complex.conjCLE.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable
  have hm' : AEStronglyMeasurable (fun z=>(starRingEnd ℂ) (f z)) μ := hm
  apply (memLp_two_iff_integrable_sq_norm hm').mpr
  simpa only [Complex.norm_conj] using
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf

theorem actual_complex_cross_integrable {μ:Measure ℂ} {f g:ℂ→ℂ}
    (hf:MemLp f 2 μ) (hg:MemLp g 2 μ):
    Integrable (fun z=>(starRingEnd ℂ) (f z)*g z) μ:=
  (actual_complex_conj_memLp_two hf).integrable_mul hg

theorem actual_explicit_mass_cross_integrable (B:ℝ) (hB:0<B) (m n:Fin 3):
    Integrable (fun z=>(starRingEnd ℂ) (actualExplicitPlaneMode B m z)*actualExplicitPlaneMode B n z)
      (actualExplicitMeasure B):=
  actual_complex_cross_integrable (actual_explicit_mode_memLp B hB m) (actual_explicit_mode_memLp B hB n)

theorem actual_explicit_magnetic_cross_integrable (B:ℝ) (hB:0<B) (m n:Fin 3):
    Integrable (actualMagneticCross B (actualExplicitPlaneMode B m) (actualExplicitPlaneMode B n))
      (actualExplicitMeasure B):=
  (actual_complex_cross_integrable (actual_explicit_magnetic_memLp B hB m).1
      (actual_explicit_magnetic_memLp B hB n).1).add
    (actual_complex_cross_integrable (actual_explicit_magnetic_memLp B hB m).2
      (actual_explicit_magnetic_memLp B hB n).2)

#print axioms BaurAnnulus.actual_explicit_radial_energy_pos
#print axioms BaurAnnulus.actual_explicit_plane_energy_pos
#print axioms BaurAnnulus.actual_explicit_eta_measurable
#print axioms BaurAnnulus.actual_explicit_radial_measurable
#print axioms BaurAnnulus.actual_explicit_mode_measurable
#print axioms BaurAnnulus.actual_magnetic_directional_measurable
#print axioms BaurAnnulus.actual_explicit_mode_memLp
#print axioms BaurAnnulus.actual_explicit_energy_integrable
#print axioms BaurAnnulus.actual_explicit_magnetic_memLp
#print axioms BaurAnnulus.actual_plane_norm_seam_null
#print axioms BaurAnnulus.actual_explicit_modes_differentiable_ae
#print axioms BaurAnnulus.actual_complex_conj_memLp_two
#print axioms BaurAnnulus.actual_complex_cross_integrable
#print axioms BaurAnnulus.actual_explicit_mass_cross_integrable
#print axioms BaurAnnulus.actual_explicit_magnetic_cross_integrable
end BaurAnnulus
