import EndoLaplace
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Prod
open Set Filter MeasureTheory Function
open scoped Topology
noncomputable section
namespace EndoSpray
local notation "vpos" => volume.restrict (Ioi (0:ℝ))

theorem gamma_kernel (s v : ℝ) (hs : -1 < s) (hv : 0 < v) :
    Integrable (fun t => Real.exp (-(v*t))*t^s) vpos ∧
      (∫ t, Real.exp (-(v*t))*t^s ∂vpos) = Real.Gamma (s+1)*v^(-s-1) := by
  let F := fun x : ℝ => Real.exp (-x)*x^s
  have hg : 0 < s+1 := by linarith
  have hI : IntegrableOn F (Ioi 0) := by
    simpa [F] using Real.GammaIntegral_convergent hg
  have hG : Real.Gamma (s+1) = ∫ t, F t ∂vpos := by
    simpa [F] using Real.Gamma_eq_integral hg
  have hEq : (fun t => Real.exp (-(v*t))*t^s) =ᵐ[vpos]
      (fun t => v^(-s)*F (v*t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 ≤ t := ht.le
    unfold F
    rw [Real.mul_rpow hv.le ht',Real.rpow_neg hv.le]
    field_simp [(Real.rpow_pos_of_pos hv s).ne']
  have hI' : IntegrableOn (fun t => F (v*t)) (Ioi 0) := by
    apply (integrableOn_Ioi_comp_mul_left_iff F 0 hv).mpr
    simpa using hI
  constructor
  · exact (hI'.const_mul _).congr hEq.symm
  · rw [integral_congr_ae hEq,integral_const_mul,integral_comp_mul_left_Ioi F _ hv,mul_zero,← hG,
      Real.rpow_sub hv,Real.rpow_one,smul_eq_mul]
    ring

set_option maxHeartbeats 500000 in
/-- A positive Laplace transform certifies a positive integral against the corresponding
negative power, with Fubini justified by the absolute weighted count bound. -/
theorem mellin_pos_of_laplace (g : ℝ → ℝ) (hg : Measurable g) (s : ℝ) (hs : -1 < s)
    (hweight : Integrable (fun v => g v * v^(-s-1)) vpos)
    (hLap : ∀ t > 0, 0 < ∫ v, g v * Real.exp (-t*v) ∂vpos) :
    0 < ∫ v, g v * v^(-s-1) ∂vpos := by
  let K := fun v t : ℝ => g v*(Real.exp (-(v*t))*t^s)
  have hmeas : Measurable (uncurry K) := by
    change Measurable (fun x : ℝ × ℝ => g x.1 * (Real.exp (-(x.1*x.2))*x.2^s))
    exact (hg.comp measurable_fst).mul ((Real.measurable_exp.comp (measurable_fst.mul measurable_snd).neg).mul
      (measurable_snd.pow_const _))
  have hnorm : (fun v => ∫ t, ‖K v t‖ ∂vpos) =ᵐ[vpos]
      (fun v => Real.Gamma (s+1) * ‖g v * v^(-s-1)‖) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have he : (fun t => ‖K v t‖) =ᵐ[vpos]
        (fun t => ‖g v‖*(Real.exp (-(v*t))*t^s)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 ≤ t := ht.le
      simp [K,norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg ht' _)]
    rw [integral_congr_ae he,integral_const_mul,(gamma_kernel s v hs hv).2,norm_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg hv.le _)]
    ring
  have hInner : ∀ᵐ v ∂vpos, Integrable (fun t => K v t) vpos := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    change Integrable (fun t => g v*(Real.exp (-(v*t))*t^s)) vpos
    exact (gamma_kernel s v hs hv).1.const_mul (g v)
  have hOuter : Integrable (fun v => ∫ t, ‖K v t‖ ∂vpos) vpos :=
    (hweight.norm.const_mul (Real.Gamma (s+1))).congr hnorm.symm
  have hK : Integrable (uncurry K) ((vpos).prod vpos) :=
    (integrable_prod_iff (μ:=vpos) (ν:=vpos) (f:=uncurry K) hmeas.aestronglyMeasurable).2
      ⟨hInner,hOuter⟩
  have hSwap := integral_integral_swap (f:=K) hK
  have hL : (fun v => ∫ t, K v t ∂vpos) =ᵐ[vpos]
      (fun v => Real.Gamma (s+1)*(g v*v^(-s-1))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    simp only [K,integral_const_mul,(gamma_kernel s v hs hv).2]
    ring
  let G := fun t => ∫ v, K v t ∂vpos
  have hG (t : ℝ) (ht : 0 < t) : 0 < G t := by
    have hEq : (fun v => K v t) = fun v => t^s*(g v*Real.exp (-t*v)) := by
      funext v; unfold K; rw [mul_comm v t]; ring
    dsimp [G]
    rw [hEq,integral_const_mul]
    exact mul_pos (Real.rpow_pos_of_pos ht _) (hLap t ht)
  have hGint : Integrable G vpos := hK.swap.integral_prod_left
  have hgInt : 0 < ∫ t, G t ∂vpos := by
    apply (integral_pos_iff_support_of_nonneg_ae ?_ hGint).2
    · have hp : Ioi (0:ℝ) ⊆ support G := fun t ht => (hG t ht).ne'
      have hh : vpos (Ioi (0:ℝ)) ≠ 0 := by simp [Measure.restrict_apply measurableSet_Ioi]
      exact pos_iff_ne_zero.mpr (fun h => hh (le_antisymm (h ▸ measure_mono hp) bot_le))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (hG t ht).le
  rw [integral_congr_ae hL, integral_const_mul] at hSwap
  rw [← hSwap] at hgInt
  exact pos_of_mul_pos_right hgInt (Real.Gamma_pos_of_pos (by linarith : 0 < s+1)).le

#print axioms mellin_pos_of_laplace
