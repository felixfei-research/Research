import SemidiskAngularStart
import SemidiskLipschitzFTC
import Mathlib.Analysis.Calculus.ParametricIntegral

noncomputable section
namespace SemidiskModel
open Set Filter MeasureTheory Metric
open scoped Topology NNReal

def valuePolar (U : Point→ℝ) (r θ : ℝ) := U (r*Real.cos θ,r*Real.sin θ)

def radialDerivativeMoment (D : ℝ→ℝ→ℝ) (r : ℝ) :=
  ∫ θ in Ioo (0:ℝ) Real.pi,D r θ*Real.sin θ

theorem actual_radial_moment_derivative (U : Point→ℝ) {C : ℝ≥0}
    (hU : LipschitzWith C U) (D : ℝ→ℝ→ℝ) (r : ℝ)
    (hm : Measurable (D r))
    (hd : ∀ᵐ θ ∂(volume.restrict (Ioo (0:ℝ) Real.pi)),
      HasDerivAt (fun t=>valuePolar U t θ) (D r θ) r) :
    HasDerivAt (angularMoment U) (radialDerivativeMoment D r) r := by
  let S := Ioo (0:ℝ) Real.pi
  let μ := volume.restrict S
  let F (x θ : ℝ) := valuePolar U x θ*Real.sin θ
  have hUC := hU.continuous
  have hCont x : Continuous (F x) := by unfold F valuePolar; fun_prop
  have hMeas : ∀ᶠ x in 𝓝 r,AEStronglyMeasurable (F x) μ :=
    Eventually.of_forall fun x=>(hCont x).aestronglyMeasurable
  have hInt : Integrable (F r) μ :=
    ((hCont r).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hLip θ : LipschitzWith C (fun x=>F x θ) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro a b
    rw [Real.dist_eq]; dsimp only [F]; rw [← sub_mul,abs_mul]
    calc
      _ ≤ |valuePolar U a θ-valuePolar U b θ| *1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) (abs_nonneg _)
      _ = dist (valuePolar U a θ) (valuePolar U b θ) := by rw [mul_one,Real.dist_eq]
      _ ≤ C*dist (a*Real.cos θ,a*Real.sin θ) (b*Real.cos θ,b*Real.sin θ) := hU.dist_le_mul _ _
      _ ≤ C*dist a b := by
        apply mul_le_mul_of_nonneg_left _ C.coe_nonneg
        rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff]
        constructor
        · rw [← sub_mul,abs_mul]
          exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg _)).trans_eq (mul_one _)
        · rw [← sub_mul,abs_mul]
          exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) (abs_nonneg _)).trans_eq (mul_one _)
  have hMs : AEStronglyMeasurable (fun θ=>D r θ*Real.sin θ) μ :=
    (hm.mul Real.continuous_sin.measurable).aestronglyMeasurable
  have hf' : ∀ᵐ θ ∂μ,HasDerivAt (fun t=>F t θ) (D r θ*Real.sin θ) r := by
    filter_upwards [hd] with θ hθ
    exact hθ.mul_const (Real.sin θ)
  exact (hasDerivAt_integral_of_dominated_loc_of_lip (bound:=fun _ : ℝ => (C:ℝ))
    (show (0:ℝ)<1 by norm_num) hMeas hInt hMs
    (Eventually.of_forall fun θ=>by simpa using (hLip θ).lipschitzOnWith)
    (integrableOn_const measure_Ioo_lt_top.ne) hf').2

theorem angular_weak_integration_by_parts (U : Point→ℝ) (r : ℝ)
    (D : ℝ→ℝ) (h0 : valuePolar U r 0=0) (hπ : valuePolar U r Real.pi=0)
    (hLip : ∃ C : ℝ≥0,LipschitzWith C (fun θ=>valuePolar U r θ*Real.cos θ))
    (hD : ∀ᵐ θ ∂(volume.restrict (Ioo (0:ℝ) Real.pi)),
      HasDerivAt (fun s=>valuePolar U r s) (D θ) θ)
    (hInt : IntegrableOn (fun θ=>D θ*Real.cos θ) (Ioo (0:ℝ) Real.pi) volume)
    (hU : Continuous U) :
    (∫ θ in Ioo (0:ℝ) Real.pi,D θ*Real.cos θ)=angularMoment U r := by
  obtain ⟨C,hC⟩ := hLip
  have H := lipschitz_integral_lineDeriv_FTC hC Real.pi_pos.le
  rw [h0,hπ,zero_mul,zero_mul,sub_self,intervalIntegral.integral_of_le Real.pi_pos.le,
    ← restrict_Ioo_eq_restrict_Ioc] at H
  have hh : ∀ᵐ θ ∂(volume.restrict (Ioo (0:ℝ) Real.pi)),
      lineDeriv ℝ (fun θ=>valuePolar U r θ*Real.cos θ) θ 1 =
        D θ*Real.cos θ-valuePolar U r θ*Real.sin θ := by
    filter_upwards [hD] with θ hz
    have hF := (hz.mul (Real.hasDerivAt_cos θ)).hasFDerivAt.hasLineDerivAt (1:ℝ)
    simpa only [ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.one_apply,smul_eq_mul,
      one_mul,mul_neg] using hF.lineDeriv
  rw [integral_congr_ae hh] at H
  have hc : Continuous (fun θ=>valuePolar U r θ*Real.sin θ) := by unfold valuePolar; fun_prop
  have hi : IntegrableOn (fun θ=>valuePolar U r θ*Real.sin θ) (Ioo (0:ℝ) Real.pi) volume :=
    (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  rw [integral_sub hInt hi] at H
  exact sub_eq_zero.1 H

#print axioms actual_radial_moment_derivative
#print axioms angular_weak_integration_by_parts
end SemidiskModel
