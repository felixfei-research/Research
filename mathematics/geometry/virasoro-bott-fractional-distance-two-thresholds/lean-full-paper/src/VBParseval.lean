import VBInterpolationSplit
import PeriodicFourier
open Set Function Filter MeasureTheory AddCircle
open scoped BigOperators ENNReal Topology ContDiff
noncomputable section
namespace VirasoroFull
open VirasoroCollapse
local instance : Fact (0<period) := ⟨period_pos⟩

def vbProfile (f : ℝ→ℂ) (hc : Continuous f) (hp : Periodic f period) : C(AddCircle period,ℂ) :=
  ⟨hp.lift,isQuotientMap_quotient_mk'.continuous_iff.mpr (by simpa only [comp_def,Periodic.lift_coe] using hc)⟩

theorem vb_profile_coe {f : ℝ→ℂ} (hc : Continuous f) (hp : Periodic f period) (x : ℝ) :
    vbProfile f hc hp (x:AddCircle period)=f x := hp.lift_coe x

theorem vb_profile_coeff {f : ℝ→ℂ} (hc : Continuous f) (hp : Periodic f period) (k : ℤ) :
    fourierCoeff (vbProfile f hc hp) k=coeff f k := by
  rw [← VirasoroCritical.circleFourier_eq_haar]
  simp_rw [vb_profile_coe hc hp]
  rfl

def vbL2 (f : ℝ→ℂ) : ℝ := (∫ x in (0:ℝ)..period, ‖f x‖^2)/period

theorem vb_L2_nonneg (f : ℝ→ℂ) : 0≤vbL2 f :=
  div_nonneg (intervalIntegral.integral_nonneg period_pos.le (fun _ _=>sq_nonneg _)) period_pos.le

theorem vb_parseval {f : ℝ→ℂ} (hc : Continuous f) (hp : Periodic f period) :
    Summable (fun k=>‖coeff f k‖^2) ∧ (∑' k, ‖coeff f k‖^2)=vbL2 f := by
  let F := vbProfile f hc hp
  let U := ContinuousMap.toLp (E:=ℂ) 2 haarAddCircle ℂ F
  have hC (k : ℤ) : fourierCoeff U k=coeff f k :=
    (fourierCoeff_toLp F k).trans (vb_profile_coeff hc hp k)
  have hs := (lp.memℓp (fourierBasis.repr U)).summable (by norm_num : 0<(2:ℝ≥0∞).toReal)
  have hs' : Summable (fun k : ℤ=>‖fourierBasis.repr U k‖^2) := by simpa using hs
  simp_rw [fourierBasis_repr,hC] at hs'
  refine ⟨hs',?_⟩
  rw [← show (fun k=>‖fourierCoeff U k‖^2)=(fun k=>‖coeff f k‖^2) from funext fun k=>by rw [hC],
    tsum_sq_fourierCoeff]
  have hAE := ContinuousMap.coeFn_toAEEqFun haarAddCircle F
  have hInt : (∫ x : AddCircle period, ‖U x‖^2 ∂haarAddCircle) = ∫ x : AddCircle period, ‖F x‖^2 ∂haarAddCircle := by
    apply integral_congr_ae
    filter_upwards [hAE] with x hx
    change ‖U x‖^2=‖F x‖^2
    rw [show U x=F x from hx]
  rw [hInt]
  have H := AddCircle.integral_preimage period (0:ℝ) (fun x : AddCircle period=>‖F x‖^2)
  rw [zero_add, AddCircle.volume_eq_smul_haarAddCircle,integral_smul_measure,ENNReal.toReal_ofReal period_pos.le,smul_eq_mul] at H
  have hF (x : ℝ) : F (x:AddCircle period)=f x := vb_profile_coe hc hp x
  simp_rw [hF] at H
  unfold vbL2
  rw [intervalIntegral.integral_of_le period_pos.le,H]
  field_simp [period_pos.ne']

theorem vb_parseval_ennreal {f : ℝ→ℂ} (hc : Continuous f) (hp : Periodic f period) :
    normSq 0 f=ENNReal.ofReal (vbL2 f) := by
  unfold normSq
  simp only [coeffWeight,Real.rpow_zero,one_mul]
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) (vb_parseval hc hp).1,(vb_parseval hc hp).2]

#print axioms vb_parseval
#print axioms vb_parseval_ennreal
end VirasoroFull
