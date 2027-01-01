import RobinThinAxialReadout
import RobinInteriorBumps
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology ContDiff
namespace RobinFull
open RobinThin
set_option maxHeartbeats 800000
def thinTrialBump (D : ℝ) (hD : 0<D) : ContDiffBump (7*D/16) where
  rIn:=D/64
  rOut:=D/32
  rIn_pos:=by positivity
  rIn_lt_rOut:=by linarith
theorem thin_trial_bump_diff (D : ℝ) (hD : 0<D) :
    ContDiff ℝ ∞ (thinTrialBump D hD : ℝ→ℝ) := (thinTrialBump D hD).contDiff
theorem thin_trial_bump_support (D : ℝ) (hD : 0<D) {x : ℝ} (hx : thinTrialBump D hD x≠0) :
    3*D/8<x ∧ x<D/2 := by
  have h : x∈Function.support (thinTrialBump D hD : ℝ→ℝ):=hx
  rw [(thinTrialBump D hD).support_eq] at h
  change dist x (7*D/16)<D/32 at h
  rw [Real.dist_eq,abs_lt] at h
  constructor <;> linarith
theorem thin_trial_bump_inner (D : ℝ) (hD : 0<D) {x : ℝ} (hx : x∈Ioo (7*D/16-D/64) (7*D/16+D/64)) :
    thinTrialBump D hD x=1 := by
  apply (thinTrialBump D hD).one_of_mem_closedBall
  change dist x (7*D/16)≤D/64
  rw [Real.dist_eq,abs_le]
  exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
theorem thin_trial_bump_mass_pos (k : ℕ) {D : ℝ} (hD : 0<D) :
    0<∫ x,thinAxialWeight k D x*(thinTrialBump D hD x)^2 := by
  let g:ℝ→ℝ:=thinTrialBump D hD
  let a:=7*D/16-D/64
  let b:=7*D/16+D/64
  have hg : Continuous g:=(thin_trial_bump_diff D hD).continuous
  have hI:=thin_axial_bulk_readout_integrable k hD (hg.pow 2)
  have h0 (x : ℝ) : 0≤thinAxialWeight k D x*g x^2:=mul_nonneg (thin_axial_weight_nonneg k hD x) (sq_nonneg _)
  have hL (x : ℝ) (hx : x∈Ioo a b) : 1≤thinAxialWeight k D x*g x^2 := by
    have hx' : |x|<D/2 := by
      dsimp [a,b] at hx
      rw [abs_lt]
      exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
    rw [show g x=1 from thin_trial_bump_inner D hD hx,one_pow,mul_one,thinAxialWeight,indicator_of_mem (show x∈thinAxialInterval D from hx')]
    have H:=shape_bounds hD hx'.le
    have H' : 1≤4-2*(shape D x)^2 := by nlinarith [H.1,H.2,mul_nonneg H.1 (sub_nonneg.mpr H.2)]
    exact one_le_mul_of_one_le_of_one_le H' (one_le_pow₀ (by norm_num) : 1≤(2:ℝ)^k)
  have hJ : Integrable ((Ioo a b).indicator (fun _ : ℝ=>(1:ℝ))) := by
    rw [integrable_indicator_iff measurableSet_Ioo]
    exact integrableOn_const (by simp [Real.volume_Ioo])
  have hM := integral_mono hJ hI (fun x=>by
    by_cases hx : x∈Ioo a b
    · rw [indicator_of_mem hx]; exact hL x hx
    · rw [indicator_of_notMem hx]; exact h0 x)
  rw [integral_indicator measurableSet_Ioo,integral_const,Measure.real,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioo,
    ENNReal.toReal_ofReal (by dsimp [a,b]; linarith),smul_eq_mul,mul_one] at hM
  exact (show 0<b-a by dsimp [a,b]; linarith).trans_le hM
#print axioms thin_trial_bump_diff
#print axioms thin_trial_bump_support
#print axioms thin_trial_bump_inner
#print axioms thin_trial_bump_mass_pos
end RobinFull
