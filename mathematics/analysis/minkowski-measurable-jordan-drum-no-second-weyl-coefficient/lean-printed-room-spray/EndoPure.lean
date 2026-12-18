import EndoStrict
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace EndoSpray
local notation "vpos" => volume.restrict (Ioi (0:ℝ))

theorem strict_pure_profiles {D : ℝ} (hD : 1 < D) :
    0 < ∫ t, (pairA (t^(-2/D)) - pairB (t^(-2/D))) ∂vpos := by
  let s := D/2
  let p := -2/D
  have hD' : 0 < D := by linarith
  have hp : p < 0 := div_neg_of_neg_of_pos (by norm_num) hD'
  have hM := strict_mellin_separation s (by dsimp [s]; linarith)
  have h := integral_comp_rpow_Ioi (fun v => (pairA v-pairB v)*v^(-s-1)) hp.ne
  have heq :
      (∫ t, (|p| * t^(p-1)) • ((pairA (t^p)-pairB (t^p))*(t^p)^(-s-1)) ∂vpos) =
      |p| * ∫ t, (pairA (t^p)-pairB (t^p)) ∂vpos := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht' : 0 < t := ht
    have hpow : t^(p-1)*(t^p)^(-s-1)=1 := by
      rw [← Real.rpow_mul ht'.le, ← Real.rpow_add ht']
      have he : p - 1 + p*(-s-1)=0 := by dsimp [p,s]; field_simp; ring
      rw [he, Real.rpow_zero]
    change (|p| * t^(p-1)) • ((pairA (t^p)-pairB (t^p))*(t^p)^(-s-1)) = |p| * (pairA (t^p)-pairB (t^p))
    rw [smul_eq_mul,show |p| *t^(p-1)*((pairA (t^p)-pairB (t^p))*(t^p)^(-s-1)) =
      |p| *(pairA (t^p)-pairB (t^p))*(t^(p-1)*(t^p)^(-s-1)) by ring,hpow,mul_one]
  change 0 < ∫ t, (pairA (t^p)-pairB (t^p)) ∂vpos
  rw [← h,heq] at hM
  exact pos_of_mul_pos_right hM (abs_nonneg p)

#print axioms strict_pure_profiles
