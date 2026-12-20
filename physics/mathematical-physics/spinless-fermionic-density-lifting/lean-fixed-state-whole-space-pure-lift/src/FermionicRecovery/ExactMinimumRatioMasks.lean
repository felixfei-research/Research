import FermionicReservoir.WeakKineticFromPairing
import Mathlib.Data.Real.Sqrt
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Exact minimum-ratio recovery masks, including the zero-root convention

The denominator-cleared relation is exact even at zero. A finite
difference of m or z is charged to a genuine difference of the root
error and one bounded defect-ratio weighted old-root difference. The
slack root is written with the complementary ratio and proved algebraic,
so no square-root-of-subtraction weak chain rule is presumed.
-/
open MeasureTheory Filter Set Function
namespace FermionicRecovery
set_option maxHeartbeats 950000

noncomputable def minimumDefectRatio (a b : ℝ) : ℝ := max (a-b) 0/a
noncomputable def minimumKeep (ε a b : ℝ) : ℝ := √(1-ε)*(1-minimumDefectRatio a b)
noncomputable def minimumLost (ε a b : ℝ) : ℝ := √(1-(minimumKeep ε a b)^2)
noncomputable def ratioSlackProfile (ε s : ℝ) : ℝ := √(ε+(1-ε)*(2*s-s^2))
noncomputable def minimumSlackRoot (ε a b : ℝ) : ℝ := b*ratioSlackProfile ε (minimumDefectRatio b a)

theorem literal_min_ratio_bounds {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ minimumDefectRatio a b ∧ minimumDefectRatio a b ≤ 1 := by
  have hM : 0 ≤ max (a-b) 0 := le_max_right _ _
  have hMa : max (a-b) 0 ≤ a := max_le (by linarith only [hb]) ha
  refine ⟨div_nonneg hM ha,?_⟩
  by_cases hA : a=0
  · simp [minimumDefectRatio,hA]
  · exact (div_le_iff₀ (lt_of_le_of_ne ha (Ne.symm hA))).mpr (by simpa only [one_mul] using hMa)

theorem literal_min_ratio_clears_denominator {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a*minimumDefectRatio a b = max (a-b) 0 := by
  by_cases h : a=0
  · subst a
    rw [zero_mul,zero_sub,max_eq_right (neg_nonpos.mpr hb)]
  · simp only [minimumDefectRatio]
    field_simp [h]

theorem literal_min_ratio_min {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a*(1-minimumDefectRatio a b) = min a b := by
  rw [mul_sub,mul_one,literal_min_ratio_clears_denominator ha hb]
  rcases le_total a b with h | h
  · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),sub_zero]
  · rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h)]
    ring

theorem literal_minimum_mask_square_identities
    {ε a b : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    minimumKeep ε a b ^ 2 + minimumLost ε a b ^ 2 = 1 ∧
      minimumSlackRoot ε a b ^ 2 + (minimumKeep ε a b)^2*a^2 = b^2 ∧
      0 ≤ minimumKeep ε a b ∧ minimumKeep ε a b ≤ 1 ∧
      0 ≤ minimumLost ε a b ∧ minimumLost ε a b ≤ 1 ∧
      0 ≤ minimumSlackRoot ε a b ∧ minimumSlackRoot ε a b ≤ b := by
  let r := minimumDefectRatio a b
  let s := minimumDefectRatio b a
  let m := minimumKeep ε a b
  let z := minimumLost ε a b
  let d := minimumSlackRoot ε a b
  have hR := literal_min_ratio_bounds ha hb
  have hS := literal_min_ratio_bounds hb ha
  have hF₀ : 0 ≤ 1-ε := sub_nonneg.mpr hε₁
  have hM₀ : 0 ≤ m := mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr hR.2)
  have hM₁ : m ≤ 1 := by
    have hSqrt : √(1-ε) ≤ 1 := (Real.sqrt_le_iff.mpr ⟨zero_le_one,by linarith only [hε]⟩)
    exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) (by linarith only [hR.1])).trans hSqrt
  have hM₂ : m^2 ≤ 1 := by
    simpa only [one_pow] using ((sq_le_sq₀ hM₀ zero_le_one).mpr hM₁)
  have hRad : 0 ≤ ε+(1-ε)*(2*s-s^2) := by
    have hS' : 0 ≤ 2*s-s^2 := by
      nlinarith only [hS.1,hS.2,show 0 ≤ s*(1-s) from mul_nonneg hS.1 (by linarith only [hS.2])]
    positivity
  have hSlack : d^2+(m^2*a^2) = b^2 := by
    have hOld : m*a = √(1-ε)*min a b := by
      unfold m minimumKeep
      rw [mul_assoc,mul_comm (1-minimumDefectRatio a b) a,literal_min_ratio_min ha hb]
    have hNew : min a b = b*(1-s) := by rw [min_comm, literal_min_ratio_min hb ha]
    change (b*√(ε+(1-ε)*(2*s-s^2)))^2 + m^2*a^2 = b^2
    rw [mul_pow,Real.sq_sqrt hRad,← mul_pow,hOld,hNew,mul_pow,Real.sq_sqrt hF₀]
    ring
  have hz : z^2 = 1-m^2 := Real.sq_sqrt (sub_nonneg.mpr hM₂)
  have hd : 0 ≤ d := mul_nonneg hb (Real.sqrt_nonneg _)
  refine ⟨by linarith only [hz],hSlack,hM₀,hM₁,Real.sqrt_nonneg _,?_,hd,?_⟩
  · apply (sq_le_sq₀ (Real.sqrt_nonneg _) zero_le_one).mp
    change z^2 ≤ (1:ℝ)^2
    rw [hz,one_pow]
    linarith only [sq_nonneg m]
  · apply (sq_le_sq₀ hd hb).mp
    nlinarith only [hSlack,mul_nonneg (sq_nonneg m) (sq_nonneg a)]

theorem literal_minimum_ratio_weighted_difference
    {a b A B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    a*|minimumDefectRatio A B-minimumDefectRatio a b| ≤
      |(A-B)-(a-b)|+minimumDefectRatio A B*|A-a| := by
  let r := minimumDefectRatio a b
  let R := minimumDefectRatio A B
  have hR := (literal_min_ratio_bounds hA hB).1
  have hrEq : a*r = max (a-b) 0 := literal_min_ratio_clears_denominator ha hb
  have hREq : A*R = max (A-B) 0 := literal_min_ratio_clears_denominator hA hB
  have hEq : a*(R-r) = (max (A-B) 0-max (a-b) 0)+(a-A)*R := by linarith only [hrEq,hREq]
  have hLip : |max (A-B) 0-max (a-b) 0| ≤ |(A-B)-(a-b)| := by
    have hId : LipschitzWith 1 (id : ℝ → ℝ) := LipschitzWith.id
    have h := (hId.max_const (0:ℝ)).dist_le_mul (A-B) (a-b)
    simpa only [id_eq,Real.dist_eq,NNReal.coe_one,one_mul] using h
  change a*|R-r| ≤ |(A-B)-(a-b)|+R*|A-a|
  have hAbs : a*|R-r| = |(max (A-B) 0-max (a-b) 0)+(a-A)*R| := by
    calc
      _ = |a*(R-r)| := by rw [abs_mul,abs_of_nonneg ha]
      _ = _ := congrArg abs hEq
  rw [hAbs]
  calc
    _ ≤ |max (A-B) 0-max (a-b) 0|+|(a-A)*R| := abs_add_le _ _
    _ ≤ _ := by
      have hProduct : |(a-A)*R| = R*|A-a| := by
        rw [abs_mul,abs_of_nonneg hR,abs_sub_comm a A]
        exact mul_comm _ _
      rw [hProduct]
      exact add_le_add_right hLip _

theorem literal_ratioSlackProfile_lipschitz
    {ε s t : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hs : s∈Icc (0:ℝ) 1) (ht : t∈Icc (0:ℝ) 1) :
    |ratioSlackProfile ε s-ratioSlackProfile ε t| ≤ |s-t|/√ε := by
  let f (x : ℝ) := ε+(1-ε)*(2*x-x^2)
  have hLo (x : ℝ) (hx : x∈Icc (0:ℝ) 1) : ε ≤ f x := by
    have h0 : 0 ≤ 2*x-x^2 := by
      nlinarith only [hx.1,hx.2,mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hε₁) h0)
  have hFs : 0 ≤ f s := hε.le.trans (hLo s hs)
  have hFt : 0 ≤ f t := hε.le.trans (hLo t ht)
  have hS : 0 < √ε := Real.sqrt_pos.mpr hε
  have hT : 0 < √(f s)+√(f t) :=
    add_pos (Real.sqrt_pos.mpr (hε.trans_le (hLo s hs))) (Real.sqrt_pos.mpr (hε.trans_le (hLo t ht)))
  have hEq : (√(f s)-√(f t))*(√(f s)+√(f t)) = (1-ε)*(s-t)*(2-s-t) := by
    calc
      _ = (√(f s))^2-(√(f t))^2 := by ring
      _ = _ := by rw [Real.sq_sqrt hFs,Real.sq_sqrt hFt]; unfold f; ring
  have hProd : |√(f s)-√(f t)| *(2*√ε) ≤ (1-ε)*|s-t| *(2-s-t) := by
    have hRoot : 2*√ε ≤ √(f s)+√(f t) := by
      linarith only [Real.sqrt_le_sqrt (hLo s hs),Real.sqrt_le_sqrt (hLo t ht)]
    have hEq' := congrArg abs hEq
    rw [abs_mul,abs_of_nonneg hT.le,abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hε₁),
      abs_of_nonneg (by linarith only [hs.2,ht.2] : 0 ≤ 2-s-t)] at hEq'
    exact (mul_le_mul_of_nonneg_left hRoot (abs_nonneg _)).trans_eq hEq'
  have hTop : (1-ε)*|s-t| *(2-s-t) ≤ 2*|s-t| := by
    calc
      _ ≤ |s-t| *2 := mul_le_mul
        (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [hε]))
        (by linarith only [hs.1,ht.1]) (by linarith only [hs.2,ht.2]) (abs_nonneg _)
      _ = _ := by ring
  apply (le_div_iff₀ hS).mpr
  change |√(f s)-√(f t)| *√ε ≤ |s-t|
  nlinarith only [hProd.trans hTop]

theorem literal_minimum_mask_values_at_zero_or_diagonal (ε a b : ℝ) :
    minimumKeep ε 0 b = √(1-ε) ∧
      minimumKeep ε a a = √(1-ε) ∧ ratioSlackProfile ε 0 = √ε := by
  simp [minimumKeep,minimumDefectRatio,ratioSlackProfile]


theorem literal_minimumLost_eq_same_ratio_profile
    {ε a b : ℝ} (hε₁ : ε ≤ 1) :
    minimumLost ε a b = ratioSlackProfile ε (minimumDefectRatio a b) := by
  unfold minimumLost minimumKeep ratioSlackProfile
  rw [mul_pow,Real.sq_sqrt (sub_nonneg.mpr hε₁)]
  congr 1
  ring

theorem literal_slack_error_weighted_difference
    {ε a b A B : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    |(minimumSlackRoot ε A B-√ε*B)-(minimumSlackRoot ε a b-√ε*b)| ≤
      ((2*minimumDefectRatio B A)*|B-b|+|(B-A)-(b-a)|)/√ε := by
  let s := minimumDefectRatio b a
  let S := minimumDefectRatio B A
  let F (t : ℝ) := ratioSlackProfile ε t - √ε
  have hs := literal_min_ratio_bounds hb ha
  have hS := literal_min_ratio_bounds hB hA
  have hεr : 0 < √ε := Real.sqrt_pos.mpr hε
  have hFs : |F S| ≤ S/√ε := by
    have h := literal_ratioSlackProfile_lipschitz hε hε₁ hS
      (show (0:ℝ)∈Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
    simpa only [F,ratioSlackProfile,zero_mul,zero_pow (by decide : (2:ℕ)≠0),sub_zero,
      mul_zero,add_zero,abs_of_nonneg hS.1] using h
  have hFD : |F S-F s| ≤ |S-s|/√ε := by
    have h := literal_ratioSlackProfile_lipschitz hε hε₁ hS hs
    have ht : F S-F s = ratioSlackProfile ε S-ratioSlackProfile ε s := by unfold F; ring
    rw [ht]
    exact h
  have hRatio := literal_minimum_ratio_weighted_difference hb ha hB hA
  have hEq : (minimumSlackRoot ε A B-√ε*B)-(minimumSlackRoot ε a b-√ε*b) =
      (B-b)*F S+b*(F S-F s) := by
    unfold minimumSlackRoot F S s
    ring
  rw [hEq]
  calc
    _ ≤ |(B-b)*F S|+|b*(F S-F s)| := abs_add_le _ _
    _ ≤ |B-b| *(S/√ε)+b*(|S-s|/√ε) := by
      rw [abs_mul,abs_mul,abs_of_nonneg hb]
      exact add_le_add (mul_le_mul_of_nonneg_left hFs (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hFD hb)
    _ = (|B-b| *S+b*|S-s|)/√ε := by
      rw [add_div,mul_div_assoc,mul_div_assoc]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hεr.le
      change |B-b| *S+b*|S-s| ≤ (2*S)*|B-b|+|(B-A)-(b-a)|
      have hc : b*|S-s| ≤ |(B-A)-(b-a)|+S*|B-b| := hRatio
      linarith only [hc]
      
theorem literal_weighted_minimum_mask_differences
    {ε a b A B : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    a*|minimumKeep ε A B-minimumKeep ε a b| ≤
      |(A-B)-(a-b)|+minimumDefectRatio A B*|A-a| ∧
    a*|minimumLost ε A B-minimumLost ε a b| ≤
      (|(A-B)-(a-b)|+minimumDefectRatio A B*|A-a|)/√ε := by
  let r := minimumDefectRatio a b
  let R := minimumDefectRatio A B
  have hRat : a*|R-r| ≤ |(A-B)-(a-b)|+R*|A-a| :=
    literal_minimum_ratio_weighted_difference ha hb hA hB
  have hK₀ : 0 ≤ √(1-ε) := Real.sqrt_nonneg _
  have hK₁ : √(1-ε) ≤ 1 := (Real.sqrt_le_iff.mpr ⟨zero_le_one,by linarith only [hε]⟩)
  have hEq : minimumKeep ε A B-minimumKeep ε a b = -(√(1-ε)*(R-r)) := by
    unfold minimumKeep r R
    ring
  constructor
  · rw [hEq,abs_neg,abs_mul,abs_of_nonneg hK₀]
    rw [mul_left_comm]
    exact (mul_le_of_le_one_left (mul_nonneg ha (abs_nonneg _)) hK₁).trans hRat
  · rw [literal_minimumLost_eq_same_ratio_profile hε₁,literal_minimumLost_eq_same_ratio_profile hε₁]
    calc
      _ ≤ a*(|R-r|/√ε) := mul_le_mul_of_nonneg_left
        (literal_ratioSlackProfile_lipschitz hε hε₁ (literal_min_ratio_bounds hA hB)
          (literal_min_ratio_bounds ha hb)) ha
      _ ≤ _ := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hRat (Real.sqrt_nonneg _)

end FermionicRecovery
