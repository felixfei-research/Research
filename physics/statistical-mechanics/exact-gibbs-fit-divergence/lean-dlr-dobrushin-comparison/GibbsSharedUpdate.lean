import GibbsJointCoin
open scoped BigOperators
open Function
namespace GibbsFit.Binary
section Push
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
noncomputable def massPush (m : X → ℝ) (T : X → Y) (y : Y) :=
  ∑ x, if T x=y then m x else 0
theorem sum_massPush (m : X → ℝ) (T : X → Y) (g : Y → ℝ) :
    (∑ y, massPush m T y*g y) = ∑ x, m x*g (T x) := by
  unfold massPush
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp [ite_mul]
end Push

section Site
variable {I : Type*} [Fintype I] [DecidableEq I]
noncomputable def sharedUpdateMass (w v : Word I → ℝ) (i : I) (m : Coupling I)
    (z : WordPair I × (Bool × Bool)) : ℝ :=
  m z.1 * jointCoin (plusKernel w i z.1.1) (plusKernel v i z.1.2) z.2.1 z.2.2
def sharedUpdate (i : I) (z : WordPair I × (Bool × Bool)) : WordPair I :=
  (update z.1.1 i z.2.1,update z.1.2 i z.2.2)
noncomputable def sharedHeatBath (w v : Word I → ℝ) (i : I) (m : Coupling I) : Coupling I :=
  massPush (sharedUpdateMass w v i m) (sharedUpdate i)
theorem gibbsHeatBath_coin (w : Word I→ℝ) (hw : ∀ x,0<w x) (i : I) (x y : Word I) :
    gibbsHeatBath w i x y = ∑ b, if update x i b=y then wordCoin (plusKernel w i x) b else 0 := by
  classical
  rw [Fintype.sum_bool]
  have hn (b : Bool) : update x i b ≠ update x i (!b) := by
    intro h
    have h' := congrArg (fun z : Word I => z i) h
    cases b <;> simp at h'
  by_cases h : agreesAway i x y
  · have h' := agreesAway_update_eq h
    cases hy : y i
    · rw [hy] at h'
      rw [← h',if_pos rfl,if_neg (show update x i true ≠ update x i false from hn true),zero_add]
      unfold gibbsHeatBath
      rw [if_pos (agreesAway_update i x false),wordCoin,plusKernel_formula,fiberMass_two_point]
      have ne : w (update x i false)+w (update x i true) ≠ 0 := (add_pos (hw _) (hw _)).ne'
      field_simp
      ring
    · rw [hy] at h'
      rw [← h',if_pos rfl,if_neg (show update x i false ≠ update x i true from hn false),add_zero]
      rfl
  · have he (b : Bool) : update x i b ≠ y := by
      rintro rfl
      exact h (agreesAway_update i x b)
    simp [gibbsHeatBath,h,he]

theorem sharedHeatBath_nonneg (w v : Word I→ℝ) (hw : ∀ x,0<w x) (hv : ∀ x,0<v x)
    (i : I) (m : Coupling I) (hm : ∀ z,0≤m z) (z : WordPair I) : 0≤sharedHeatBath w v i m z := by
  classical
  have hk (w : Word I→ℝ) (hw : ∀ x,0<w x) (x : Word I) : plusKernel w i x ∈ Set.Icc 0 1 := by
    rw [plusKernel_formula]
    refine ⟨div_nonneg (hw _).le (add_pos (hw _) (hw _)).le,?_⟩
    exact (div_le_one (add_pos (hw _) (hw _))).mpr (by linarith [hw (update x i false)])
  unfold sharedHeatBath massPush
  apply Finset.sum_nonneg
  intro a _
  by_cases h : sharedUpdate i a=z
  · rw [if_pos h]
    exact mul_nonneg (hm a.1) (jointCoin_nonneg (hk w hw _) (hk v hv _) _ _)
  · simp [h]
theorem pairedMass_expect_left (m : Coupling I) (p q : Word I→ℝ)
    (hm : hasMarginals p q m) (g : Word I → ℝ) :
    (∑ z, m z*g z.1)=∑ x, p x*g x := by
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.sum_mul,hm.1]
theorem pairedMass_expect_right (m : Coupling I) (p q : Word I→ℝ)
    (hm : hasMarginals p q m) (g : Word I → ℝ) :
    (∑ z, m z*g z.2)=∑ y, q y*g y := by
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp_rw [← Finset.sum_mul,hm.2]
theorem sharedHeatBath_expect_left (w v : Word I→ℝ) (hw : ∀ x,0<w x)
    (i : I) (m : Coupling I) (g : Word I → ℝ) :
    (∑ z, sharedHeatBath w v i m z*g z.1) =
        ∑ z, m z*(∑ x, gibbsHeatBath w i z.1 x*g x) := by
  classical
  rw [sharedHeatBath,sum_massPush,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro z _
  rw [Fintype.sum_prod_type]
  simp only [sharedUpdateMass,sharedUpdate,mul_assoc,← Finset.mul_sum]
  congr 1
  calc
    _ = ∑ a, wordCoin (plusKernel w i z.1) a * g (update z.1 i a) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [← Finset.sum_mul,jointCoin_row]
    _ = _ := by
      simp_rw [gibbsHeatBath_coin w hw,Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      simp [ite_mul]
theorem sharedHeatBath_expect_right (w v : Word I→ℝ) (hv : ∀ x,0<v x)
    (i : I) (m : Coupling I) (g : Word I → ℝ) :
    (∑ z, sharedHeatBath w v i m z*g z.2) =
        ∑ z, m z*(∑ y, gibbsHeatBath v i z.2 y*g y) := by
  classical
  rw [sharedHeatBath,sum_massPush,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro z _
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp only [sharedUpdateMass,sharedUpdate,mul_assoc,← Finset.mul_sum]
  congr 1
  calc
    _ = ∑ a, wordCoin (plusKernel v i z.2) a * g (update z.2 i a) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [← Finset.sum_mul,jointCoin_column]
    _ = _ := by
      simp_rw [gibbsHeatBath_coin v hv,Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      simp [ite_mul]
theorem hasMarginals_sharedHeatBath (w v : Word I→ℝ) (hw : ∀ x,0<w x) (hv : ∀ x,0<v x)
    (i : I) (m : Coupling I) (hm : hasMarginals w v m) :
    hasMarginals w v (sharedHeatBath w v i m) := by
  classical
  constructor
  · intro x
    have hh := sharedHeatBath_expect_left w v hw i m (fun a => if a=x then 1 else 0)
    simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ, if_true] at hh
    have hhT := pairedMass_expect_left m w v hm (fun a => gibbsHeatBath w i a x)
    change (∑ z, m z * gibbsHeatBath w i z.1 x) = _ at hhT
    rw [hhT,actual_gibbsHeatBath_weight_invariant w hw] at hh
    simpa only [Fintype.sum_prod_type,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,
      if_true,Finset.sum_comm] using hh
  · intro y
    have hh := sharedHeatBath_expect_right w v hv i m (fun b => if b=y then 1 else 0)
    simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true] at hh
    have hhT := pairedMass_expect_right m w v hm (fun b => gibbsHeatBath v i b y)
    change (∑ z, m z * gibbsHeatBath v i z.2 y) = _ at hhT
    rw [hhT,actual_gibbsHeatBath_weight_invariant v hv] at hh
    simpa only [Fintype.sum_prod_type,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,
      if_true] using hh
end Site
end GibbsFit.Binary

