import TFIMCollectiveCasimir
namespace SignedTFIM
open scoped BigOperators

variable {N : Type*} [Fintype N] [DecidableEq N]

noncomputable def spinWalshPhase (s τ : N → Bool) : ℝ :=
  ∏ i, if τ i then spinZ s i else 1

theorem spinWalshPhase_sq (s τ : N → Bool) : (spinWalshPhase s τ)^2 = 1 := by
  unfold spinWalshPhase
  rw [← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro i _
  unfold spinZ
  cases h : τ i <;> cases h' : s i <;> simp [h,h']

theorem spinWalshPhase_flip_first (s τ : N → Bool) (i : N) :
    spinWalshPhase (flipSite i s) τ = (if τ i then -1 else 1)*spinWalshPhase s τ := by
  unfold spinWalshPhase
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hTail :
      (∏ a ∈ Finset.univ.erase i, if τ a then spinZ (flipSite i s) a else 1) =
      ∏ a ∈ Finset.univ.erase i, if τ a then spinZ s a else 1 := by
    apply Finset.prod_congr rfl
    intro a ha
    rw [spinZ_flip_other i a (Finset.mem_erase.mp ha).1]
  rw [hTail,spinZ_flip_same]
  cases ht : τ i <;> simp [ht] <;> ring

theorem spinWalshPhase_flip_second (s τ : N → Bool) (i : N) :
    spinWalshPhase s (flipSite i τ) = spinZ s i * spinWalshPhase s τ := by
  unfold spinWalshPhase
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hTail :
      (∏ a ∈ Finset.univ.erase i, if (flipSite i τ) a then spinZ s a else 1) =
      ∏ a ∈ Finset.univ.erase i, if τ a then spinZ s a else 1 := by
    apply Finset.prod_congr rfl
    intro a ha
    simp [flipSite,(Finset.mem_erase.mp ha).1]
  rw [hTail]
  simp only [flipSite,Function.update_self]
  unfold spinZ
  cases ht : τ i <;> cases hs : s i <;> simp [ht,hs]

theorem spinWalshPhase_orthogonality (τ υ : N → Bool) :
    (∑ s, spinWalshPhase s τ*spinWalshPhase s υ) =
      if τ=υ then (Fintype.card (N → Bool):ℝ) else 0 := by
  by_cases h : τ=υ
  · subst υ
    simp only [if_true,← pow_two,spinWalshPhase_sq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  · rw [if_neg h]
    obtain ⟨i,hi⟩ : ∃ i, τ i ≠ υ i := by
      by_contra! hn
      exact h (funext hn)
    have hFlip := Fintype.sum_equiv (flipSiteEquiv i)
      (fun s => spinWalshPhase (flipSite i s) τ * spinWalshPhase (flipSite i s) υ)
      (fun s => spinWalshPhase s τ * spinWalshPhase s υ) (fun _ => rfl)
    have hh (s : N → Bool) : spinWalshPhase (flipSite i s) τ * spinWalshPhase (flipSite i s) υ =
        -(spinWalshPhase s τ*spinWalshPhase s υ) := by
      rw [spinWalshPhase_flip_first,spinWalshPhase_flip_first]
      cases hτ : τ i <;> cases hυ : υ i <;> simp_all
    simp only [hh,Finset.sum_neg_distrib] at hFlip
    linarith

noncomputable def spinWalshTransform (v : (N → Bool) → ℝ) (s : N → Bool) :=
  (Real.sqrt (Fintype.card (N → Bool):ℝ))⁻¹ * ∑ τ, spinWalshPhase s τ*v τ

theorem spinWalshTransform_isometry (v w : (N → Bool) → ℝ) :
    collectiveDot (spinWalshTransform v) (spinWalshTransform w) = collectiveDot v w := by
  let C := (Fintype.card (N → Bool):ℝ)
  let d := (Real.sqrt C)⁻¹
  have hC : 0 < C := by unfold C; exact_mod_cast Fintype.card_pos
  have hd : d*d*C=1 := by
    unfold d
    rw [← mul_inv_rev,← pow_two,Real.sq_sqrt hC.le,inv_mul_cancel₀ hC.ne']
  have he (s : N → Bool) :
      spinWalshTransform v s*spinWalshTransform w s =
        (d*d)*∑ τ, ∑ υ, (v τ*w υ)*(spinWalshPhase s τ*spinWalshPhase s υ) := by
    unfold spinWalshTransform
    change (d*∑ τ, spinWalshPhase s τ*v τ)*(d*∑ υ, spinWalshPhase s υ*w υ) = _
    rw [mul_mul_mul_comm d _ d _,Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro τ _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  unfold collectiveDot
  simp_rw [he,← Finset.mul_sum]
  have hSum :
      (∑ s : N → Bool, ∑ τ : N → Bool, ∑ υ : N → Bool, (v τ*w υ)*(spinWalshPhase s τ*spinWalshPhase s υ)) =
      C*∑ τ, v τ*w τ := by
    rw [Finset.sum_comm]
    have hSwap (τ : N → Bool) :
        (∑ s : N → Bool, ∑ υ : N → Bool,(v τ*w υ)*(spinWalshPhase s τ*spinWalshPhase s υ)) =
        ∑ υ : N → Bool, ∑ s : N → Bool,(v τ*w υ)*(spinWalshPhase s τ*spinWalshPhase s υ) :=
      Finset.sum_comm
    simp_rw [hSwap]
    simp only [← Finset.mul_sum,spinWalshPhase_orthogonality,mul_ite,mul_zero,Finset.sum_ite_eq,
      Finset.mem_univ,if_true]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  rw [hSum,← mul_assoc,hd,one_mul]

#print axioms spinWalshTransform_isometry

theorem spinWalshTransform_pauliZ (i : N) (v : (N → Bool) → ℝ) :
    pauliZReal i (spinWalshTransform v) = spinWalshTransform (pauliXReal i v) := by
  funext s
  unfold pauliZReal pauliXReal spinWalshTransform
  have hS :
      (∑ τ, spinWalshPhase s τ*v (flipSite i τ)) =
        ∑ τ, spinWalshPhase s (flipSite i τ)*v τ := by
    apply Fintype.sum_equiv (flipSiteEquiv i)
    intro τ
    change spinWalshPhase s τ*v (flipSite i τ) =
      spinWalshPhase s (flipSite i (flipSite i τ))*v (flipSite i τ)
    rw [flipSite_involutive]
  rw [hS]
  simp_rw [spinWalshPhase_flip_second, mul_assoc,← Finset.mul_sum]
  ring

theorem spinWalshTransform_pauliX (i : N) (v : (N → Bool) → ℝ) :
    pauliXReal i (spinWalshTransform v) =
      spinWalshTransform (fun τ => (if τ i then -1 else 1)*v τ) := by
  funext s
  unfold pauliXReal spinWalshTransform
  simp_rw [spinWalshPhase_flip_first]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem spinWalshTransform_collectSites (T : N → ((N → Bool) → ℝ) → ((N → Bool) → ℝ))
    (v : (N → Bool) → ℝ) :
    spinWalshTransform (collectSites T v) =
      fun s => ∑ i, spinWalshTransform (T i v) s := by
  funext s
  unfold spinWalshTransform collectSites
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]

def excitationLayer (τ : N → Bool) : ℕ :=
  (Finset.univ.filter (fun i => τ i = true)).card

theorem spinWalshTransform_collectiveX_layer (v : (N → Bool) → ℝ) :
    collectSites pauliXReal (spinWalshTransform v) =
      spinWalshTransform (fun τ => ((Fintype.card N:ℝ)-2*(excitationLayer τ:ℝ))*v τ) := by
  let T := fun i (w : (N → Bool) → ℝ) τ => (if τ i then (-1:ℝ) else 1)*w τ
  have hT : collectSites T v =
    fun τ => ((Fintype.card N:ℝ)-2*(excitationLayer τ:ℝ))*v τ := by
    funext τ
    unfold collectSites T
    rw [← Finset.sum_mul]
    congr 1
    have he (i : N) : (if τ i then (-1:ℝ) else 1) = 1-(if τ i then 2 else 0) := by cases τ i <;> norm_num
    simp only [he,Finset.sum_sub_distrib,Finset.sum_ite,Finset.sum_const,Finset.sum_const_zero,
      Finset.card_univ,nsmul_eq_mul,Finset.filter_mem_eq_inter,Finset.univ_inter,mul_one,excitationLayer]
    ring
  rw [← hT,spinWalshTransform_collectSites]
  funext s
  unfold collectSites
  exact Finset.sum_congr rfl (fun i _ => congrFun (spinWalshTransform_pauliX i v) s)

#print axioms spinWalshTransform_collectiveX_layer

theorem spinWalshTransform_collectiveZ_flip (v : (N → Bool) → ℝ) :
    collectSites pauliZReal (spinWalshTransform v) =
      spinWalshTransform (collectSites pauliXReal v) := by
  rw [spinWalshTransform_collectSites]
  funext s
  unfold collectSites
  exact Finset.sum_congr rfl (fun i _ => congrFun (spinWalshTransform_pauliZ i v) s)

#print axioms spinWalshTransform_collectiveZ_flip
end SignedTFIM
