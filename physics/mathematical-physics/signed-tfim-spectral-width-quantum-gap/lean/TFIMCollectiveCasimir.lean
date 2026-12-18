import TFIMFullGap
namespace SignedTFIM
open scoped InnerProductSpace
variable {N : Type*} [Fintype N] [DecidableEq N]

def swapSites (i j : N) (s : N → Bool) : N → Bool := s ∘ Equiv.swap i j

theorem swapSites_eq_flipFlip (i j : N) (hij : i ≠ j) (s : N → Bool) (h : s i ≠ s j) :
    swapSites i j s = flipSite j (flipSite i s) := by
  have hi : Bool.not (s i) = s j := by cases h1 : s i <;> cases h2 : s j <;> simp_all
  have hj : Bool.not (s j) = s i := by cases h1 : s i <;> cases h2 : s j <;> simp_all
  ext t
  by_cases ht : t=i
  · subst t
    simp [swapSites,flipSite,hij,hi]
  · by_cases ht' : t=j
    · subst t
      simp [swapSites,flipSite,ht,hij,hj]
    · simp [swapSites,flipSite,Equiv.swap_apply_of_ne_of_ne ht ht',ht,ht']

theorem swapSites_eq_self_same (i j : N) (hij : i ≠ j) (s : N → Bool) (h : s i = s j) :
    swapSites i j s = s := by
  ext t
  by_cases ht : t=i
  · subst t
    simp [swapSites,h]
  · by_cases ht' : t=j
    · subst t
      simp [swapSites,h]
    · simp [swapSites,Equiv.swap_apply_of_ne_of_ne ht ht']

theorem spinZ_flip_same (i : N) (s : N → Bool) : spinZ (flipSite i s) i = -spinZ s i := by
  cases hh : s i <;> simp [spinZ,flipSite,hh]

theorem spinZ_flip_other (i j : N) (hne : j ≠ i) (s : N → Bool) :
    spinZ (flipSite i s) j = spinZ s j := by simp [spinZ,flipSite,hne]

theorem pauli_exchange_offdiag_real (i j : N) (hij : i ≠ j) (v : (N → Bool) → ℝ) (s : N → Bool) :
    v (flipSite j (flipSite i s)) - spinZ s i * (spinZ (flipSite i s) j * v (flipSite j (flipSite i s))) +
      spinZ s i * (spinZ s j * v s) = 2*v (swapSites i j s) - v s := by
  rw [spinZ_flip_other i j hij.symm]
  by_cases he : s i = s j
  · rw [swapSites_eq_self_same i j hij s he]
    unfold spinZ
    rw [he]
    cases ht : s j <;> simp [ht] <;> ring
  · rw [swapSites_eq_flipFlip i j hij s he]
    unfold spinZ
    cases hx : s i <;> cases hy : s j <;> simp_all <;> ring

theorem pauli_exchange_diagonal_real (i : N) (v : (N → Bool) → ℝ) (s : N → Bool) :
    v (flipSite i (flipSite i s)) - spinZ s i * (spinZ (flipSite i s) i * v (flipSite i (flipSite i s))) +
      spinZ s i * (spinZ s i * v s) = 3*v s := by
  rw [flipSite_involutive i s,spinZ_flip_same]
  unfold spinZ
  cases hx : s i <;> simp [hx] <;> ring

#print axioms pauli_exchange_offdiag_real
#print axioms pauli_exchange_diagonal_real

noncomputable def pauliXReal (i : N) (v : (N → Bool) → ℝ) (s : N → Bool) :=
  v (flipSite i s)
noncomputable def pauliZReal (i : N) (v : (N → Bool) → ℝ) (s : N → Bool) :=
  spinZ s i * v s
noncomputable def pauliRReal (i : N) (v : (N → Bool) → ℝ) :=
  pauliZReal i (pauliXReal i v)

noncomputable def collectiveDot (v w : (N → Bool) → ℝ) : ℝ := ∑ s, v s*w s

def flipSiteEquiv (i : N) : (N → Bool) ≃ (N → Bool) :=
  ⟨flipSite i, flipSite i, flipSite_involutive i, flipSite_involutive i⟩

def swapSitesEquiv (i j : N) : (N → Bool) ≃ (N → Bool) :=
  Equiv.arrowCongr (Equiv.swap i j) (Equiv.refl _)

theorem collectiveDot_comm (v w : (N → Bool) → ℝ) : collectiveDot v w = collectiveDot w v := by
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem pauliXReal_adjoint (i : N) (v w : (N → Bool) → ℝ) :
    collectiveDot (pauliXReal i v) w = collectiveDot v (pauliXReal i w) := by
  unfold collectiveDot pauliXReal
  apply Fintype.sum_equiv (flipSiteEquiv i)
  intro s
  change v (flipSite i s)*w s = v (flipSite i s)*w (flipSite i (flipSite i s))
  rw [flipSite_involutive]

theorem pauliZReal_adjoint (i : N) (v w : (N → Bool) → ℝ) :
    collectiveDot (pauliZReal i v) w = collectiveDot v (pauliZReal i w) := by
  unfold collectiveDot pauliZReal
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem pauliRReal_adjoint (i : N) (v w : (N → Bool) → ℝ) :
    collectiveDot (pauliRReal i v) w = -collectiveDot v (pauliRReal i w) := by
  unfold pauliRReal pauliZReal pauliXReal collectiveDot
  rw [← Finset.sum_neg_distrib]
  apply Fintype.sum_equiv (flipSiteEquiv i)
  intro s
  change spinZ s i*v (flipSite i s)*w s =
    -(v (flipSite i s)*(spinZ (flipSite i s) i*w (flipSite i (flipSite i s))))
  rw [spinZ_flip_same,flipSite_involutive]
  ring

theorem siteSwap_dot_le (i j : N) (v : (N → Bool) → ℝ) :
    collectiveDot (v ∘ swapSites i j) v ≤ collectiveDot v v := by
  have hSq : (∑ s, (v (swapSites i j s))^2) = ∑ s, (v s)^2 := by
    apply Fintype.sum_equiv (swapSitesEquiv i j)
    intro s
    change (v (s ∘ Equiv.swap i j))^2 = (v (s ∘ (Equiv.swap i j).symm))^2
    simp
  have H : (∑ s, 2*(v (swapSites i j s)*v s)) ≤
      (∑ s, ((v (swapSites i j s))^2+(v s)^2)) :=
    Finset.sum_le_sum (fun s _ => by nlinarith [sq_nonneg (v (swapSites i j s)-v s)])
  rw [← Finset.mul_sum, Finset.sum_add_distrib,hSq] at H
  unfold collectiveDot
  simp only [pow_two] at H
  simp only [Function.comp_apply]
  linarith

theorem casimir_pair_dot_le (i j : N) (v : (N → Bool) → ℝ) :
    collectiveDot (pauliXReal i (pauliXReal j v)) v -
    collectiveDot (pauliRReal i (pauliRReal j v)) v +
    collectiveDot (pauliZReal i (pauliZReal j v)) v ≤ (if i=j then 3 else 1)*collectiveDot v v := by
  have hEq :
      collectiveDot (pauliXReal i (pauliXReal j v)) v -
      collectiveDot (pauliRReal i (pauliRReal j v)) v +
      collectiveDot (pauliZReal i (pauliZReal j v)) v =
       ∑ s, ((pauliXReal i (pauliXReal j v) s - pauliRReal i (pauliRReal j v) s +
          pauliZReal i (pauliZReal j v) s)*v s) := by
    simp only [collectiveDot, add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [hEq]
  by_cases he : i=j
  · subst j
    simp only [if_true]
    have hh (s : N → Bool) : pauliXReal i (pauliXReal i v) s - pauliRReal i (pauliRReal i v) s +
        pauliZReal i (pauliZReal i v) s = 3*v s := pauli_exchange_diagonal_real i v s
    simp_rw [hh,mul_assoc,← Finset.mul_sum]
    rfl
  · simp only [if_neg he,one_mul]
    have hh (s : N → Bool) : pauliXReal i (pauliXReal j v) s - pauliRReal i (pauliRReal j v) s +
        pauliZReal i (pauliZReal j v) s = 2*v (swapSites i j s) - v s :=
      pauli_exchange_offdiag_real i j he v s
    simp_rw [hh,sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum]
    have H := siteSwap_dot_le i j v
    unfold collectiveDot at H ⊢
    simp only [Function.comp_apply] at H
    linarith

#print axioms casimir_pair_dot_le

noncomputable def collectSites (T : N → ((N → Bool) → ℝ) → ((N → Bool) → ℝ))
    (v : (N → Bool) → ℝ) (s : N → Bool) : ℝ :=
  ∑ i, T i v s

theorem collectiveDot_collect_left
    (T : N → ((N → Bool) → ℝ) → ((N → Bool) → ℝ)) (v w : (N → Bool) → ℝ) :
    collectiveDot (collectSites T v) w = ∑ i, collectiveDot (T i v) w := by
  unfold collectiveDot collectSites
  simp_rw [Finset.sum_mul]
  exact Finset.sum_comm

theorem collectiveDot_collect_right
    (T : N → ((N → Bool) → ℝ) → ((N → Bool) → ℝ)) (v w : (N → Bool) → ℝ) :
    collectiveDot v (collectSites T w) = ∑ i, collectiveDot v (T i w) := by
  rw [collectiveDot_comm,collectiveDot_collect_left]
  exact Finset.sum_congr rfl (fun _ _ => collectiveDot_comm _ _)

theorem collectiveX_square_sum (v : (N → Bool) → ℝ) :
    collectiveDot (collectSites pauliXReal v) (collectSites pauliXReal v) =
      ∑ i, ∑ j, collectiveDot (pauliXReal i (pauliXReal j v)) v := by
  rw [collectiveDot_collect_left]
  simp_rw [collectiveDot_collect_right]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [pauliXReal_adjoint i (pauliXReal j v) v,collectiveDot_comm]

theorem collectiveZ_square_sum (v : (N → Bool) → ℝ) :
    collectiveDot (collectSites pauliZReal v) (collectSites pauliZReal v) =
      ∑ i, ∑ j, collectiveDot (pauliZReal i (pauliZReal j v)) v := by
  rw [collectiveDot_collect_left]
  simp_rw [collectiveDot_collect_right]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [pauliZReal_adjoint i (pauliZReal j v) v,collectiveDot_comm]

theorem collectiveR_square_sum (v : (N → Bool) → ℝ) :
    collectiveDot (collectSites pauliRReal v) (collectSites pauliRReal v) =
      -(∑ i, ∑ j, collectiveDot (pauliRReal i (pauliRReal j v)) v) := by
  rw [collectiveDot_collect_left]
  simp_rw [collectiveDot_collect_right, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [pauliRReal_adjoint i (pauliRReal j v) v,neg_neg,collectiveDot_comm]

/-- Upper Casimir form on the full finite spin Hilbert space. The real skew
matrix R is i times the standard Y operator, so its norm contribution is positive. -/
theorem collectivePauli_Casimir_le (v : (N → Bool) → ℝ) :
    collectiveDot (collectSites pauliXReal v) (collectSites pauliXReal v) +
    collectiveDot (collectSites pauliRReal v) (collectSites pauliRReal v) +
    collectiveDot (collectSites pauliZReal v) (collectSites pauliZReal v) ≤
      ((Fintype.card N:ℝ)*((Fintype.card N:ℝ)+2))*collectiveDot v v := by
  have H := Finset.sum_le_sum (s := (Finset.univ : Finset N)) (fun i _ =>
    Finset.sum_le_sum (s := (Finset.univ : Finset N)) (fun j _ => casimir_pair_dot_le i j v))
  rw [collectiveX_square_sum,collectiveR_square_sum,collectiveZ_square_sum]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib] at H
  have hR :
      (∑ i : N, ∑ j : N, (if i=j then 3 else 1)*collectiveDot v v) =
      ((Fintype.card N:ℝ)*((Fintype.card N:ℝ)+2))*collectiveDot v v := by
    have h (i : N) : (∑ j : N, if i=j then (3:ℝ) else 1) = (Fintype.card N:ℝ)+2 := by
      have hi (j : N) : (if i=j then (3:ℝ) else 1) = 1+(if i=j then 2 else 0) := by split <;> norm_num
      simp_rw [hi,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true]
      simp
    simp only [← Finset.sum_mul,h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc]
  rw [hR] at H
  linarith

#print axioms collectivePauli_Casimir_le

theorem pauliZR_pair_commutator (i j : N) (v : (N → Bool) → ℝ) (s : N → Bool) :
    pauliZReal j (pauliRReal i v) s - pauliRReal i (pauliZReal j v) s =
      if i=j then 2*pauliXReal i v s else 0 := by
  unfold pauliRReal pauliZReal pauliXReal
  by_cases he : i=j
  · subst j
    simp only [if_pos rfl]
    change spinZ s i*(spinZ s i*v (flipSite i s)) - spinZ s i*(spinZ (flipSite i s) i*v (flipSite i s)) = _
    rw [spinZ_flip_same]
    unfold spinZ
    cases ht : s i <;> simp <;> ring
  · rw [if_neg he]
    change spinZ s j*(spinZ s i*v (flipSite i s)) - spinZ s i*(spinZ (flipSite i s) j*v (flipSite i s)) = _
    rw [spinZ_flip_other i j (Ne.symm he)]
    ring

theorem collectiveDot_sub_left (v w z : (N → Bool) → ℝ) :
    collectiveDot (v-w) z = collectiveDot v z-collectiveDot w z := by
  simp only [collectiveDot,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]

theorem pauliRZ_dot (i j : N) (v : (N → Bool) → ℝ) :
    collectiveDot (pauliRReal i v) (pauliZReal j v) =
      if i=j then collectiveDot (pauliXReal i v) v else 0 := by
  have H := collectiveDot_sub_left (pauliZReal j (pauliRReal i v))
    (pauliRReal i (pauliZReal j v)) v
  rw [pauliZReal_adjoint j (pauliRReal i v) v,pauliRReal_adjoint i (pauliZReal j v) v,collectiveDot_comm (pauliZReal j v)] at H
  change collectiveDot _ _ = _ at H
  have he : pauliZReal j (pauliRReal i v)-pauliRReal i (pauliZReal j v) =
      fun s => if i=j then 2*pauliXReal i v s else 0 := by
    funext s
    exact pauliZR_pair_commutator i j v s
  rw [he] at H
  by_cases hh : i=j
  · simp only [if_pos hh,collectiveDot,mul_assoc,← Finset.mul_sum] at H ⊢
    linarith
  · simp only [if_neg hh,collectiveDot,zero_mul,Finset.sum_const_zero] at H ⊢
    linarith

theorem collective_RZ_uncertainty_identity (v : (N → Bool) → ℝ) :
    collectiveDot (collectSites pauliRReal v) (collectSites pauliZReal v) =
      collectiveDot (collectSites pauliXReal v) v := by
  rw [collectiveDot_collect_left,collectiveDot_collect_left]
  simp only [collectiveDot_collect_right,pauliRZ_dot,Finset.sum_ite_eq,Finset.mem_univ,if_true]

theorem collectiveDot_sq_cauchy (v w : (N → Bool) → ℝ) :
    (collectiveDot v w)^2 ≤ collectiveDot v v * collectiveDot w w := by
  simpa only [collectiveDot,pow_two] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v w

theorem collectiveDot_self_nonneg (v : (N → Bool) → ℝ) : 0 ≤ collectiveDot v v := by
  unfold collectiveDot
  exact Finset.sum_nonneg (fun s _ => by nlinarith [sq_nonneg (v s)])

theorem collectivePauli_uncertainty_sq (v : (N → Bool) → ℝ) :
    (collectiveDot (collectSites pauliXReal v) v)^2 ≤
      collectiveDot (collectSites pauliRReal v) (collectSites pauliRReal v) *
      collectiveDot (collectSites pauliZReal v) (collectSites pauliZReal v) := by
  rw [← collective_RZ_uncertainty_identity]
  exact collectiveDot_sq_cauchy _ _

noncomputable def collectiveRelativeEnergy (η w : ℝ) (v : (N → Bool) → ℝ) :=
    η*((Fintype.card N:ℝ)-collectiveDot (collectSites pauliXReal v) v) -
      w/(2*(Fintype.card N:ℝ))*collectiveDot (collectSites pauliZReal v) (collectSites pauliZReal v)

#print axioms collectivePauli_uncertainty_sq

set_option maxHeartbeats 1200000 in
theorem collectiveRelativeEnergy_uncertainty_lower [Nonempty N]
    (η w : ℝ) (hη : 0 < η) (hw0 : 0 ≤ w) (hw : w ≤ η)
    (v : (N → Bool) → ℝ) (hv : collectiveDot v v = 1) :
    let L := (Fintype.card N:ℝ)
    let a := collectiveDot (collectSites pauliXReal v) v
    collectiveRelativeEnergy η w v ≥ Real.sqrt (η*(η-w)) * |a| / L - η ∧
      collectiveRelativeEnergy η w v ≥ (η-w)*(L-a)-w := by
  let L := (Fintype.card N:ℝ)
  let a := collectiveDot (collectSites pauliXReal v) v
  let X := collectiveDot (collectSites pauliXReal v) (collectSites pauliXReal v)
  let R := collectiveDot (collectSites pauliRReal v) (collectSites pauliRReal v)
  let Z := collectiveDot (collectSites pauliZReal v) (collectSites pauliZReal v)
  let κ := Real.sqrt (η*(η-w))
  have hL : 0 < L := by unfold L; exact_mod_cast Fintype.card_pos
  have hR : 0 ≤ R := collectiveDot_self_nonneg _
  have hZ : 0 ≤ Z := collectiveDot_self_nonneg _
  have hX : a^2 ≤ X := by simpa only [X,a,hv,mul_one] using
    collectiveDot_sq_cauchy (collectSites pauliXReal v) v
  have hCas : X+R+Z ≤ L*(L+2) := by simpa only [L,X,R,Z,hv,mul_one] using collectivePauli_Casimir_le v
  have hSum : R+Z ≤ 2*L*(L-a+1) := by nlinarith [sq_nonneg (L-a)]
  have hHam : Z ≤ 2*L*(L-a+1) := by linarith
  have hDen : 0 < 2*L := by positivity
  have hMain : (η*R+(η-w)*Z)/(2*L)-η ≤ η*(L-a) - w/(2*L)*Z := by
    have HH := mul_le_mul_of_nonneg_left hSum hη.le
    have hGoal : (η*R+(η-w)*Z)/(2*L) ≤ η*(L-a)+η - w*Z/(2*L) := by
      calc
        _ ≤ (2*L*(η*(L-a)+η)-w*Z)/(2*L) := by
          apply (div_le_div_iff_of_pos_right hDen).mpr
          nlinarith
        _ = _ := by field_simp
    rw [div_mul_eq_mul_div]
    linarith
  have hUnc : a^2 ≤ R*Z := collectivePauli_uncertainty_sq v
  have hκ : κ^2 = η*(η-w) := Real.sq_sqrt (mul_nonneg hη.le (sub_nonneg.mpr hw))
  have hProd : (κ*|a|)^2 ≤ (η*R)*((η-w)*Z) := by
    rw [mul_pow,hκ,sq_abs]
    calc
      _ ≤ (η*(η-w))*(R*Z) := mul_le_mul_of_nonneg_left hUnc (mul_nonneg hη.le (sub_nonneg.mpr hw))
      _ = _ := by ring
  have hUnc' : 2*(κ*|a|) ≤ η*R+(η-w)*Z := by
    apply le_of_sq_le_sq _ (add_nonneg (mul_nonneg hη.le hR) (mul_nonneg (sub_nonneg.mpr hw) hZ))
    nlinarith [sq_nonneg (η*R-(η-w)*Z)]
  change κ*|a|/L-η ≤ η*(L-a)-w/(2*L)*Z ∧ (η-w)*(L-a)-w ≤ η*(L-a)-w/(2*L)*Z
  constructor
  · refine le_trans ?_ hMain
    apply sub_le_sub_right
    rw [div_le_div_iff₀ hL hDen]
    nlinarith [mul_le_mul_of_nonneg_right hUnc' hL.le]
  · have HH := mul_le_mul_of_nonneg_left hHam (div_nonneg hw0 hDen.le)
    have hCancel : (w/(2*L))*(2*L*(L-a+1)) = w*(L-a+1) := by field_simp
    rw [hCancel] at HH
    linarith

#print axioms collectiveRelativeEnergy_uncertainty_lower

noncomputable def collectiveInteraction (N : Type*) [Fintype N] (w : ℝ) : Matrix N N ℝ :=
  fun _ _ => w/(Fintype.card N:ℝ)

theorem collectiveZ_eq_sum (v : (N → Bool) → ℝ) (s : N → Bool) :
    collectSites pauliZReal v s = (∑ i, spinZ s i)*v s := by
  simp only [collectSites,pauliZReal,Finset.sum_mul]

set_option maxHeartbeats 1200000 in
theorem collectiveRelativeEnergy_eq_actual (η w : ℝ) (v : (N → Bool) → ℝ) :
    quadratic (tfimMatrix (collectiveInteraction N w) (fun _ => 0) (fun _ => η)) v +
      η*(Fintype.card N:ℝ) = collectiveRelativeEnergy η w v := by
  let L := (Fintype.card N:ℝ)
  let H := tfimMatrix (collectiveInteraction N w) (fun _ => 0) (fun _ => η)
  have hApply (s : N → Bool) :
      (∑ t, H s t*v t) = -(η*collectSites pauliXReal v s) -
        w/(2*L)*((∑ i, spinZ s i)^2*v s) := by
    unfold H tfimMatrix
    simp only [sub_mul,Finset.sum_sub_distrib,zero_mul,Finset.sum_const_zero,neg_zero,zero_sub,
      ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    have hFlip :
        (∑ t : N → Bool, (∑ i : N, if flipSite i s=t then η else 0)*v t) =
          η*collectSites pauliXReal v s := by
      simp only [Finset.sum_mul,ite_mul,zero_mul]
      rw [Finset.sum_comm]
      simp [collectSites,pauliXReal, Finset.mul_sum]
    have hCouple :
        (∑ i, ∑ j, collectiveInteraction N w i j*spinZ s i*spinZ s j) =
          (w/L)*(∑ i, spinZ s i)^2 := by
      rw [pow_two,Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      unfold collectiveInteraction L
      ring
    rw [hFlip,hCouple]
    unfold L
    ring
  have hQ :
      quadratic H v = -(η*collectiveDot (collectSites pauliXReal v) v) -
        w/(2*L)*collectiveDot (collectSites pauliZReal v) (collectSites pauliZReal v) := by
    unfold quadratic collectiveDot
    simp only [mul_assoc, ← Finset.mul_sum]
    simp_rw [hApply,collectiveZ_eq_sum]
    simp only [mul_sub,Finset.sum_sub_distrib]
    have hX :
        (∑ s, v s * -(η * collectSites pauliXReal v s)) =
          -(η*∑ s, collectSites pauliXReal v s*v s) := by
      rw [Finset.mul_sum,← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    have hZ :
        (∑ s, v s * (w/(2*L)*((∑ i, spinZ s i)^2*v s))) =
          w/(2*L)*(∑ s, ((∑ i, spinZ s i)*v s)*((∑ i, spinZ s i)*v s)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [hX,hZ]
  change quadratic H v + η*L = _
  rw [hQ]
  unfold collectiveRelativeEnergy L
  ring

theorem collectiveActualEnergy_uncertainty_lower [Nonempty N]
    (η w : ℝ) (hη : 0 < η) (hw0 : 0 ≤ w) (hw : w ≤ η)
    (v : (N → Bool) → ℝ) (hv : collectiveDot v v = 1) :
    let L := (Fintype.card N:ℝ)
    let a := collectiveDot (collectSites pauliXReal v) v
    let U := quadratic (tfimMatrix (collectiveInteraction N w) (fun _ => 0) (fun _ => η)) v + η*L
    U ≥ Real.sqrt (η*(η-w)) * |a| / L - η ∧
      U ≥ (η-w)*(L-a)-w := by
  simpa only [collectiveRelativeEnergy_eq_actual] using collectiveRelativeEnergy_uncertainty_lower η w hη hw0 hw v hv

#print axioms collectiveActualEnergy_uncertainty_lower

theorem collectiveActualEnergy_nearGround_lower [Nonempty N]
    (η w : ℝ) (hη : 0 < η) (hw0 : 0 ≤ w) (hw : w < η)
    (v : (N → Bool) → ℝ) (hv : collectiveDot v v = 1)
    (hTrialComparison :
      quadratic (tfimMatrix (collectiveInteraction N w) (fun _ => 0) (fun _ => η)) v +
        η*(Fintype.card N:ℝ) ≤ 0) :
    quadratic (tfimMatrix (collectiveInteraction N w) (fun _ => 0) (fun _ => η)) v +
        η*(Fintype.card N:ℝ) ≥
      Real.sqrt (η*(η-w))*(1-w/((Fintype.card N:ℝ)*(η-w)))-η := by
  let L := (Fintype.card N:ℝ)
  let a := collectiveDot (collectSites pauliXReal v) v
  let U := quadratic (tfimMatrix (collectiveInteraction N w) (fun _ => 0) (fun _ => η)) v + η*L
  let κ := Real.sqrt (η*(η-w))
  have hL : 0 < L := by unfold L; exact_mod_cast Fintype.card_pos
  have hDiff : 0 < η-w := sub_pos.mpr hw
  have hClaim := collectiveActualEnergy_uncertainty_lower η w hη hw0 hw.le v hv
  change κ*|a|/L-η ≤ U ∧ (η-w)*(L-a)-w ≤ U at hClaim
  have hB : L-a ≤ w/(η-w) := by apply (le_div_iff₀ hDiff).mpr; linarith [hClaim.2]
  have hA : 1-w/(L*(η-w)) ≤ |a|/L := by
    apply (le_div_iff₀ hL).mpr
    have he : (1-w/(L*(η-w)))*L = L-w/(η-w) := by field_simp
    rw [he]
    exact (by linarith : L-w/(η-w) ≤ a).trans (le_abs_self _)
  have hκ : 0 ≤ κ := Real.sqrt_nonneg _
  have H := mul_le_mul_of_nonneg_left hA hκ
  change κ*(1-w/(L*(η-w)))-η ≤ U
  linarith [hClaim.1, (show κ*(|a|/L) = κ*|a|/L by ring)]

theorem collectiveTrial_belowZero [Nonempty N] (η w : ℝ) (hw : 0 ≤ w) :
    ∃ v : (N → Bool) → ℝ, collectiveDot v v = 1 ∧
      quadratic (tfimMatrix (collectiveInteraction N w) (fun _ => 0) (fun _ => η)) v +
        η*(Fintype.card N:ℝ) ≤ 0 := by
  let n := (Fintype.card (N → Bool):ℝ)
  let c := (Real.sqrt n)⁻¹
  let v : (N → Bool) → ℝ := fun _ => c
  have hn : 0 < n := by unfold n; exact_mod_cast Fintype.card_pos
  have hv : collectiveDot v v = 1 := by
    simp only [collectiveDot,v,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change n*(c*c) = 1
    unfold c
    rw [← pow_two, inv_pow,Real.sq_sqrt hn.le,mul_inv_cancel₀ hn.ne']
  have hX (s : N → Bool) : collectSites pauliXReal v s = (Fintype.card N:ℝ)*c := by
    simp [collectSites,pauliXReal,v,nsmul_eq_mul]
  have hDot : collectiveDot (collectSites pauliXReal v) v = (Fintype.card N:ℝ) := by
    calc
      _ = (Fintype.card N:ℝ)*collectiveDot v v := by
        unfold collectiveDot
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun s _ => by rw [hX]; unfold v; ring)
      _ = _ := by rw [hv,mul_one]
  refine ⟨v,hv,?_⟩
  rw [collectiveRelativeEnergy_eq_actual]
  unfold collectiveRelativeEnergy
  rw [hDot,sub_self,mul_zero,zero_sub,neg_nonpos]
  apply mul_nonneg (div_nonneg hw (by positivity)) (collectiveDot_self_nonneg _)

#print axioms collectiveActualEnergy_nearGround_lower
#print axioms collectiveTrial_belowZero

open scoped Matrix

theorem realMatrix_lowest_eigenvalue_variational {S : Type*} [Fintype S] [DecidableEq S]
    (H : Matrix S S ℝ) (hH : H.IsHermitian) (i : S)
    (hi : ∀ j, hH.eigenvalues i ≤ hH.eigenvalues j) :
    ∃ v : S → ℝ, (∑ s, (v s)^2)=1 ∧ quadratic H v = hH.eigenvalues i ∧
      ∀ f : S → ℝ, (∑ s, (f s)^2)=1 → hH.eigenvalues i ≤ quadratic H f := by
  let x := hH.eigenvectorBasis i
  let e := hH.eigenvalues i
  have hn := hH.eigenvectorBasis.orthonormal.1 i
  have hv : (∑ s, (x s)^2)=1 := by
    calc
      _ = ‖x‖^2 := by rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs,sq_abs]
      _ = _ := by rw [show ‖x‖=1 from hn,one_pow]
  let Q := fun j => hH.eigenvalues j-e
  let U : Matrix S S ℝ := hH.eigenvectorUnitary
  have hU : U*Uᴴ=1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.property
  have hEig : H = orthogonalConj U (Matrix.diagonal hH.eigenvalues) := by
    simpa [orthogonalConj,U,Matrix.star_eq_conjTranspose] using hH.spectral_theorem
  have hI : e • (1 : Matrix S S ℝ) = orthogonalConj U (Matrix.diagonal fun _ => e) := by
    unfold orthogonalConj
    rw [← Matrix.smul_one_eq_diagonal,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hU]
  have hQ : H-e • 1 = orthogonalConj U (Matrix.diagonal Q) := by
    rw [hEig,hI]
    unfold orthogonalConj
    rw [← sub_mul,← mul_sub,Matrix.diagonal_sub]
  have hP : (H-e • 1).PosSemidef := by
    rw [hQ]
    exact (Matrix.posSemidef_diagonal_iff.mpr (fun j => sub_nonneg.mpr (hi j))).mul_mul_conjTranspose_same U
  refine ⟨fun s => x s,hv,?_ ,?_⟩
  · rw [← euclidMatrixCLM_inner H x]
    have hX : euclidMatrixCLM H x = e • x := by
      apply WithLp.ofLp_injective
      change H *ᵥ (fun j => x j) = fun j => (e • x) j
      exact hH.mulVec_eigenvectorBasis i
    rw [hX,real_inner_smul_left,real_inner_self_eq_norm_sq,show ‖x‖=1 from hn,one_pow,mul_one]
  · intro f hf
    have h := quadratic_psd_shift_lower H e hP f
    rwa [hf,mul_one] at h

set_option maxHeartbeats 1200000 in
theorem collectiveGroundEnergy_lower_subcritical [Nonempty N]
    (η w : ℝ) (hη : 0 < η) (hw : 0 ≤ w) (hwη : w < η) :
    let H := tfimMatrix (collectiveInteraction N w) (fun _ => 0) (fun _ => η)
    let hH := tfimMatrix_hermitian (collectiveInteraction N w) (fun _ => 0) (fun _ => η)
    ∀ i, (∀ j, hH.eigenvalues i ≤ hH.eigenvalues j) →
      Real.sqrt (η*(η-w))*(1-w/((Fintype.card N:ℝ)*(η-w)))-η ≤
        hH.eigenvalues i + η*(Fintype.card N:ℝ) := by
  dsimp only
  intro i hi
  obtain ⟨v,hv,hE,hVar⟩ := realMatrix_lowest_eigenvalue_variational _ _ i hi
  obtain ⟨u,hu,hU⟩ := collectiveTrial_belowZero (N := N) η w hw
  have huSq : (∑ s, (u s)^2) = 1 := by simpa only [pow_two,collectiveDot] using hu
  have hvDot : collectiveDot v v = 1 := by simpa only [pow_two,collectiveDot] using hv
  have hTrial : quadratic (tfimMatrix (collectiveInteraction N w) (fun _ => 0) (fun _ => η)) v +
      η*(Fintype.card N:ℝ) ≤ 0 := by
    rw [hE]; linarith [hVar u huSq]
  rw [← hE]
  exact collectiveActualEnergy_nearGround_lower η w hη hw hwη v hvDot hTrial

#print axioms collectiveGroundEnergy_lower_subcritical

theorem collectiveGroundEnergy_threshold_lower [Nonempty N]
    (η : ℝ) (hη : 0 < η) :
    let H := tfimMatrix (collectiveInteraction N η) (fun _ => 0) (fun _ => η)
    let hH := tfimMatrix_hermitian (collectiveInteraction N η) (fun _ => 0) (fun _ => η)
    ∀ i, (∀ j, hH.eigenvalues i ≤ hH.eigenvalues j) →
      -η ≤ hH.eigenvalues i + η*(Fintype.card N:ℝ) := by
  dsimp only
  intro i hi
  obtain ⟨v,hv,hE,_⟩ := realMatrix_lowest_eigenvalue_variational _ _ i hi
  have hvDot : collectiveDot v v = 1 := by simpa only [pow_two,collectiveDot] using hv
  have hG := (collectiveActualEnergy_uncertainty_lower η η hη hη.le le_rfl v hvDot).1
  rw [← hE]
  simpa only [sub_self,mul_zero,Real.sqrt_zero,zero_mul,zero_div,zero_sub] using hG

#print axioms collectiveGroundEnergy_threshold_lower
end SignedTFIM
