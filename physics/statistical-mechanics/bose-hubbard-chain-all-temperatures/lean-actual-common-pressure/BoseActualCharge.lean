import BoseManyBondUncut

open MeasureTheory Set
open scoped ENNReal BigOperators Matrix
noncomputable section
namespace BoseTransfer
open Classical

def Event.chargeStep (e : Event) : ℤ := if e.up then 1 else -1

def wordDisplacement : List Event → ℤ
  | [] => 0
  | e :: es => e.chargeStep + wordDisplacement es

theorem ladder_nonzero_iff_displacement {Q : ℕ} (e : Event) (i j : SiteConfig Q) :
    ladder Q e.up i j ≠ 0 ↔ (i.val : ℤ) = j.val + e.chargeStep := by
  unfold ladder Event.chargeStep
  cases h : e.up
  · simp only [h, Bool.false_eq_true, if_false, annihilate,Matrix.transpose_apply,create]
    split
    · rename_i he
      have hp : 0 < Real.sqrt (j.val : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < j.val by omega))
      simpa [ne_of_gt hp] using (show (i.val : ℤ) = j.val + -1 by omega)
    · rename_i he
      simp only [ne_self_iff_false, false_iff]
      omega
  · simp only [h, if_true,create]
    split
    · rename_i he
      have hp : 0 < Real.sqrt (i.val : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < i.val by omega))
      simpa [ne_of_gt hp] using (show (i.val : ℤ) = j.val + 1 by omega)
    · rename_i he
      simp only [ne_self_iff_false, false_iff]
      omega

theorem word_nonzero_displacement {Q : ℕ} (β U μ J t : ℝ) (es : List Event) (i j : SiteConfig Q)
    (h : word Q β U μ J t es i j ≠ 0) : (i.val : ℤ) = j.val + wordDisplacement es := by
  induction es generalizing t i j with
  | nil =>
    have hij : i = j := by
      by_contra he
      exact h (by simp [word,factor,Matrix.diagonal_apply_ne _ he])
    simp [wordDisplacement,hij]
  | cons e es ih =>
    simp only [word,factor,Matrix.mul_diagonal] at h
    have hne : (word Q β U μ J e.time es * (Real.sqrt (β*J) • ladder Q e.up)) i j ≠ 0 := by
      intro hh
      exact h (by rw [hh,zero_mul])
    rw [Matrix.mul_apply] at hne
    obtain ⟨k,_,hk⟩ : ∃ k ∈ Finset.univ,
      word Q β U μ J e.time es i k * (Real.sqrt (β*J) • ladder Q e.up) k j ≠ 0 := by
      by_contra hh
      push_neg at hh
      exact hne (Finset.sum_eq_zero hh)
    have hk₁ : word Q β U μ J e.time es i k ≠ 0 :=
      fun h0 => hk (by rw [h0,zero_mul])
    have hk₂ : ladder Q e.up k j ≠ 0 := fun h0 => hk (by simp [Matrix.smul_apply,h0])
    have ha := ih e.time i k hk₁
    have hb := (ladder_nonzero_iff_displacement e k j).mp hk₂
    simp only [wordDisplacement]
    omega

theorem word_positive_from_budget {Q : ℕ} (β U μ J : ℝ) (hβJ : 0 < β*J)
    (t : ℝ) (es : List Event) (i j : SiteConfig Q)
    (lo : es.length ≤ j.val) (hi : j.val + es.length ≤ Q)
    (hfin : (i.val : ℤ) = j.val + wordDisplacement es) :
    0 < word Q β U μ J t es i j := by
  induction es generalizing t i j with
  | nil =>
    have hij : i = j := Fin.ext (by simpa [wordDisplacement] using hfin)
    subst i
    simpa [word,factor] using Real.exp_pos (-(β * (1-t) * site U μ j.val))
  | cons e es ih =>
    let v : ℤ := j.val + e.chargeStep
    have hlo : 0 ≤ v := by
      have h : -1 ≤ e.chargeStep := by unfold Event.chargeStep; split <;> omega
      simp only [List.length_cons] at lo
      dsimp [v]
      omega
    have hv : (v.toNat : ℤ) = v := Int.toNat_of_nonneg hlo
    have hhi : v.toNat < Q+1 := by
      have h : e.chargeStep ≤ 1 := by unfold Event.chargeStep; split <;> omega
      simp only [List.length_cons] at hi
      dsimp [v] at hv
      omega
    let k : SiteConfig Q := ⟨v.toNat,hhi⟩
    have hk : (k.val : ℤ) = j.val + e.chargeStep := hv
    have hlo' : es.length ≤ k.val := by
      have h : -1 ≤ e.chargeStep := by unfold Event.chargeStep; split <;> omega
      simp only [List.length_cons] at lo
      omega
    have hhi' : k.val + es.length ≤ Q := by
      have h : e.chargeStep ≤ 1 := by unfold Event.chargeStep; split <;> omega
      simp only [List.length_cons] at hi
      omega
    have hfin' : (i.val : ℤ) = k.val + wordDisplacement es := by
      simp only [wordDisplacement] at hfin
      omega
    have hp := ih e.time i k hlo' hhi' hfin'
    have hl := lt_of_le_of_ne (ladder_nonneg Q e.up k j)
      (Ne.symm ((ladder_nonzero_iff_displacement e k j).mpr hk))
    simp only [word,factor,Matrix.mul_diagonal]
    rw [Matrix.mul_apply]
    simp only [Matrix.smul_apply,smul_eq_mul]
    apply mul_pos _ (Real.exp_pos _)
    exact Finset.sum_pos' (fun l _ => mul_nonneg (word_nonneg Q β U μ J e.time es i l)
      (mul_nonneg (Real.sqrt_nonneg _) (ladder_nonneg Q e.up l j)))
      ⟨k,Finset.mem_univ _,mul_pos hp (mul_pos (Real.sqrt_pos.2 hβJ) hl)⟩

theorem kernel_zero_of_displacement_ne {Q : ℕ} (β U μ J : ℝ) (es : List Event)
    (hd : wordDisplacement es ≠ 0) : pathKernel Q β U μ J es = 0 := by
  unfold pathKernel Matrix.trace
  refine Finset.sum_eq_zero fun j _ => ?_
  by_contra h
  have h' := word_nonzero_displacement β U μ J 0 es j j h
  exact hd (by omega)

theorem kernel_positive_at_budget (β U μ J : ℝ) (hβJ : 0 < β*J) (es : List Event)
    (hd : wordDisplacement es = 0) : 0 < pathKernel (2*es.length) β U μ J es := by
  let j : SiteConfig (2*es.length) := ⟨es.length,by omega⟩
  have hj : 0 < word (2*es.length) β U μ J 0 es j j :=
    word_positive_from_budget β U μ J hβJ 0 es j j (by rfl) (by dsimp [j]; omega) (by simp [hd])
  unfold pathKernel Matrix.trace
  exact Finset.sum_pos' (fun j _ => word_nonneg (2*es.length) β U μ J 0 es _ _) ⟨j,Finset.mem_univ _,hj⟩

def markCharge (b : Bool) : ℤ := if b then 1 else -1

def historyCharge (a : BondHistory) : ℤ := ∑ i, markCharge (a.1.2 i)

theorem joined_displacement (a b : BondHistory) (p : Equiv.Perm (Fin (a.1.1+b.1.1))) :
    wordDisplacement (joinEventsOn a b p) = historyCharge a - historyCharge b := by
  let q : Fin (a.1.1+b.1.1) ≃ Fin a.1.1 ⊕ Fin b.1.1 :=
    p.trans finSumFinEquiv.symm
  let f : Fin a.1.1 ⊕ Fin b.1.1 → Event := Sum.elim
    (fun i => ⟨a.2 i,true,a.1.2 i⟩) (fun j => ⟨b.2 j,false,b.1.2 j⟩)
  have hword (l : List Event) : wordDisplacement l = (l.map Event.chargeStep).sum := by
    induction l with
    | nil => rfl
    | cons e es ih => simp [wordDisplacement,ih]
  unfold historyCharge
  have hf : joinEventsOn a b p = List.ofFn (fun k => f (q k)) := by
    unfold joinEventsOn
    apply congrArg List.ofFn
    funext k
    change _ = f ((finSumFinEquiv : Fin a.1.1 ⊕ Fin b.1.1 ≃ Fin (a.1.1+b.1.1)).symm (p k))
    split <;> rename_i h <;> simp [h,f]
  rw [hword,hf,List.map_ofFn,List.sum_ofFn]
  rw [Fintype.sum_equiv q _ (fun i => (f i).chargeStep) (by intro x; rfl)]
  rw [Fintype.sum_sum_type]
  have ha (i : Fin a.1.1) : (f (Sum.inl i)).chargeStep = markCharge (a.1.2 i) := by
    unfold f
    cases h : a.1.2 i <;> simp [Event.chargeStep,Event.up,markCharge,h]
  have hb (j : Fin b.1.1) : (f (Sum.inr j)).chargeStep = - markCharge (b.1.2 j) := by
    unfold f
    cases h : b.1.2 j <;> simp [Event.chargeStep,Event.up,markCharge,h]
  simp_rw [ha,hb,Finset.sum_neg_distrib,sub_eq_add_neg]

theorem physical_uncut_sector_support (β U μ J : ℝ) (hβJ : 0 < β*J) (a b : BondHistory)
    (ht : Function.Injective (joinTimes a b)) :
    0 < infiniteBondKernel β U μ J a b ↔ historyCharge a = historyCharge b := by
  unfold infiniteBondKernel
  have hq (Q : ℕ) : bondKernel Q β U μ J a b =
      pathKernel Q β U μ J (joinEventsOn a b (Tuple.sort (joinTimes a b))) := by
    simp [bondKernel,ht]
  constructor
  · intro hp
    by_contra hc
    have hc' : wordDisplacement (joinEventsOn a b (Tuple.sort (joinTimes a b))) ≠ 0 := by
      rw [joined_displacement]
      exact sub_ne_zero.mpr hc
    simp_rw [hq, kernel_zero_of_displacement_ne β U μ J _ hc', ENNReal.ofReal_zero] at hp
    simpa using hp
  · intro hc
    let es := joinEventsOn a b (Tuple.sort (joinTimes a b))
    have hpos := kernel_positive_at_budget β U μ J hβJ es (by simp [es,joined_displacement,hc])
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hpos)
      (le_iSup_of_le (2*es.length) (by simp [hq,es]))

#print axioms physical_uncut_sector_support
#print axioms word_nonzero_displacement
#print axioms word_positive_from_budget
end BoseTransfer
