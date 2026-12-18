import FA1FRingGapIteration
open scoped BigOperators
noncomputable section
namespace FA1FLine
attribute [local instance] Classical.propDecidable

section Finite
variable {V : Type*} [Fintype V] [DecidableEq V]

def spinWeight (q : ℝ) (b : Bool) : ℝ := if b then q else 1-q

def bernWeight (q : ℝ) (x : V→Bool) : ℝ := ∏ i, spinWeight q (x i)

def GibbsConstraint := (V→Bool) → Prop

def toggle (i : V) (x : V→Bool) : V→Bool := Function.update x i (!x i)

lemma toggle_involutive (i : V) : Function.Involutive (toggle i : (V→Bool)→_) := by
  intro x
  funext j
  by_cases E : j=i
  · subst j; simp [toggle]
  · simp [toggle,E]

lemma spinWeight_nonneg {q : ℝ} (hq : 0≤q) (hQ : q≤1) (b : Bool) : 0≤spinWeight q b := by
  cases b <;> simp [spinWeight, hq, hQ]

lemma bernWeight_pos {q : ℝ} (hq : 0<q) (hQ : q<1) (x : V→Bool) : 0<bernWeight q x := by
  apply Finset.prod_pos
  intro i _
  cases x i <;> simp [spinWeight, hq, hQ]

lemma bernWeight_toggle_balance (q : ℝ) (i : V) (x : V→Bool) :
    bernWeight q x * spinWeight q ((toggle i x) i) =
      bernWeight q (toggle i x) * spinWeight q (x i) := by
  classical
  rw [bernWeight,bernWeight,
    ←Finset.mul_prod_erase Finset.univ (fun j=>spinWeight q (x j)) (Finset.mem_univ i),
    ←Finset.mul_prod_erase Finset.univ (fun j=>spinWeight q ((toggle i x) j)) (Finset.mem_univ i)]
  have E : ∏ j ∈ Finset.univ.erase i,spinWeight q (toggle i x j) =
      ∏ j ∈ Finset.univ.erase i,spinWeight q (x j) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [toggle,(Finset.mem_erase.mp hj).1]
  rw [E]; ring

def allowedFlipRate (q : ℝ) (S : (V→Bool)→Prop) (enabled : V→(V→Bool)→Prop)
    (i : V) (x : V→Bool) : ℝ :=
  if S x ∧ S (toggle i x) ∧ enabled i x then spinWeight q ((toggle i x) i) else 0

theorem restricted_heat_bath_detailed_balance (q : ℝ) (S : (V→Bool)→Prop)
    (enabled : V→(V→Bool)→Prop)
    (H : ∀ i x, enabled i (toggle i x) ↔ enabled i x) (i : V) (x : V→Bool) :
    bernWeight q x*allowedFlipRate q S enabled i x =
      bernWeight q (toggle i x)*allowedFlipRate q S enabled i (toggle i x) := by
  unfold allowedFlipRate
  rw [toggle_involutive,H]
  have K : (S (toggle i x) ∧ S x ∧ enabled i x) ↔
      (S x ∧ S (toggle i x) ∧ enabled i x) := by tauto
  simp only [K]
  split
  · exact bernWeight_toggle_balance q i x
  · simp

def conditionedBernWeight (q : ℝ) (S : (V→Bool)→Prop) (x : V→Bool) : ℝ :=
  if S x then bernWeight q x/(∑ z : V→Bool, if S z then bernWeight q z else 0) else 0

theorem actual_conditioned_detailed_balance (q : ℝ) (S : (V→Bool)→Prop)
    (enabled : V→(V→Bool)→Prop) (H : ∀ i x, enabled i (toggle i x) ↔ enabled i x)
    (i : V) (x : V→Bool) :
    conditionedBernWeight q S x*allowedFlipRate q S enabled i x =
      conditionedBernWeight q S (toggle i x)*allowedFlipRate q S enabled i (toggle i x) := by
  by_cases hx : S x <;> by_cases hy : S (toggle i x)
  · simpa only [conditionedBernWeight,hx,hy,if_true,div_mul_eq_mul_div,div_eq_mul_inv,
      mul_right_comm] using congrArg
      (fun u : ℝ=>u*(∑ z : V→Bool, if S z then bernWeight q z else 0)⁻¹)
      (restricted_heat_bath_detailed_balance q S enabled H i x)
  all_goals simp [conditionedBernWeight,allowedFlipRate,hx,hy,toggle_involutive i x]

lemma conditionedBernWeight_normalized {q : ℝ} (hq : 0<q) (hQ : q<1) (S : (V→Bool)→Prop)
    (H : ∃ x,S x) : (∑ x : V→Bool, conditionedBernWeight q S x)=1 := by
  obtain ⟨x,hx⟩ := H
  let w (z : V→Bool) := if S z then bernWeight q z else 0
  have HW (z : V→Bool) : 0≤w z := by unfold w; split <;> simp [(bernWeight_pos hq hQ z).le]
  have W : 0<∑ z,w z := (show 0<w x by simp [w,hx,bernWeight_pos hq hQ x]).trans_le
    (Finset.single_le_sum (fun z _=>HW z) (Finset.mem_univ x))
  have E (z : V→Bool) : conditionedBernWeight q S z=w z/(∑ u,w u) := by
    by_cases sz : S z <;> simp [conditionedBernWeight,w,sz]
  simp only [E,div_eq_mul_inv,←Finset.sum_mul]
  exact mul_inv_cancel₀ W.ne'

def gatedDirichlet (q : ℝ) (S : (V→Bool)→Prop) (enabled : V→(V→Bool)→Prop)
    (f : (V→Bool)→ℝ) : ℝ :=
  (1/2)*∑ x,∑ i, conditionedBernWeight q S x * allowedFlipRate q S enabled i x *
    (f (toggle i x)-f x)^2

theorem restricted_dirichlet_domination {q : ℝ} (hq : 0≤q) (hQ : q≤1)
    (S : (V→Bool)→Prop) (bigger smaller : V→(V→Bool)→Prop)
    (H : ∀ i x, smaller i x → bigger i x) (f : (V→Bool)→ℝ) :
    gatedDirichlet q S smaller f ≤ gatedDirichlet q S bigger f := by
  have W (x : V→Bool) : 0≤bernWeight q x := Finset.prod_nonneg
    (fun i _=>spinWeight_nonneg hq hQ (x i))
  have W' (x : V→Bool) : 0≤conditionedBernWeight q S x := by
    unfold conditionedBernWeight
    split
    · exact div_nonneg (W x) (Finset.sum_nonneg (fun y _=>by split <;> simp [W]))
    · norm_num
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro x _
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (W' x)
  unfold allowedFlipRate
  split
  · rename_i hi
    rw [if_pos ⟨hi.1,hi.2.1,H i x hi.2.2⟩]
  · split <;> simp [spinWeight_nonneg hq hQ]

end Finite

def ringEnabled {m l : ℤ} (hm : 0<m) (i : (cyclicSites m l : Type))
    (x : CyclicLayout m l) : Prop :=
  (x (cyclicRep m l hm (i.val-1)) || x (cyclicRep m l hm (i.val+1)))=true

private lemma cyclic_neighbours_not_self {m l : ℤ} (hm : 1<m)
    (i : (cyclicSites m l : Type)) (k : ℤ) (hk : k=1 ∨ k= -1) :
    cyclicRep m l (show 0<m by omega) (i.val+k) ≠ i := by
  intro E
  have T := congrArg Subtype.val E
  change l+(i.val+k-l)%m=i.val at T
  have F := (mem_cyclicSites.mp i.property)
  have H : (i.val+k-l)%m=(i.val-l)%m := by
    rw [Int.emod_eq_of_lt (by omega : 0 ≤ i.val-l) (by omega : i.val-l<m)]
    omega
  change Int.ModEq m (i.val+k-l) (i.val-l) at H
  rw [Int.modEq_iff_dvd,show i.val-l-(i.val+k-l) = -k by ring] at H
  have J := Int.natAbs_le_of_dvd_ne_zero H (show -k≠0 by rcases hk with rfl | rfl <;> norm_num)
  rcases hk with rfl | rfl <;> norm_num at J <;> omega

lemma actual_ring_enabled_invariant {m l : ℤ} (hm : 1<m)
    (i : (cyclicSites m l : Type)) (x : CyclicLayout m l) :
    ringEnabled (show 0<m by omega) i (toggle i x) ↔ ringEnabled (show 0<m by omega) i x := by
  have A := cyclic_neighbours_not_self hm i (-1) (Or.inr rfl)
  have B := cyclic_neighbours_not_self hm i 1 (Or.inl rfl)
  rw [←sub_eq_add_neg] at A
  simp [ringEnabled,toggle,A,B]

theorem actual_ring_restricted_detailed_balance {m l : ℤ} (hm : 1<m) (q : ℝ)
    (S : CyclicLayout m l→Prop) (i : (cyclicSites m l : Type)) (x : CyclicLayout m l) :
    conditionedBernWeight q S x*allowedFlipRate q S (ringEnabled (show 0<m by omega)) i x =
      conditionedBernWeight q S (toggle i x)*allowedFlipRate q S (ringEnabled (show 0<m by omega)) i (toggle i x) :=
  actual_conditioned_detailed_balance q S _ (actual_ring_enabled_invariant hm) i x

#print axioms actual_ring_restricted_detailed_balance
#print axioms restricted_dirichlet_domination
end FA1FLine
