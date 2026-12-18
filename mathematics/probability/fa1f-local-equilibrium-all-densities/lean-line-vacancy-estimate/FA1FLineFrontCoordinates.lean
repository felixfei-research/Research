import FA1FLineCoupledAncestry
import FA1FInfiniteAttemptMark
namespace FA1FLine
open FA1FFront

/-- The exact absolute layout obtained by inserting the pinned vacancy at w;
all sites strictly to its right are healthy. -/
def absoluteLayout (w : ℤ) (ξ : State) : Layout := fun j =>
  if j=w then true else if j<w then ξ ((w-j-1).toNat) else false

@[simp] lemma absoluteLayout_at (w : ℤ) (ξ : State) : absoluteLayout w ξ w=true := by simp [absoluteLayout]

lemma absoluteLayout_ahead (w j : ℤ) (ξ : State) (h : w<j) :
    absoluteLayout w ξ j=false := by simp [absoluteLayout,show j≠w by omega,show ¬j<w by omega]

lemma absoluteLayout_behind (w : ℤ) (ξ : State) (i : ℕ) :
    absoluteLayout w ξ (w-(i:ℤ)-1)=ξ i := by
  simp [absoluteLayout,show w-(i:ℤ)-1≠w by omega,show w-(i:ℤ)-1<w by omega,
     show (w-(w-(i:ℤ)-1)-1).toNat=i by omega]

lemma layout_eq_if_site_lt {w j : ℤ} (ξ : State) (h : j<w) :
    absoluteLayout w ξ j=ξ ((w-j-1).toNat) := by simp [absoluteLayout,show j≠w by omega,h]

lemma absoluteLayout_push_true (w : ℤ) (ξ : State) :
    refresh (w+1,true) (absoluteLayout w ξ) = absoluteLayout (w+1) (push ξ) := by
  funext j
  have h0 := absoluteLayout_at w ξ
  have Hl : absoluteLayout w ξ ((w+1)-1)=true := by simpa only [add_sub_cancel_right] using h0
  unfold refresh
  simp only [Hl,Bool.true_or, and_true]
  by_cases h : j=w+1
  · simp [h]
  · rw [if_neg h]
    by_cases ha : w+1<j
    · rw [absoluteLayout_ahead w j ξ (by omega),absoluteLayout_ahead _ _ _ ha]
    · by_cases hw : j=w
      · subst j
        rw [h0,layout_eq_if_site_lt _ (by omega)]
        have E : (w+1-w-1).toNat=0 := by omega
        rw [E]; rfl
      · have HB : j<w := by omega
        rw [layout_eq_if_site_lt ξ HB,layout_eq_if_site_lt (push ξ) (by omega)]
        have E : (w+1-j-1).toNat=(w-j-1).toNat+1 := by omega
        rw [E]; rfl

lemma absoluteLayout_push_false_idle (w : ℤ) (ξ : State) :
    refresh (w+1,false) (absoluteLayout w ξ) = absoluteLayout w ξ := by
  funext j
  by_cases H : j=w+1
  · subst j
    have H' := absoluteLayout_ahead w (w+1) ξ (by omega : w<w+1)
    simp [refresh,H']
  · simp [refresh,H]

lemma absoluteLayout_pop_false (w : ℤ) (ξ : State) :
    refresh (w,false) (absoluteLayout w ξ) =
      if ξ 0 then absoluteLayout (w-1) (pop ξ) else absoluteLayout w ξ := by
  have HL : absoluteLayout w ξ (w-1)=ξ 0 := by simpa only [Nat.cast_zero,sub_zero] using absoluteLayout_behind w ξ 0
  have HR := absoluteLayout_ahead w (w+1) ξ (by omega : w<w+1)
  funext j
  by_cases hξ : ξ 0
  · simp only [hξ,if_true,refresh,HL,HR,Bool.or_false,and_true]
    by_cases hj : j=w
    · subst j
      simp only [if_true]
      exact (absoluteLayout_ahead (w-1) w (pop ξ) (by omega)).symm
    · rw [if_neg hj]
      by_cases hA : w<j
      · rw [absoluteLayout_ahead w j ξ hA,absoluteLayout_ahead (w-1) j (pop ξ) (by omega)]
      · by_cases hW : j=w-1
        · subst j
          rw [HL,absoluteLayout_at]; exact hξ
        · have hL : j<w-1 := by omega
          rw [layout_eq_if_site_lt ξ (by omega),layout_eq_if_site_lt _ hL]
          unfold pop
          rw [if_pos hξ]
          congr 1 <;> omega
  · have E : ξ 0=false := Bool.eq_false_of_not_eq_true hξ
    simp [refresh,HL,HR,E]

lemma absoluteLayout_front_true_idle (w : ℤ) (ξ : State) :
    refresh (w,true) (absoluteLayout w ξ) = absoluteLayout w ξ := by
  funext j
  by_cases hj : j=w
  · subst j
    simp [refresh,absoluteLayout_at]
  · simp [refresh,hj]

lemma absoluteLayout_far_ahead_idle (w j : ℤ) (ξ : State) (b : Bool) (hj : w+1<j) :
    refresh (j,b) (absoluteLayout w ξ) = absoluteLayout w ξ := by
  funext k
  have H1 := absoluteLayout_ahead w (j-1) ξ (by omega)
  have H2 := absoluteLayout_ahead w (j+1) ξ (by omega)
  simp [refresh,H1,H2]

/-- Below the front, line legality is identical to the pinned interior
legality, including its nontrivial first-site boundary. -/
lemma absoluteLayout_neighbor_rule (w : ℤ) (ξ : State) (i : ℕ) :
    (absoluteLayout w ξ ((w-(i:ℤ)-1)-1) || absoluteLayout w ξ ((w-(i:ℤ)-1)+1)) = legal ξ i := by
  have H1 : (w-(i:ℤ)-1)-1=w-((i+1:ℕ):ℤ)-1 := by push_cast; ring
  rw [H1,absoluteLayout_behind]
  cases i with
  | zero => simp [legal]
  | succ i =>
    have H2 : (w-((i+1:ℕ):ℤ)-1)+1=w-(i:ℤ)-1 := by push_cast; ring
    rw [H2,absoluteLayout_behind]
    simp [legal,Bool.or_comm]

lemma absoluteLayout_behind_refresh (w : ℤ) (ξ : State) (i : ℕ) (b : Bool) :
    refresh (w-(i:ℤ)-1,b) (absoluteLayout w ξ) = absoluteLayout w (legalRefresh ξ i b) := by
  funext j
  unfold refresh
  rw [show (w-(i:ℤ)-1,b).1=w-(i:ℤ)-1 from rfl,absoluteLayout_neighbor_rule]
  by_cases H : j<w
  · rw [layout_eq_if_site_lt _ H,layout_eq_if_site_lt _ H]
    have E : (w-j-1).toNat=i ↔ j=w-(i:ℤ)-1 := by omega
    simp only [legalRefresh,E]
  · have J : j≠w-(i:ℤ)-1 := by omega
    rw [if_neg (fun h=>J h.1)]
    by_cases E : j=w
    · subst j; simp
    · rw [absoluteLayout_ahead _ _ _ (by omega),absoluteLayout_ahead _ _ _ (by omega)]

#print axioms absoluteLayout_push_true
#print axioms absoluteLayout_pop_false
#print axioms absoluteLayout_behind_refresh
end FA1FLine
