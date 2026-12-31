import FA1FPinnedWindowMask
import FA1FLocalAverageMinorization
noncomputable section
open scoped BigOperators
namespace FA1FLine
attribute [local instance] Classical.propDecidable

def pinnedRightEnabled {k : ℕ} (i : Fin k) (x : Fin k→Bool) : Prop :=
  i.val+1=k ∨ ∃ j : Fin k,j.val=i.val+1 ∧ x j=true

def pinnedRightEdge {k : ℕ} (f : (Fin k→Bool)→ℝ) (i : Fin k) (x : Fin k→Bool) : ℝ :=
  if pinnedRightEnabled i x then (f (toggle i x)-f x)^2 else 0

theorem pinnedRightEdge_nonneg {k : ℕ} (f : (Fin k→Bool)→ℝ) (i : Fin k) (x : Fin k→Bool) :
    0≤pinnedRightEdge f i x := by unfold pinnedRightEdge;split <;> positivity

def localSites (k j ℓ : ℕ) : Finset (Fin k) := Finset.univ.filter (fun i=>j ≤ i.val ∧ i.val<j+ℓ)

theorem mem_localSites {k j ℓ : ℕ} (i : Fin k) : i∈localSites k j ℓ ↔ j ≤ i.val ∧ i.val<j+ℓ := by
  simp [localSites]

theorem localSites_card_le (k j ℓ : ℕ) : (localSites k j ℓ).card≤ℓ := by
  have H : (localSites k j ℓ).map Fin.valEmbedding ⊆ Finset.Ico j (j+ℓ) := by
    intro n hn;obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hn
    exact Finset.mem_Ico.mpr ((mem_localSites i).mp hi)
  have E := Finset.card_le_card H
  rwa [Finset.card_map,Nat.card_Ico,Nat.add_sub_cancel_left] at E

def seedAt {k : ℕ} (x : Fin k→Bool) (t : ℕ) : Prop :=
  t=k ∨ ∃ i : Fin k,i.val=t ∧ x i=true

theorem window_good_seed {k j ℓ : ℕ} (hj : j<k) (x : Fin k→Bool)
    (hgood : windowBad k j ℓ x=0) :
    ∃ t : ℕ,j<t ∧ t≤k ∧ t≤j+ℓ ∧ seedAt x t := by
  by_cases H : j+ℓ<k
  · have E : coordProduct (windowSites k j ℓ) healthyIndicator x=0 := by
      simpa [windowBad,H] using hgood
    by_contra N
    have K : ∀ i∈windowSites k j ℓ,x i=false := by
      intro i hi
      cases hx:x i
      · rfl
      · exfalso;apply N
        have M : j+1 ≤ i.val ∧ ¬(windowEnd k j ℓ ≤ i.val) := by
          simpa [windowSites,tailSites] using hi
        have M' : i.val<j+ℓ+1 := by
          unfold windowEnd at M;omega
        exact ⟨i.val,by omega,i.isLt.le,by omega,Or.inr ⟨i,rfl,hx⟩⟩
    unfold coordProduct at E
    have D : ∏ i∈windowSites k j ℓ,healthyIndicator (x i)=1 := by
      apply Finset.prod_eq_one
      intro i hi
      simp [healthyIndicator,K i hi]
    rw [D] at E;norm_num at E
  · exact ⟨k,hj,le_rfl,by omega,Or.inl rfl⟩

def fillSuffix {k : ℕ} (x : Fin k→Bool) (a t : ℕ) (i : Fin k) : Bool :=
  if a ≤ i.val ∧ i.val<t then true else x i

theorem fillSuffix_end {k : ℕ} (x : Fin k→Bool) (t : ℕ) :
    fillSuffix x t t=x := by
  funext i;simp [fillSuffix]

theorem fillSuffix_step {k a t : ℕ} (x : Fin k→Bool) (ha : a<t) (ht : t≤k) :
    fillSuffix x a t=Function.update (fillSuffix x (a+1) t) ⟨a,by omega⟩ true := by
  funext i
  by_cases E : i=⟨a,by omega⟩
  · subst i;simp [fillSuffix,ha]
  · rw [Function.update_of_ne E]
    have H : (a ≤ i.val ∧ i.val<t) ↔ (a+1 ≤ i.val ∧ i.val<t) := by
      have hne : i.val≠a := fun h=>E (Fin.ext h)
      omega
    simp only [fillSuffix,H]

theorem fillSuffix_fixed_outside {k j ℓ a t : ℕ} (x : Fin k→Bool)
    (ha : j≤a) (ht : t≤j+ℓ) (i : Fin k) (hi : i∉localSites k j ℓ) :
    fillSuffix x a t i=x i := by
  simp only [mem_localSites,not_and] at hi
  unfold fillSuffix
  rw [if_neg]
  intro H
  exact hi (ha.trans H.1) (H.2.trans_le ht)

theorem fillSuffix_pinned_step {k a t : ℕ} (x : Fin k→Bool)
    (ha : a<t) (ht : t≤k) (hs : seedAt x t) :
    pinnedRightEnabled ⟨a,by omega⟩ (fillSuffix x (a+1) t) := by
  change a+1=k ∨ ∃ j : Fin k,j.val=a+1 ∧ fillSuffix x (a+1) t j=true
  by_cases H : a+1=t
  · rcases hs with e|⟨i,hi,hxi⟩
    · exact Or.inl (by omega)
    · right;refine ⟨i,by omega,?_⟩
      unfold fillSuffix
      rw [if_neg (by omega)]
      exact hxi
  · right
    have Hlt : a+1<t := by omega
    exact ⟨⟨a+1,by omega⟩,rfl,by simp [fillSuffix,Hlt]⟩

theorem fillSuffix_toggle_comm {k j a t : ℕ} (x : Fin k→Bool) (hj : j<k) (ha : j<a) :
    fillSuffix (toggle ⟨j,hj⟩ x) a t = toggle ⟨j,hj⟩ (fillSuffix x a t) := by
  funext i
  by_cases H : i=⟨j,hj⟩
  · subst i;simp [fillSuffix,toggle,not_le.mpr ha]
  · simp [fillSuffix,toggle,H]

theorem seedAt_toggle_below {k j t : ℕ} (x : Fin k→Bool) (hj : j<k) (H : j<t) (hs : seedAt x t) :
    seedAt (toggle ⟨j,hj⟩ x) t := by
  rcases hs with e|⟨i,hi,hxi⟩
  · exact Or.inl e
  · right;refine ⟨i,hi,?_⟩
    have hne : i≠⟨j,hj⟩ := fun E=>by subst i;simp at hi;omega
    simp [toggle,hne,hxi]

theorem toggle_fixed_outside {k j ℓ : ℕ} (x : Fin k→Bool) (hj : j<k) (hℓ : 0<ℓ)
    (i : Fin k) (hi : i∉localSites k j ℓ) :
    toggle ⟨j,hj⟩ x i=x i := by
  have hne : i≠⟨j,hj⟩ := fun E=>by subst i;apply hi;exact (mem_localSites _).mpr ⟨le_rfl,by change j<j+ℓ;omega⟩
  simp [toggle,hne]

#print axioms window_good_seed
#print axioms fillSuffix_pinned_step
#print axioms fillSuffix_toggle_comm
end FA1FLine
