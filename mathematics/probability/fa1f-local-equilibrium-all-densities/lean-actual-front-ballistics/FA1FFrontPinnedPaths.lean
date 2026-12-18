import FA1FFrontStationarity
open scoped BigOperators Topology
noncomputable section
namespace FA1FFront

def pinnedEnabled {m : ℕ} (u : FiniteState m) (i : Fin m) : Prop :=
  i.val=0 ∨ ∃ j : Fin m, j.val+1=i.val ∧ u j=true

def pinnedReach {m : ℕ} (u v : FiniteState m) : Prop :=
  ∃ i : Fin m, pinnedEnabled u i ∧ ∀ j : Fin m, j≠i→u j=v j

lemma pinnedEnabled_full {m : ℕ} {u : FiniteState m} {i : Fin m} (H : pinnedEnabled u i)
    (x : State) (hx : restrictState m x=u) : legal x i.val=true := by
  rcases H with H|⟨j,Hj,Hx⟩
  · simp [legal,H]
  · have E : i.val-1=j.val := by omega
    have X : x j.val=true := by
      exact (congrFun hx j).trans Hx
    simp [legal,E,X]

lemma pinnedReach_symm {m : ℕ} {u v : FiniteState m} (H : pinnedReach u v) :
    pinnedReach v u := by
  obtain ⟨i,H,h⟩ := H
  refine ⟨i,?_,fun j hj=>(h j hj).symm⟩
  rcases H with H|⟨j,hj,Hj⟩
  · exact Or.inl H
  · exact Or.inr ⟨j,hj,(h j (fun E=>by rw [E] at hj; omega)).symm.trans Hj⟩

def filledInitial {m : ℕ} (u : FiniteState m) (k : ℕ) : FiniteState m :=
  fun j=>if j.val<k then true else u j

lemma pinnedReach_fill {m : ℕ} (u : FiniteState m) (k : ℕ) (hk : k<m) :
    pinnedReach (filledInitial u k) (filledInitial u (k+1)) := by
  let i : Fin m := ⟨k,hk⟩
  refine ⟨i,?_,?_⟩
  · by_cases H : k=0
    · exact Or.inl H
    · let j : Fin m := ⟨k-1,by omega⟩
      refine Or.inr ⟨j,?_,?_⟩
      · change k-1+1=k
        omega
      · unfold filledInitial
        exact if_pos (show k-1<k by omega)
  · intro j hj
    have E : j.val≠k := fun C=>hj (Fin.ext C)
    have E' : j.val<k+1 ↔ j.val<k := by omega
    simp only [filledInitial, E']

theorem pinned_path_to_full {m : ℕ} (u : FiniteState m) :
    Relation.ReflTransGen pinnedReach u (fun _=>true) := by
  have H (k : ℕ) (hm : k≤m) : Relation.ReflTransGen pinnedReach u (filledInitial u k) := by
    induction k with
    | zero =>
      have E : filledInitial u 0=u := by funext j; simp [filledInitial]
      rw [E]
    | succ k ih =>
      exact (ih (by omega)).tail (pinnedReach_fill u k (by omega))
  have E : filledInitial u m=(fun _=>true) := by funext j; simp [filledInitial,j.isLt]
  rw [← E]
  exact H m le_rfl

theorem pinned_prefix_irreducible {m : ℕ} (u v : FiniteState m) :
    Relation.ReflTransGen pinnedReach u v := by
  exact (pinned_path_to_full u).trans (Relation.ReflTransGen.symmetric (fun _ _=>pinnedReach_symm) (pinned_path_to_full v))

end FA1FFront
