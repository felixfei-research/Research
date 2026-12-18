import FA1FFrontBoundaryLimit
open scoped BigOperators
noncomputable section
namespace FA1FFront

/-- Only an actual vacancy inside the block can enable an update.
There is no pinned vacancy in this comparison block. -/
def blockEnabled {n : ℕ} (u : FiniteState n) (i : Fin n) : Prop :=
  ∃ k : Fin n, (k.val+1=i.val ∨ i.val+1=k.val) ∧ u k=true

def blockMove {n : ℕ} (u v : FiniteState n) : Prop :=
  ∃ i : Fin n, blockEnabled u i ∧ ∀ j : Fin n, j≠i→u j=v j

lemma blockMove_symm {n : ℕ} {u v : FiniteState n} (H : blockMove u v) : blockMove v u := by
  obtain ⟨i,⟨k,hk,hv⟩,h⟩ := H
  have E : k≠i := by
    rintro rfl
    rcases hk with h'|h' <;> omega
  exact ⟨i,⟨k,hk,(h k E).symm.trans hv⟩,fun j hj=>(h j hj).symm⟩

def fillBlockInterval {n : ℕ} (u : FiniteState n) (a b : ℕ) : FiniteState n :=
  fun j => if a ≤ j.val ∧ j.val ≤ b then true else u j

lemma growBlockRight {n : ℕ} (u : FiniteState n) {a b : ℕ} (hab : a≤b) (hb : b+1<n) :
    blockMove (fillBlockInterval u a b) (fillBlockInterval u a (b+1)) := by
  let i : Fin n := ⟨b+1,hb⟩
  let k : Fin n := ⟨b,by omega⟩
  refine ⟨i,⟨k,Or.inl rfl,?_⟩,?_⟩
  · exact if_pos ⟨hab,le_rfl⟩
  · intro j hj
    have E : j.val≠b+1 := fun H => hj (Fin.ext H)
    have H : (a≤j.val ∧ j.val≤b) ↔ (a≤j.val ∧ j.val≤b+1) := by omega
    simp [fillBlockInterval,H]

lemma growBlockLeft {n : ℕ} (u : FiniteState n) {a b : ℕ} (hab : a+1≤b) (hb : b<n) :
    blockMove (fillBlockInterval u (a+1) b) (fillBlockInterval u a b) := by
  let i : Fin n := ⟨a,by omega⟩
  let k : Fin n := ⟨a+1,by omega⟩
  refine ⟨i,⟨k,Or.inr rfl,?_⟩,?_⟩
  · exact if_pos ⟨le_rfl,hab⟩
  · intro j hj
    have E : j.val≠a := fun H => hj (Fin.ext H)
    have H : (a+1≤j.val ∧ j.val≤b) ↔ (a≤j.val ∧ j.val≤b) := by omega
    simp [fillBlockInterval,H]

lemma block_path_to_full {n : ℕ} (u : FiniteState n) (seed : Fin n) (hv : u seed=true) :
    Relation.ReflTransGen blockMove u (fun _=>true) := by
  have E : fillBlockInterval u seed.val seed.val=u := by
    funext j
    unfold fillBlockInterval
    split
    · rename_i h
      have hj : j=seed := Fin.ext (by omega)
      simp [hj,hv]
    · rfl
  have hr (k : ℕ) (hk : seed.val+k<n) :
      Relation.ReflTransGen blockMove u (fillBlockInterval u seed.val (seed.val+k)) := by
    induction k with
    | zero => rw [Nat.add_zero,E]
    | succ k ih =>
        exact (ih (by omega)).tail (growBlockRight u (by omega) (by omega))
  let B := n-1
  have b0 : B<n := by have := seed.isLt; dsimp [B]; omega
  have bs : seed.val≤B := by dsimp [B]; omega
  have H : seed.val+(B-seed.val)=B := by omega
  have hbase : Relation.ReflTransGen blockMove u (fillBlockInterval u seed.val B) := by
    simpa only [H] using hr (B-seed.val) (by rw [H]; exact b0)
  have hl (k : ℕ) (hk : k≤seed.val) :
      Relation.ReflTransGen blockMove u (fillBlockInterval u (seed.val-k) B) := by
    induction k with
    | zero => simpa using hbase
    | succ k ih =>
        have E' : seed.val-(k+1)+1=seed.val-k := by omega
        have H' := growBlockLeft u (a:=seed.val-(k+1)) (b:=B) (by omega) b0
        rw [E'] at H'
        exact (ih (by omega)).tail H'
  have h := hl seed.val le_rfl
  have E' : fillBlockInterval u (seed.val-seed.val) B = (fun _=>true) := by
    funext j
    apply if_pos
    unfold B
    omega
  rw [E'] at h
  exact h

/-- Every pair in the genuinely nonempty sector is joined by internal legal FA moves. -/
theorem remote_block_nonempty_irreducible {n : ℕ} (u v : FiniteState n)
    (hu : ∃ i,u i=true) (hv : ∃ i,v i=true) :
    Relation.ReflTransGen blockMove u v := by
  obtain ⟨i,hi⟩ := hu
  obtain ⟨j,hj⟩ := hv
  exact (block_path_to_full u i hi).trans
    (Relation.ReflTransGen.symmetric (fun _ _=>blockMove_symm) (block_path_to_full v j hj))

lemma remote_block_healthy_no_move {n : ℕ} (v : FiniteState n) :
    ¬blockMove (fun _=>false) v := by
  rintro ⟨i,⟨k,_,h⟩,_⟩
  cases h

#print axioms remote_block_nonempty_irreducible
end FA1FFront
