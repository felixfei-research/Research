import FA1FSubsetAverageCauchy
noncomputable section
open scoped BigOperators
namespace FA1FLine

def tailSites (k j : ℕ) : Finset (Fin k) := Finset.univ.filter (fun i=>j ≤ i.val)

def prefixAvg {X : Type*} [Fintype X] {k : ℕ} (π : X→ℝ) (f : (Fin k→X)→ℝ)
    (j : ℕ) : (Fin k→X)→ℝ := avgOn π (tailSites k j) f

def prefixDiff {X : Type*} [Fintype X] {k : ℕ} (π : X→ℝ) (f : (Fin k→X)→ℝ)
    (j : ℕ) : (Fin k→X)→ℝ := prefixAvg π f (j+1)-prefixAvg π f j

theorem tailSites_succ {k j : ℕ} (hj : j<k) :
    tailSites k j=insert ⟨j,hj⟩ (tailSites k (j+1)) := by
  ext i
  simp only [tailSites,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
  constructor
  · intro H
    rcases eq_or_lt_of_le H with E|L
    · left;apply Fin.ext;exact E.symm
    · right;omega
  · rintro (H|H)
    · subst i;simp
    · omega

theorem prefixAvg_succ_proj {X : Type*} [Fintype X] {k j : ℕ}
    (π : X→ℝ) (f : (Fin k→X)→ℝ) (hj : j<k) :
    prefixAvg π f j=coordAvg π ⟨j,hj⟩ (prefixAvg π f (j+1)) := by
  unfold prefixAvg
  rw [tailSites_succ hj,avgOn_insert]
  simp [tailSites]

theorem prefixAvg_fixed {X : Type*} [Fintype X] {k j : ℕ}
    (π : X→ℝ) (Hπ : ∑ x,π x=1) (f : (Fin k→X)→ℝ) (i : Fin k) (hi : j ≤ i.val) :
    coordAvg π i (prefixAvg π f j)=prefixAvg π f j :=
  avgOn_fixed_coord π Hπ _ i (by simp [tailSites,hi]) f

theorem prefixDiff_as_tail_projection {X : Type*} [Fintype X] {k j : ℕ}
    (π : X→ℝ) (f : (Fin k→X)→ℝ) (hj : j<k) :
    prefixDiff π f j=prefixAvg π (f-coordAvg π ⟨j,hj⟩ f) (j+1) := by
  unfold prefixDiff
  have E := prefixAvg_succ_proj π f hj
  rw [E]
  unfold prefixAvg
  rw [avgOn_sub,avgOn_coordAvg_comm]

theorem prefixDiff_killed {X : Type*} [Fintype X] {k j : ℕ}
    (π : X→ℝ) (Hπ : ∑ x,π x=1) (f : (Fin k→X)→ℝ) (hj : j<k) :
    coordAvg π ⟨j,hj⟩ (prefixDiff π f j)=0 := by
  unfold prefixDiff
  rw [coordAvg_sub,prefixAvg_succ_proj π f hj,coordAvg_idem π Hπ,sub_self]

theorem prefixDiff_orthogonal_lower {X : Type*} [Fintype X] {k j a : ℕ}
    (π : X→ℝ) (Hπ : ∑ x,π x=1) (f : (Fin k→X)→ℝ) (hj : j<k) (ha : a≤j) :
    prodInner π (prefixAvg π f j-prefixAvg π f a) (prefixDiff π f j)=0 := by
  let i : Fin k := ⟨j,hj⟩
  let g := prefixAvg π f j-prefixAvg π f a
  have Hg : coordAvg π i g=g := by
    unfold g
    rw [coordAvg_sub,prefixAvg_fixed π Hπ f i le_rfl,prefixAvg_fixed π Hπ f i ha]
  calc
    _ = prodInner π (coordAvg π i g) (prefixDiff π f j) := by rw [Hg]
    _ = prodInner π g (coordAvg π i (prefixDiff π f j)) := (coordAvg_selfAdjoint π i g _).symm
    _ = 0 := by rw [prefixDiff_killed π Hπ f hj];simp [prodInner,weightedMean]

theorem prefixDiff_window_norm {X : Type*} [Fintype X] {k a b : ℕ}
    (π : X→ℝ) (Hπ : ∑ x,π x=1) (f : (Fin k→X)→ℝ) (hab : a≤b) (hb : b≤k) :
    prodNormSq π (prefixAvg π f b-prefixAvg π f a) =
      ∑ j∈Finset.Ico a b,prodNormSq π (prefixDiff π f j) := by
  induction b,hab using Nat.le_induction with
  | base => simp [prodNormSq,weightedMean]
  | succ b hab ih =>
    have hb' : b<k := by omega
    have E : prefixAvg π f (b+1)-prefixAvg π f a =
      (prefixAvg π f b-prefixAvg π f a)+prefixDiff π f b := by
      unfold prefixDiff;abel
    rw [E,prodNormSq_add,prefixDiff_orthogonal_lower π Hπ f hb' hab,mul_zero,add_zero,
      ih (by omega),Finset.sum_Ico_succ_top hab]

theorem prefixAvg_end {X : Type*} [Fintype X] {k : ℕ}
    (π : X→ℝ) (f : (Fin k→X)→ℝ) :
    prefixAvg π f k=f := by
  have E : tailSites k k=∅ := by
    ext i;simp [tailSites,not_le.mpr i.isLt]
  simp [prefixAvg,E]

theorem prefixAvg_start {X : Type*} [Fintype X] {k : ℕ}
    (π : X→ℝ) (Hπ : ∑ x,π x=1) (f : (Fin k→X)→ℝ) :
    prefixAvg π f 0=fun _=>weightedMean (productWeight π k) f := by
  have E : tailSites k 0=Finset.univ := by simp [tailSites]
  funext x
  rw [prefixAvg,E,avgOn_univ_mean π Hπ]

theorem prefixDiff_variance_sum {X : Type*} [Fintype X] {k : ℕ}
    (π : X→ℝ) (Hπ : ∑ x,π x=1) (f : (Fin k→X)→ℝ) :
    weightedVariance (productWeight π k) f =
      ∑ j∈Finset.range k,prodNormSq π (prefixDiff π f j) := by
  have E := prefixDiff_window_norm (a:=0) (b:=k) π Hπ f (Nat.zero_le k) le_rfl
  rw [prefixAvg_start π Hπ,prefixAvg_end] at E
  have R : Finset.Ico 0 k=Finset.range k := by ext j;simp
  rwa [R] at E

#print axioms prefixDiff_as_tail_projection
#print axioms prefixDiff_window_norm
#print axioms prefixDiff_variance_sum
end FA1FLine
