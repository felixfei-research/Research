import GinibreEdgeMaxMarkTransfer

open MeasureTheory Filter Set
open scoped ENNReal Topology Real
namespace GinibreWall
noncomputable section
open Classical
set_option maxHeartbeats 3200000

def edgeTangentialBin (s : ℝ) (m : ℕ) (v : ℝ) : ℕ :=
  Nat.floor ((v-s)*(m+1:ℝ))

lemma edgeTangentialBin_mono (s : ℝ) (m : ℕ) : Monotone (edgeTangentialBin s m) := by
  intro v w hv
  apply Nat.floor_mono
  exact mul_le_mul_of_nonneg_right (sub_le_sub_right hv _) (by positivity)

lemma edgeTangentialBin_width (s : ℝ) (m : ℕ) (v w : ℝ) (hv : s ≤ v) (hw : s ≤ w)
    (h : edgeTangentialBin s m v = edgeTangentialBin s m w) : |v-w| ≤ 1/(m+1:ℝ) := by
  let a := (m:ℝ)+1
  have ha : 0 < a := by unfold a; positivity
  let b := edgeTangentialBin s m v
  have h₁ := (Nat.floor_eq_iff (mul_nonneg (sub_nonneg.mpr hv) ha.le)).mp
    (show Nat.floor ((v-s)*a) = b from rfl)
  have h₂ := (Nat.floor_eq_iff (mul_nonneg (sub_nonneg.mpr hw) ha.le)).mp
    (show Nat.floor ((w-s)*a) = b from h.symm)
  apply (le_div_iff₀ ha).2
  have hlin : |(v-w)*a| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [h₁.1,h₁.2,h₂.1,h₂.2]
  simpa [abs_mul,abs_of_pos ha] using hlin

def edgeGridQueries (B : Set (ℝ × ℝ)) (s V t q : ℝ) (m : ℕ) :
    Option (Fin (edgeTangentialBin s m V+1) × Bool) → Set (ℝ × ℝ)
  | none => B ∩ {p | t < p.2}
  | some (j,true) => B ∩ {p | edgeTangentialBin s m p.2 = j.val ∧ p.1 ≤ q}
  | some (j,false) => B ∩ {p | edgeTangentialBin s m p.2 = j.val ∧ q < p.1}

lemma edgeGridQueries_subset (B : Set (ℝ × ℝ)) (s V t q : ℝ) (m : ℕ)
    (i : Option (Fin (edgeTangentialBin s m V+1) × Bool)) :
    edgeGridQueries B s V t q m i ⊆ B := by
  cases i with
  | none => exact inter_subset_left
  | some i => rcases i with ⟨j,_|_⟩ <;> exact inter_subset_left

lemma edgeGridQueries_measurable (B : Set (ℝ × ℝ)) (hB : MeasurableSet B)
    (s V t q : ℝ) (m : ℕ) (hSB : ∀ p ∈ B, s ≤ p.2)
    (i : Option (Fin (edgeTangentialBin s m V+1) × Bool)) :
    MeasurableSet (edgeGridQueries B s V t q m i) := by
  have hb (j : Fin (edgeTangentialBin s m V+1)) :
      MeasurableSet (B ∩ {p | edgeTangentialBin s m p.2 = j.val}) := by
    have he : B ∩ {p | edgeTangentialBin s m p.2 = j.val} =
        B ∩ {p | (j.val:ℝ) ≤ (p.2-s)*(m+1:ℝ) ∧ (p.2-s)*(m+1:ℝ) < (j.val:ℝ)+1} := by
      ext p
      constructor
      · rintro ⟨hp,hj⟩
        exact ⟨hp,(Nat.floor_eq_iff (mul_nonneg (sub_nonneg.mpr (hSB p hp)) (by positivity))).mp hj⟩
      · rintro ⟨hp,hj⟩
        exact ⟨hp,(Nat.floor_eq_iff (mul_nonneg (sub_nonneg.mpr (hSB p hp)) (by positivity))).mpr hj⟩
    rw [he]
    have hct : Continuous (fun p : ℝ×ℝ => (p.2-s)*(m+1:ℝ)) := by fun_prop
    exact hB.inter ((measurableSet_le measurable_const hct.measurable).inter
      (measurableSet_lt hct.measurable measurable_const))
  cases i with
  | none =>
    exact hB.inter (measurableSet_lt measurable_const measurable_snd)
  | some i =>
    rcases i with ⟨j,_|_⟩
    · change MeasurableSet (B ∩ (_ ∩ _))
      rw [←inter_assoc]
      exact (hb j).inter (measurableSet_lt measurable_const measurable_fst)
    · change MeasurableSet (B ∩ (_ ∩ _))
      rw [←inter_assoc]
      exact (hb j).inter (measurableSet_le measurable_fst measurable_const)

def edgeGoodTopWithin (points B : Set (ℝ × ℝ)) (t q : ℝ) : Prop :=
  ∃ p ∈ points ∩ B, p.2 ≤ t ∧ p.1 ≤ q ∧ ∀ p' ∈ points ∩ B, p'.2 ≤ p.2

def edgeGridTopAcceptance {l : ℕ}
    (pattern : Option (Fin l × Bool) → Bool) : Prop :=
  pattern none = true ∧ ∃ j, pattern (some (j,true)) = false ∧
    ∀ k, j < k → pattern (some (k,true)) = true ∧ pattern (some (k,false)) = true

def edgeGridMixedAcceptance {l : ℕ} (pattern : Option (Fin l × Bool) → Bool) : Prop :=
  ∃ j, pattern (some (j,true)) = false ∧ pattern (some (j,false)) = false

def edgeGridPattern (points B : Set (ℝ × ℝ)) (s V t q : ℝ) (m : ℕ) :
    Option (Fin (edgeTangentialBin s m V+1) × Bool) → Bool :=
  fun i => decide (Disjoint points (edgeGridQueries B s V t q m i))

lemma edgeGridPattern_none (points B : Set (ℝ × ℝ)) (s V t q : ℝ) (m : ℕ) :
    edgeGridPattern points B s V t q m none = true ↔ ∀ p ∈ points ∩ B, p.2 ≤ t := by
  simp only [edgeGridPattern,decide_eq_true_eq,edgeGridQueries,Set.disjoint_left,mem_inter_iff,mem_setOf_eq]
  constructor
  · rintro h p ⟨hp,hb⟩
    exact le_of_not_gt (fun ht => h hp ⟨hb,ht⟩)
  · rintro h p hp ⟨hb,ht⟩
    exact (not_lt_of_ge (h p ⟨hp,hb⟩)) ht

lemma edgeGridPattern_hit_good (points B : Set (ℝ × ℝ)) (s V t q : ℝ) (m : ℕ)
    (j : Fin (edgeTangentialBin s m V+1)) :
    edgeGridPattern points B s V t q m (some (j,true)) = false ↔
      ∃ p ∈ points ∩ B, edgeTangentialBin s m p.2 = j.val ∧ p.1 ≤ q := by
  simp only [edgeGridPattern,decide_eq_false_iff_not,edgeGridQueries,Set.disjoint_left,mem_inter_iff,mem_setOf_eq]
  push_neg
  tauto

lemma edgeGridPattern_hit_bad (points B : Set (ℝ × ℝ)) (s V t q : ℝ) (m : ℕ)
    (j : Fin (edgeTangentialBin s m V+1)) :
    edgeGridPattern points B s V t q m (some (j,false)) = false ↔
      ∃ p ∈ points ∩ B, edgeTangentialBin s m p.2 = j.val ∧ q < p.1 := by
  simp only [edgeGridPattern,decide_eq_false_iff_not,edgeGridQueries,Set.disjoint_left,mem_inter_iff,mem_setOf_eq]
  push_neg
  tauto

theorem edgeGrid_top_sandwich (points B : Set (ℝ × ℝ)) (s V t q : ℝ) (m : ℕ)
    (hB : ∀ p ∈ B, p.2 ≤ V) :
    (edgeGoodTopWithin points B t q →
      edgeGridTopAcceptance (edgeGridPattern points B s V t q m)) ∧
    (edgeGridTopAcceptance (edgeGridPattern points B s V t q m) →
      (∃ p ∈ points ∩ B, ∀ p' ∈ points ∩ B, p'.2 ≤ p.2) →
        edgeGoodTopWithin points B t q ∨
          edgeGridMixedAcceptance (edgeGridPattern points B s V t q m)) := by
  constructor
  · rintro ⟨p,hp,ht,hq,hmax⟩
    have hlim : edgeTangentialBin s m p.2 ≤ edgeTangentialBin s m V :=
      edgeTangentialBin_mono s m (hB p hp.2)
    let j : Fin (edgeTangentialBin s m V+1) := ⟨_,Nat.lt_succ_of_le hlim⟩
    refine ⟨(edgeGridPattern_none ..).2 (fun p' hp' => (hmax p' hp').trans ht),
      j,(edgeGridPattern_hit_good ..).2 ⟨p,hp,rfl,hq⟩,?_⟩
    intro k hk
    constructor
    · by_contra he
      obtain ⟨p',hp',hbin,_⟩ := (edgeGridPattern_hit_good ..).1 ((Bool.not_eq_true _).mp he)
      exact (not_le_of_gt hk) (show k.val ≤ j.val from hbin ▸ edgeTangentialBin_mono s m (hmax p' hp'))
    · by_contra he
      obtain ⟨p',hp',hbin,_⟩ := (edgeGridPattern_hit_bad ..).1 ((Bool.not_eq_true _).mp he)
      exact (not_le_of_gt hk) (show k.val ≤ j.val from hbin ▸ edgeTangentialBin_mono s m (hmax p' hp'))
  · rintro ⟨hvoid,j,hj,hhigh⟩ ⟨p,hp,hmax⟩
    obtain ⟨r,hr,hrj,hrq⟩ := (edgeGridPattern_hit_good ..).1 hj
    by_cases hpq : p.1 ≤ q
    · exact Or.inl ⟨p,hp,(edgeGridPattern_none ..).1 hvoid p hp,hpq,hmax⟩
    · have hlim : edgeTangentialBin s m p.2 ≤ edgeTangentialBin s m V :=
        edgeTangentialBin_mono s m (hB p hp.2)
      let k : Fin (edgeTangentialBin s m V+1) := ⟨_,Nat.lt_succ_of_le hlim⟩
      have hjk : j ≤ k := show j.val ≤ k.val from hrj ▸ edgeTangentialBin_mono s m (hmax r hr)
      have hBad := (edgeGridPattern_hit_bad points B s V t q m k).2 ⟨p,hp,rfl,lt_of_not_ge hpq⟩
      have hkj : k ≤ j := by
        by_contra h
        have he := (hhigh k (lt_of_not_ge h)).2
        rw [hBad] at he
        contradiction
      have he : j = k := le_antisymm hjk hkj
      exact Or.inr ⟨j,hj,he.symm ▸ hBad⟩

#print axioms edgeGrid_top_sandwich
end
end GinibreWall
