import MetaSEPActualSineWeights
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Canonical finite-ring moves, both seams, and zero collisions

Positions enter as sorted integer representatives. The right seam is the
literal last-to-first rotation; the left seam is first-to-last. The sine
identity around pi handles the two oriented order reversals with no parity
restriction. A duplicate in the canonical update has zero sine weight.
-/

noncomputable section

open Finset
open scoped BigOperators

namespace AsymmetricMETASEP

private theorem sineWeight_cons {N : ℕ} (α x : ℝ) (a : Fin N → ℝ) :
    sineWeight α (Fin.cons x a) = (∏ i : Fin N, pairSine α x (a i)) * sineWeight α a := by
  have hq (i j : Fin N) : (i.succ < j.succ) = (i < j) := propext (Nat.succ_lt_succ_iff)
  have hp (j : Fin N) : (0 : Fin (N + 1)) < j.succ := by
    change 0 < j.val + 1
    omega
  have hrow0 : (∏ j : Fin (N + 1), sinePairAt α (Fin.cons x a) 0 j) =
      ∏ j : Fin N, pairSine α x (a j) := by
    rw [Fin.prod_univ_succ]
    simp only [sinePairAt, lt_irrefl, if_false, one_mul, hp, if_true, Fin.cons_zero, Fin.cons_succ]
  have hrow (i : Fin N) : (∏ j : Fin (N + 1), sinePairAt α (Fin.cons x a) i.succ j) =
      ∏ j : Fin N, sinePairAt α a i j := by
    rw [Fin.prod_univ_succ]
    simp only [sinePairAt, not_lt_of_ge (Fin.zero_le i.succ), if_false, one_mul,
      hq, Fin.cons_succ]
  unfold sineWeight
  rw [Fin.prod_univ_succ, hrow0]
  simp only [hrow]

private theorem sineWeight_snoc {N : ℕ} (α x : ℝ) (a : Fin N → ℝ) :
    sineWeight α (Fin.snoc a x) = sineWeight α a * (∏ i : Fin N, pairSine α (a i) x) := by
  have hq (i j : Fin N) : (i.castSucc < j.castSucc) = (i < j) := rfl
  have hrowN : (∏ j : Fin (N + 1), sinePairAt α (Fin.snoc a x) (Fin.last N) j) = 1 := by
    apply Finset.prod_eq_one
    intro j _
    simp [sinePairAt, not_lt_of_ge (Fin.le_last j)]
  have hrow (i : Fin N) : (∏ j : Fin (N + 1), sinePairAt α (Fin.snoc a x) i.castSucc j) =
      (∏ j : Fin N, sinePairAt α a i j) * pairSine α (a i) x := by
    rw [Fin.prod_univ_castSucc]
    simp only [sinePairAt, hq, Fin.snoc_castSucc, Fin.snoc_last, Fin.castSucc_lt_last, if_true]
  unfold sineWeight
  rw [Fin.prod_univ_castSucc, hrowN, mul_one]
  simp only [hrow, Finset.prod_mul_distrib]

private theorem real_pi_minus (x : ℝ) : Real.sin (Real.pi - x) = Real.sin x :=
  Real.sin_pi_sub _

/-- In a true right seam the factors involving the transported endpoint are
reversed and shifted by pi in exactly the matching way. -/
theorem actual_right_seam_weight {N : ℕ} (α L : ℝ) (a : Fin N → ℝ)
    (h : α * L = Real.pi) :
    sineWeight α (Fin.snoc a L) = sineWeight α (Fin.cons (0 : ℝ) a) := by
  rw [sineWeight_snoc, sineWeight_cons, mul_comm (sineWeight α a)]
  apply congrArg (fun z => z * sineWeight α a)
  apply Finset.prod_congr rfl
  intro i _
  unfold pairSine
  rw [sub_zero, mul_sub, h, real_pi_minus]

/-- In a true left seam the raw position is -1 and the canonical last
position is L-1, with every changed sine factor exactly preserved. -/
theorem actual_left_seam_weight {N : ℕ} (α L : ℝ) (a : Fin N → ℝ)
    (h : α * L = Real.pi) :
    sineWeight α (Fin.cons (-1 : ℝ) a) = sineWeight α (Fin.snoc a (L - 1)) := by
  rw [sineWeight_cons, sineWeight_snoc, mul_comm (sineWeight α a)]
  apply congrArg (fun z => z * sineWeight α a)
  apply Finset.prod_congr rfl
  intro i _
  unfold pairSine
  have hv : α * (L - 1 - a i) = Real.pi - α * (a i - (-1)) := by
    rw [← h]
    ring
  rw [hv, real_pi_minus]

private theorem phase_at_L (α L : ℝ) (h : α * L = Real.pi) :
    latticePhase α L = 1 := by
  unfold latticePhase rotation
  rw [mul_assoc, h, Complex.ofReal_mul]
  simpa using Complex.exp_two_pi_mul_I

private theorem phase_at_zero (α : ℝ) : latticePhase α 0 = 1 := by
  simp [latticePhase, rotation_zero]

private theorem phase_at_L_sub_one (α L : ℝ) (h : α * L = Real.pi) :
    latticePhase α (L - 1) = latticePhase α (-1) := by
  rw [sub_eq_add_neg, latticePhase_add, phase_at_L α L h, one_mul]

theorem actual_right_seam_phase_product {N : ℕ} (α L : ℝ) (a : Fin N → ℝ)
    (h : α * L = Real.pi) (w z : ℂ) :
    phaseProduct (fun i => latticePhase α ((Fin.snoc a L : Fin (N + 1) → ℝ) i)) w z =
      phaseProduct (fun i => latticePhase α ((Fin.cons (0 : ℝ) a : Fin (N + 1) → ℝ) i)) w z := by
  unfold phaseProduct
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_succ]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.cons_zero, Fin.cons_succ, phase_at_L α L h, phase_at_zero]
  exact mul_comm _ _

theorem actual_left_seam_phase_product {N : ℕ} (α L : ℝ) (a : Fin N → ℝ)
    (h : α * L = Real.pi) (w z : ℂ) :
    phaseProduct (fun i => latticePhase α ((Fin.cons (-1 : ℝ) a : Fin (N + 1) → ℝ) i)) w z =
      phaseProduct (fun i => latticePhase α ((Fin.snoc a (L - 1) : Fin (N + 1) → ℝ) i)) w z := by
  unfold phaseProduct
  rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.cons_zero, Fin.cons_succ, phase_at_L_sub_one α L h]
  exact mul_comm _ _

/-- An actual collision is a zero factor of the physical sine product. -/
theorem actual_sine_collision_zero {N : ℕ} (α : ℝ) (a : Fin N → ℝ) {i j : Fin N}
    (hne : i ≠ j) (he : a i = a j) : sineWeight α a = 0 := by
  have h (k l : Fin N) (hkl : k < l) (heq : a k = a l) : sineWeight α a = 0 := by
    unfold sineWeight
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    apply Finset.prod_eq_zero (Finset.mem_univ l)
    simp [sinePairAt, hkl, pairSine, heq]
  rcases lt_trichotomy i j with hi | hi | hi
  · exact h i j hi he
  · exact False.elim (hne hi)
  · exact h j i hi he.symm

def realSites {N : ℕ} (a : Fin N → ℤ) (i : Fin N) : ℝ := a i

def canonicalSites {N : ℕ} (L : ℤ) (a : Fin (N + 1) → ℤ) (s : ℤ)
    (i : Fin (N + 1)) : Fin (N + 1) → ℤ :=
  if s = 1 ∧ a i = L - 1 then Fin.cons 0 (fun j => a j.castSucc)
  else if s = -1 ∧ a i = 0 then Fin.snoc (fun j => a j.succ) (L - 1)
  else Function.update a i (a i + s)

def targetSite {N : ℕ} (L : ℤ) (a : Fin (N + 1) → ℤ) (s : ℤ)
    (i : Fin (N + 1)) : ℤ :=
  if s = 1 ∧ a i = L - 1 then 0
  else if s = -1 ∧ a i = 0 then L - 1
  else a i + s

private theorem right_endpoint_is_last {N : ℕ} (L : ℤ) (a : Fin (N + 1) → ℤ)
    (ha : StrictMono a) (hL : ∀ j, a j < L) (i : Fin (N + 1)) (hi : a i = L - 1) :
    i = Fin.last N := by
  by_contra h
  have hlt := ha (lt_of_le_of_ne (Fin.le_last i) h)
  have hb := hL (Fin.last N)
  omega

private theorem left_endpoint_is_first {N : ℕ} (a : Fin (N + 1) → ℤ)
    (ha : StrictMono a) (h0 : ∀ j, 0 ≤ a j) (i : Fin (N + 1)) (hi : a i = 0) :
    i = 0 := by
  by_contra h
  have hlt := ha (lt_of_le_of_ne (Fin.zero_le i) (Ne.symm h))
  have hb := h0 0
  omega

private theorem real_sites_cons {N : ℕ} (a : Fin N → ℤ) (x : ℤ) :
    realSites (Fin.cons x a) = Fin.cons (x : ℝ) (realSites a) := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j <;> simp [realSites]

private theorem real_sites_snoc {N : ℕ} (a : Fin N → ℤ) (x : ℤ) :
    realSites (Fin.snoc a x) = Fin.snoc (realSites a) (x : ℝ) := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [realSites]

private theorem real_sites_shifted {N : ℕ} (a : Fin N → ℤ) (s : ℤ) (i : Fin N) :
    realSites (Function.update a i (a i + s)) = shifted (realSites a) (s : ℝ) i := by
  funext j
  by_cases h : j = i
  · subst j
    simp [realSites, shifted]
  · simp [realSites, shifted, Function.update_of_ne h]

/-- Both phases and weights of the canonical move match the unwrapped one.
This equality includes rejected collisions, whose summand is shown below to
vanish. -/
theorem actual_canonical_and_raw_agree {N : ℕ} (α : ℝ) (L : ℤ)
    (a : Fin (N + 1) → ℤ) (s : ℤ) (i : Fin (N + 1)) (ha : StrictMono a)
    (h0 : ∀ j, 0 ≤ a j) (hL : ∀ j, a j < L) (hαL : α * (L : ℝ) = Real.pi) :
    sineWeight α (realSites (canonicalSites L a s i)) =
        sineWeight α (shifted (realSites a) (s : ℝ) i) ∧
    ∀ w z : ℂ, phaseProduct (fun j => latticePhase α (realSites (canonicalSites L a s i) j)) w z =
        phaseProduct (fun j => latticePhase α (shifted (realSites a) (s : ℝ) i j)) w z := by
  classical
  by_cases hr : s = 1 ∧ a i = L - 1
  · have hi := right_endpoint_is_last L a ha hL i hr.2
    have hau : a (Fin.last N) + 1 = L := by rw [← hi, hr.2]; omega
    have he : Function.update a (Fin.last N) (a (Fin.last N) + 1) =
        Fin.snoc (fun j => a j.castSucc) L := by
      funext j
      refine Fin.lastCases ?_ (fun k => ?_) j
      · simp [hau]
      · simp [Function.update_of_ne (Fin.castSucc_lt_last k).ne]
    have hb : shifted (realSites a) (s : ℝ) i =
        Fin.snoc (fun j => (a j.castSucc : ℝ)) (L : ℝ) := by
      rw [← real_sites_shifted, hi, hr.1, he, real_sites_snoc] <;> rfl
    have hc : realSites (canonicalSites L a s i) = Fin.cons (0 : ℝ) (fun j => (a j.castSucc : ℝ)) := by
      rw [canonicalSites, if_pos hr, real_sites_cons] <;> norm_num <;> rfl
    rw [hb, hc]
    exact ⟨(actual_right_seam_weight α (L : ℝ) _ hαL).symm, fun w z =>
      (actual_right_seam_phase_product α (L : ℝ) _ hαL w z).symm⟩
  · by_cases hl : s = -1 ∧ a i = 0
    · have hi := left_endpoint_is_first a ha h0 i hl.2
      have hau : a 0 + (-1) = -1 := by rw [← hi, hl.2, zero_add]
      have he : Function.update a 0 (a 0 + (-1)) = Fin.cons (-1) (fun j => a j.succ) := by
        funext j
        refine Fin.cases ?_ (fun k => ?_) j
        · simp [hau]
        · simp [Function.update_of_ne k.succ_ne_zero]
      have hb : shifted (realSites a) (s : ℝ) i =
          Fin.cons (-1 : ℝ) (fun j => (a j.succ : ℝ)) := by
        rw [← real_sites_shifted, hi, hl.1, he, real_sites_cons] <;> norm_num <;> rfl
      have hc : realSites (canonicalSites L a s i) =
          Fin.snoc (fun j => (a j.succ : ℝ)) ((L : ℝ) - 1) := by
        rw [canonicalSites, if_neg hr, if_pos hl, real_sites_snoc] <;> push_cast <;> rfl
      rw [hb, hc]
      exact ⟨(actual_left_seam_weight α (L : ℝ) _ hαL).symm, fun w z =>
        (actual_left_seam_phase_product α (L : ℝ) _ hαL w z).symm⟩
    · rw [canonicalSites, if_neg hr, if_neg hl, real_sites_shifted]
      exact ⟨rfl, fun _ _ => rfl⟩

/-- If the proposed wrapped site is occupied by a different particle, the
canonical sine factor is zero. This covers both actual collisions at seams
as well as all internal nearest-neighbor collisions. -/
theorem actual_target_collision_rejected {N : ℕ} (α : ℝ) (L : ℤ) (a : Fin (N + 1) → ℤ)
    (s : ℤ) (i j : Fin (N + 1)) (ha : StrictMono a) (h0 : ∀ k, 0 ≤ a k)
    (hL : ∀ k, a k < L) (hji : j ≠ i) (hc : a j = targetSite L a s i) :
    sineWeight α (realSites (canonicalSites L a s i)) = 0 := by
  classical
  have H : ∀ k l : Fin (N + 1), k ≠ l → canonicalSites L a s i k = canonicalSites L a s i l →
      sineWeight α (realSites (canonicalSites L a s i)) = 0 := by
    intro k l hkl he
    exact actual_sine_collision_zero α _ hkl (congrArg (fun c : ℤ => (c : ℝ)) he)
  by_cases hr : s = 1 ∧ a i = L - 1
  · have hi := right_endpoint_is_last L a ha hL i hr.2
    have hh : a j = 0 := by simpa only [targetSite, if_pos hr] using hc
    have hj : j ≠ Fin.last N := hi ▸ hji
    revert hh hj
    refine Fin.lastCases (motive := fun j => a j = 0 → j ≠ Fin.last N →
      sineWeight α (realSites (canonicalSites L a s i)) = 0) ?_ (fun k => ?_) j
    · intro _ hn; exact False.elim (hn rfl)
    · intro hk _
      apply H k.succ 0 k.succ_ne_zero
      simp [canonicalSites, hr, hk]
  · by_cases hl : s = -1 ∧ a i = 0
    · have hi := left_endpoint_is_first a ha h0 i hl.2
      have hh : a j = L - 1 := by simpa only [targetSite, if_neg hr, if_pos hl] using hc
      have hj : j ≠ 0 := hi ▸ hji
      revert hh hj
      refine Fin.cases (motive := fun j => a j = L - 1 → j ≠ 0 →
        sineWeight α (realSites (canonicalSites L a s i)) = 0) ?_ (fun k => ?_) j
      · intro _ hn; exact False.elim (hn rfl)
      · intro hk _
        apply H k.castSucc (Fin.last N) (Fin.castSucc_lt_last k).ne
        simp [canonicalSites, hr, hl, hk]
    · have hh : a j = a i + s := by simpa only [targetSite, if_neg hr, if_neg hl] using hc
      apply H j i hji
      simp [canonicalSites, hr, hl, Function.update_of_ne hji, hh]

private theorem sorted_cons {N : ℕ} (a : Fin N → ℤ) (x : ℤ)
    (ha : StrictMono a) (hx : ∀ j, x < a j) : StrictMono (Fin.cons x a) := by
  intro i
  refine Fin.cases (motive := fun i => ∀ j : Fin (N + 1), i < j →
    (Fin.cons x a : Fin (N + 1) → ℤ) i < (Fin.cons x a : Fin (N + 1) → ℤ) j) ?_ (fun k => ?_) i
  · intro j
    refine Fin.cases (motive := fun j : Fin (N + 1) => (0 : Fin (N + 1)) < j →
      (Fin.cons x a : Fin (N + 1) → ℤ) 0 < (Fin.cons x a : Fin (N + 1) → ℤ) j) ?_ (fun l => ?_) j
    · intro h; exact False.elim ((lt_irrefl _) h)
    · intro _; simpa using hx l
  · intro j
    refine Fin.cases (motive := fun j : Fin (N + 1) => k.succ < j →
      (Fin.cons x a : Fin (N + 1) → ℤ) k.succ < (Fin.cons x a : Fin (N + 1) → ℤ) j) ?_ (fun l => ?_) j
    · intro h; exact False.elim (not_lt_of_ge (Fin.zero_le _) h)
    · intro h
      have hkl : k < l := Nat.succ_lt_succ_iff.mp h
      simpa using ha hkl

private theorem sorted_snoc {N : ℕ} (a : Fin N → ℤ) (x : ℤ)
    (ha : StrictMono a) (hx : ∀ j, a j < x) : StrictMono (Fin.snoc a x) := by
  intro i
  refine Fin.lastCases (motive := fun i => ∀ j : Fin (N + 1), i < j →
    (Fin.snoc a x : Fin (N + 1) → ℤ) i < (Fin.snoc a x : Fin (N + 1) → ℤ) j) ?_ (fun k => ?_) i
  · intro j h; exact False.elim (not_lt_of_ge (Fin.le_last j) h)
  · intro j
    refine Fin.lastCases (motive := fun j : Fin (N + 1) => k.castSucc < j →
      (Fin.snoc a x : Fin (N + 1) → ℤ) k.castSucc < (Fin.snoc a x : Fin (N + 1) → ℤ) j) ?_ (fun l => ?_) j
    · intro _; simpa using hx k
    · intro h
      have hkl : k < l := h
      simpa using ha hkl

/-- The allowed nearest-neighbor representative map lands in the actual
sorted ring configurations, including both crossing seams. -/
theorem allowed_canonical_sites_strict {N : ℕ} (L : ℤ) (a : Fin (N + 1) → ℤ)
    (s : ℤ) (i : Fin (N + 1)) (ha : StrictMono a) (h0 : ∀ j, 0 ≤ a j)
    (hL : ∀ j, a j < L) (hs : s = 1 ∨ s = -1)
    (hAllow : ∀ j, j ≠ i → a j ≠ targetSite L a s i) :
    StrictMono (canonicalSites L a s i) ∧
    (∀ j, 0 ≤ canonicalSites L a s i j) ∧ (∀ j, canonicalSites L a s i j < L) := by
  classical
  have hLp : 0 < L := (h0 0).trans_lt (hL 0)
  by_cases hr : s = 1 ∧ a i = L - 1
  · have hi := right_endpoint_is_last L a ha hL i hr.2
    have hp (k : Fin N) : 0 < a k.castSucc := by
      have hk := hAllow k.castSucc (hi.symm ▸ (Fin.castSucc_lt_last k).ne)
      have hj : a k.castSucc ≠ 0 := by simpa only [targetSite, if_pos hr] using hk
      exact lt_of_le_of_ne (h0 _) hj.symm
    have hm : StrictMono (fun j : Fin N => a j.castSucc) := fun _ _ h => ha h
    simp only [canonicalSites, if_pos hr]
    refine ⟨sorted_cons _ _ hm hp, ?_, ?_⟩
    · intro j
      refine Fin.cases (motive := fun j => 0 ≤ (Fin.cons (0 : ℤ) (fun k : Fin N => a k.castSucc) : Fin (N + 1) → ℤ) j)
        (by simp) (fun k => by simpa using h0 k.castSucc) j
    · intro j
      refine Fin.cases (motive := fun j => (Fin.cons (0 : ℤ) (fun k : Fin N => a k.castSucc) : Fin (N + 1) → ℤ) j < L)
        (by simpa using hLp) (fun k => by simpa using hL k.castSucc) j
  · by_cases hl : s = -1 ∧ a i = 0
    · have hi := left_endpoint_is_first a ha h0 i hl.2
      have hp (k : Fin N) : a k.succ < L - 1 := by
        have hk := hAllow k.succ (hi.symm ▸ k.succ_ne_zero)
        have hj : a k.succ ≠ L - 1 := by simpa only [targetSite, if_neg hr, if_pos hl] using hk
        have hkl := hL k.succ
        omega
      have hm : StrictMono (fun j : Fin N => a j.succ) := by
        intro k l h
        exact ha (Nat.succ_lt_succ_iff.mpr h)
      simp only [canonicalSites, if_neg hr, if_pos hl]
      refine ⟨sorted_snoc _ _ hm hp, ?_, ?_⟩
      · intro j
        refine Fin.lastCases (motive := fun j => 0 ≤ (Fin.snoc (fun k : Fin N => a k.succ) (L - 1) : Fin (N + 1) → ℤ) j)
          (by simpa using (show 0 ≤ L - 1 by omega)) (fun k => by simpa using h0 k.succ) j
      · intro j
        refine Fin.lastCases (motive := fun j => (Fin.snoc (fun k : Fin N => a k.succ) (L - 1) : Fin (N + 1) → ℤ) j < L)
          (by simpa using (show L - 1 < L by omega)) (fun k => by simpa using hL k.succ) j
    · have hs' : -1 ≤ s ∧ s ≤ 1 := by rcases hs with h|h <;> omega
      have hb : 0 ≤ a i + s ∧ a i + s < L := by
        have hh0 := h0 i
        have hhL := hL i
        rcases hs with hi | hi
        · have hne : a i ≠ L - 1 := fun h => hr ⟨hi,h⟩
          omega
        · have hne : a i ≠ 0 := fun h => hl ⟨hi,h⟩
          omega
      have hdiff (j : Fin (N + 1)) (hj : j ≠ i) : a j ≠ a i + s := by
        simpa only [targetSite, if_neg hr, if_neg hl] using hAllow j hj
      simp only [canonicalSites, if_neg hr, if_neg hl]
      refine ⟨?_, ?_, ?_⟩
      · intro j k hjk
        by_cases hj : j = i
        · subst j
          have hn := hdiff k hjk.ne'
          have hh := ha hjk
          rw [Function.update_self, Function.update_of_ne hjk.ne']
          omega
        · by_cases hk : k = i
          · subst k
            have hn := hdiff j hj
            have hh := ha hjk
            rw [Function.update_of_ne hj, Function.update_self]
            omega
          · rw [Function.update_of_ne hj, Function.update_of_ne hk]
            exact ha hjk
      · intro j
        by_cases hj : j = i
        · subst j; simpa using hb.1
        · simpa [Function.update_of_ne hj] using h0 j
      · intro j
        by_cases hj : j = i
        · subst j; simpa using hb.2
        · simpa [Function.update_of_ne hj] using hL j

/-- The actual sorted-ring generator, summing only the allowed moves. -/
def canonicalDirectionalGenerator {N : ℕ} (α : ℝ) (L : ℤ) (a : Fin (N + 1) → ℤ)
    (s : ℤ) (γ z : ℂ) : ℂ :=
  ∑ i : Fin (N + 1),
    if ∀ j, j ≠ i → a j ≠ targetSite L a s i then
      γ * ((sineWeight α (realSites (canonicalSites L a s i)) / sineWeight α (realSites a) : ℝ) : ℂ) *
        (phaseProduct (fun j => latticePhase α (realSites (canonicalSites L a s i) j)) 1 z -
          phaseProduct (fun j => latticePhase α (realSites a j)) 1 z)
    else 0

theorem actual_canonical_directional_generator {N : ℕ} (α : ℝ) (L : ℤ)
    (a : Fin (N + 1) → ℤ) (s : ℤ) (γ z : ℂ) (hα : 0 < α) (hαL : α * (L : ℝ) = Real.pi)
    (ha : StrictMono a) (h0 : ∀ j, 0 ≤ a j) (hL : ∀ j, a j < L) :
    canonicalDirectionalGenerator α L a s γ z =
      γ * rotation (-(α * (s : ℝ) * (((N + 1 : ℕ) : ℝ) + 1))) *
        (phaseProduct (fun j => latticePhase α (realSites a j)) 1 z -
          phaseProduct (fun j => latticePhase α (realSites a j)) (latticePhase α (s : ℝ)) z) := by
  classical
  have hm : StrictMono (realSites a) := by
    intro i j hij
    change (a i : ℝ) < (a j : ℝ)
    exact_mod_cast ha hij
  have hr0 (j : Fin (N + 1)) : 0 ≤ realSites a j := by
    change 0 ≤ (a j : ℝ)
    exact_mod_cast h0 j
  have hrL (j : Fin (N + 1)) : realSites a j < (L : ℝ) := by
    change (a j : ℝ) < (L : ℝ)
    exact_mod_cast hL j
  calc
    _ = rawDirectionalGenerator α (s : ℝ) (realSites a) γ z := by
      unfold canonicalDirectionalGenerator rawDirectionalGenerator
      apply Finset.sum_congr rfl
      intro i _
      obtain ⟨hW, hP⟩ := actual_canonical_and_raw_agree α L a s i ha h0 hL hαL
      by_cases h : ∀ j, j ≠ i → a j ≠ targetSite L a s i
      · simp only [if_pos h, hW, hP]
      · rw [if_neg h, ← hW]
        push_neg at h
        obtain ⟨j, hne, he⟩ := h
        rw [actual_target_collision_rejected α L a s i j ha h0 hL hne he]
        simp
    _ = _ := literal_directional_phase_generator α (L : ℝ) (s : ℝ) (realSites a)
      hα hαL hm hr0 hrL γ z

/-- Original Eq. (det), both genuine nearest-neighbor directions, with
A_L=(N+1)π/L when there are N particles. No parity or asymptotic assumption. -/
theorem original_both_directional_det {N : ℕ} (α : ℝ) (L : ℤ)
    (a : Fin (N + 1) → ℤ) (p q z : ℂ) (hα : 0 < α) (hαL : α * (L : ℝ) = Real.pi)
    (ha : StrictMono a) (h0 : ∀ j, 0 ≤ a j) (hL : ∀ j, a j < L) :
    let u := fun j => latticePhase α (realSites a j)
    let A := α * (((N + 1 : ℕ) : ℝ) + 1)
    (canonicalDirectionalGenerator α L a 1 p z =
      p * rotation (-A) * (phaseProduct u 1 z - phaseProduct u (rotation (2 * α)) z)) ∧
    (canonicalDirectionalGenerator α L a (-1) q z =
      q * rotation A * (phaseProduct u 1 z - phaseProduct u (rotation (-(2 * α))) z)) := by
  constructor
  · simpa [latticePhase] using actual_canonical_directional_generator α L a 1 p z hα hαL ha h0 hL
  · simpa [latticePhase] using actual_canonical_directional_generator α L a (-1) q z hα hαL ha h0 hL

/-- The paper's exact ring scale α=π/L, not an asymptotic replacement. -/
theorem original_det_at_ring_scale {N : ℕ} (L : ℤ) (a : Fin (N + 1) → ℤ)
    (p q z : ℂ) (ha : StrictMono a) (h0 : ∀ j, 0 ≤ a j) (hL : ∀ j, a j < L) :
    let α := Real.pi / (L : ℝ)
    let u := fun j => latticePhase α (realSites a j)
    let A := α * (((N + 1 : ℕ) : ℝ) + 1)
    (canonicalDirectionalGenerator α L a 1 p z =
      p * rotation (-A) * (phaseProduct u 1 z - phaseProduct u (rotation (2 * α)) z)) ∧
    (canonicalDirectionalGenerator α L a (-1) q z =
      q * rotation A * (phaseProduct u 1 z - phaseProduct u (rotation (-(2 * α))) z)) := by
  have hLp : (0 : ℤ) < L := (h0 0).trans_lt (hL 0)
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLp
  exact original_both_directional_det (Real.pi / (L : ℝ)) L a p q z
    (div_pos Real.pi_pos hLr) (div_mul_cancel₀ _ hLr.ne') ha h0 hL

end AsymmetricMETASEP

#print axioms AsymmetricMETASEP.exact_node_ratio_polynomial
#print axioms AsymmetricMETASEP.actual_right_seam_weight
#print axioms AsymmetricMETASEP.actual_left_seam_weight
#print axioms AsymmetricMETASEP.actual_target_collision_rejected
#print axioms AsymmetricMETASEP.allowed_canonical_sites_strict
#print axioms AsymmetricMETASEP.original_det_at_ring_scale
