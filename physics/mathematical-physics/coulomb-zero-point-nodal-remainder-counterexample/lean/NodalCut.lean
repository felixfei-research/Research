import Mathlib.Tactic

namespace NodalCut
open scoped BigOperators
variable {I : Type*} [Fintype I]

def row (P : I → I → ℝ) (i : I) := ∑ j, P i j
def col (P : I → I → ℝ) (j : I) := ∑ i, P i j

def retained (P : I → I → ℝ) (a : I → ℝ) (i j : I) := a i * a j * P i j
def rd (P : I → I → ℝ) (a : I → ℝ) (i : I) := ∑ j, a i * (1-a j) * P i j
def cd (P : I → I → ℝ) (a : I → ℝ) (j : I) := ∑ i, (1-a i) * a j * P i j
def mass (P : I → I → ℝ) (a : I → ℝ) := ∑ i, rd P a i

theorem row_split (P : I → I → ℝ) (a : I → ℝ) (i : I) :
    row (retained P a) i + rd P a i = a i * row P i := by
  unfold row retained rd
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem col_split (P : I → I → ℝ) (a : I → ℝ) (j : I) :
    col (retained P a) j + cd P a j = a j * col P j := by
  unfold col retained cd
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem cross_mass (P : I → I → ℝ) (a : I → ℝ) (h : ∀ i, row P i = col P i) :
    (∑ j, cd P a j) = mass P a := by
  have hrc : (∑ j, col (retained P a) j) = ∑ i, row (retained P a) i := Finset.sum_comm
  have h1 := congrArg (fun f : I → ℝ => ∑ i, f i)
    (funext (row_split P a))
  have h2 := congrArg (fun f : I → ℝ => ∑ i, f i)
    (funext (col_split P a))
  change (∑ i, (row (retained P a) i + rd P a i)) = ∑ i, a i * row P i at h1
  change (∑ i, (col (retained P a) i + cd P a i)) = ∑ i, a i * col P i at h2
  simp only [Finset.sum_add_distrib, hrc, h] at h1 h2
  unfold mass
  linarith

noncomputable def repair (P : I → I → ℝ) (a : I → ℝ) (i j : I) :=
  retained P a i j + if mass P a = 0 then 0 else rd P a i * cd P a j / mass P a

theorem repair_spec (P : I → I → ℝ) (a : I → ℝ)
    (hP : ∀ i j, 0 ≤ P i j) (h : ∀ i, row P i = col P i)
    (ha : ∀ i, a i ∈ Set.Icc (0:ℝ) 1) :
    (∀ i j, 0 ≤ repair P a i j) ∧
    (∀ i, row (repair P a) i = a i * row P i) ∧
    (∀ j, col (repair P a) j = a j * col P j) := by
  have hr (i) : 0 ≤ rd P a i := Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (ha i).1 (sub_nonneg.mpr (ha j).2)) (hP i j)
  have hc (j) : 0 ≤ cd P a j := Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (sub_nonneg.mpr (ha i).2) (ha j).1) (hP i j)
  have hm : 0 ≤ mass P a := Finset.sum_nonneg fun i _ => hr i
  have hcm := cross_mass P a h
  constructor
  · intro i j
    unfold repair
    apply add_nonneg (mul_nonneg (mul_nonneg (ha i).1 (ha j).1) (hP i j))
    split_ifs
    · exact le_rfl
    · exact div_nonneg (mul_nonneg (hr i) (hc j)) hm
  by_cases hz : mass P a = 0
  · have hrz (i) : rd P a i = 0 := by
      have hh : rd P a i ≤ mass P a :=
        Finset.single_le_sum (fun j _ => hr j) (Finset.mem_univ i)
      rw [hz] at hh
      exact le_antisymm hh (hr i)
    have hcz (j) : cd P a j = 0 := by
      have hh : cd P a j ≤ ∑ i, cd P a i :=
        Finset.single_le_sum (fun i _ => hc i) (Finset.mem_univ j)
      rw [hcm, hz] at hh
      exact le_antisymm hh (hc j)
    constructor
    · intro i
      simpa [row, repair, hz, hrz] using row_split P a i
    · intro j
      simpa [col, repair, hz, hcz] using col_split P a j
  · constructor
    · intro i
      unfold row repair
      simp only [if_neg hz, Finset.sum_add_distrib]
      rw [← Finset.sum_div, ← Finset.mul_sum, hcm, mul_div_cancel_right₀ _ hz]
      exact row_split P a i
    · intro j
      unfold col repair
      simp only [if_neg hz, Finset.sum_add_distrib]
      rw [← Finset.sum_div, ← Finset.sum_mul]
      change col (retained P a) j + mass P a * cd P a j / mass P a = _
      rw [mul_comm (mass P a), mul_div_cancel_right₀ _ hz]
      exact col_split P a j

theorem two_sides (P : I → I → ℝ) (a : I → ℝ)
    (hP : ∀ i j, 0 ≤ P i j) (h : ∀ i, row P i = col P i)
    (ha : ∀ i, a i ∈ Set.Icc (0:ℝ) 1) :
    let b := fun i => 1-a i
    (∀ i j, 0 ≤ repair P a i j ∧ 0 ≤ repair P b i j) ∧
    (∀ i, row (repair P a) i = a i * row P i ∧
          row (repair P b) i = b i * row P i ∧
          row (repair P a) i + row (repair P b) i = row P i) ∧
    (∀ j, col (repair P a) j = a j * col P j ∧
          col (repair P b) j = b j * col P j ∧
          col (repair P a) j + col (repair P b) j = col P j) := by
  dsimp only
  obtain ⟨han, har, hac⟩ := repair_spec P a hP h ha
  obtain ⟨hbn, hbr, hbc⟩ := repair_spec P (fun i => 1-a i) hP h
    (fun i => ⟨by linarith [(ha i).2], by linarith [(ha i).1]⟩)
  refine ⟨fun i j => ⟨han i j, hbn i j⟩, fun i => ⟨har i, hbr i, ?_⟩,
    fun j => ⟨hac j, hbc j, ?_⟩⟩
  · rw [har, hbr]
    ring
  · rw [hac, hbc]
    ring

#print axioms cross_mass
#print axioms repair_spec
#print axioms two_sides
end NodalCut
