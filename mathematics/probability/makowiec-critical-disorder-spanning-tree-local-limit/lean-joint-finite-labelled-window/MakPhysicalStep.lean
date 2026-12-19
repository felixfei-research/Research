import MakCountableStep
open Finset
namespace MakWindow
variable {V : Type*} [DecidableEq V]

structure BoundedConductances (V : Type*) where
  c : V → V → ℝ
  nbr : V → Finset V
  D : ℝ
  D_nonneg : 0 ≤ D
  nonneg : ∀ i j, 0 ≤ c i j
  symm : ∀ i j, c i j = c j i
  zeroOutside : ∀ i j, j ∉ nbr i → c i j = 0
  rowBound : ∀ i, ∑ j ∈ nbr i, c i j ≤ D

noncomputable def BoundedConductances.w (N : BoundedConductances V) (ε : ℝ)
    (i j : V) : ℝ :=
  (N.c i j + if i=j then N.D - ∑ k ∈ N.nbr i, N.c i k else 0)/(N.D+ε)

theorem BoundedConductances.w_symm (N : BoundedConductances V) (ε : ℝ) (i j : V) :
    N.w ε i j = N.w ε j i := by
  by_cases h : i=j
  · subst j; rfl
  · simp [BoundedConductances.w,h,Ne.symm h,N.symm i j]

theorem BoundedConductances.w_rows (N : BoundedConductances V) (ε : ℝ) (i : V) :
    ∑ j ∈ insert i (N.nbr i), N.w ε i j = N.D/(N.D+ε) := by
  classical
  have h : ∑ j ∈ insert i (N.nbr i), N.c i j = ∑ j ∈ N.nbr i, N.c i j :=
    (sum_subset (subset_insert _ _) (fun j _ hj => N.zeroOutside i j hj)).symm
  unfold BoundedConductances.w
  rw [← sum_div, sum_add_distrib, h]
  simp

noncomputable def BoundedConductances.step (N : BoundedConductances V)
    {ε : ℝ} (hε : 0 < ε) : LocalStep V := by
  have hDen : 0 < N.D+ε := add_pos_of_nonneg_of_pos N.D_nonneg hε
  have hNonneg (i j) : 0 ≤ N.w ε i j := by
    apply div_nonneg _ hDen.le
    apply add_nonneg (N.nonneg i j)
    split_ifs
    · exact sub_nonneg.mpr (N.rowBound i)
    · exact le_rfl
  have hSupport (i j) (h : j ∉ insert i (N.nbr i)) : N.w ε i j = 0 := by
    have h' : j ≠ i ∧ j ∉ N.nbr i := by simpa using h
    simp [BoundedConductances.w, N.zeroOutside _ _ h'.2, Ne.symm h'.1]
  exact {
    w := N.w ε
    row := fun i => insert i (N.nbr i)
    q := N.D/(N.D+ε)
    q_nonneg := div_nonneg N.D_nonneg hDen.le
    nonneg := hNonneg
    support := hSupport
    rowSum := fun i => (N.w_rows ε i).le
    colSum := fun j s => by
      rw [← N.w_rows ε j]
      simp_rw [N.w_symm ε _ j]
      calc
        _ = ∑ i ∈ s ∩ insert j (N.nbr j), N.w ε j i :=
          (sum_subset (inter_subset_left ..) (fun i hi hn =>
            hSupport j i (fun h => hn (mem_inter.mpr ⟨hi,h⟩)))).symm
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (inter_subset_right ..) (fun i _ _ => hNonneg j i)
  }

theorem BoundedConductances.step_strict (N : BoundedConductances V) {ε : ℝ} (hε : 0<ε) :
    ‖(N.step hε).operator‖ < 1 := by
  apply (N.step hε).operator_norm.trans_lt
  change N.D/(N.D+ε) < 1
  apply (div_lt_iff₀ (add_pos_of_nonneg_of_pos N.D_nonneg hε)).mpr
  linarith

end MakWindow
