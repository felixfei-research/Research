import RKUniformNecessity
import RKUniformOrderFiveCertificate

namespace RKUniform
open scoped BigOperators
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n : ℕ}

def mergeOne (A : Tableau (n+1)) (p : Fin (n+1)) (r : Fin n)
    (hr : p.succAbove r < p) : Tableau n where
  a i j := A.a (p.succAbove i) (p.succAbove j) +
    if j = r then A.a (p.succAbove i) p else 0
  b i := A.b (p.succAbove i) + if i = r then A.b p else 0
  c i := A.c (p.succAbove i)
  explicit i j hij := by
    have hij' : i ≤ j := hij
    have hs : p.succAbove i ≤ p.succAbove j := by
      change (p.succAbove i).val ≤ (p.succAbove j).val
      unfold Fin.succAbove
      split_ifs <;> simp only [Fin.coe_castSucc, Fin.val_succ, Fin.lt_def] at * <;> omega
    rw [A.explicit _ _ hs]
    split_ifs with hj
    · subst j
      rw [A.explicit _ _ (le_trans hs hr.le), add_zero]
    · rw [add_zero]

theorem merge_sum (p : Fin (n+1)) (r : Fin n) (a : Fin (n+1) → ℝ)
    (k : Fin (n+1) → E) (hk : k p = k (p.succAbove r)) :
    (∑ j : Fin n, (a (p.succAbove j) + (if j = r then a p else 0)) •
      k (p.succAbove j)) = ∑ j : Fin (n+1), a j • k j := by
  classical
  rw [Fin.sum_univ_succAbove _ p]
  simp [add_smul, Finset.sum_add_distrib, ite_smul, hk, add_comm]

theorem mergeOne_stages (A : Tableau (n+1)) (p : Fin (n+1)) (r : Fin n)
    (hr : p.succAbove r < p) (hc : A.c p = A.c (p.succAbove r))
    (ha : A.a p = A.a (p.succAbove r))
    (t h : ℝ) (u : E) (f : ℝ → E → E) :
    ∀ i, stage (mergeOne A p r hr) t h u f i = stage A t h u f (p.succAbove i) := by
  let B := mergeOne A p r hr
  let k := slope A t h u f
  have hk : k p = k (p.succAbove r) := by
    change f (t + A.c p * h) (stage A t h u f p) =
      f (t + A.c (p.succAbove r) * h) (stage A t h u f (p.succAbove r))
    rw [stage_full, stage_full, hc, ha]
  intro i
  apply (measure (fun i : Fin n => i.val)).wf.induction i
  intro i ih
  change stage B t h u f i = _
  rw [stage_full, stage_full]
  congr 2
  calc
    (∑ j, B.a i j • slope B t h u f j) = ∑ j, B.a i j • k (p.succAbove j) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j.val < i.val
      · have hh : slope B t h u f j = k (p.succAbove j) := by
          unfold slope k
          rw [ih j hj]
          rfl
        rw [hh]
      · rw [B.explicit _ _ (Nat.le_of_not_gt hj), zero_smul, zero_smul]
    _ = _ := merge_sum p r (A.a (p.succAbove i)) k hk

theorem mergeOne_step (A : Tableau (n+1)) (p : Fin (n+1)) (r : Fin n)
    (hr : p.succAbove r < p) (hc : A.c p = A.c (p.succAbove r))
    (ha : A.a p = A.a (p.succAbove r))
    (t h : ℝ) (u : E) (f : ℝ → E → E) :
    step (mergeOne A p r hr) t h u f = step A t h u f := by
  have hk : slope A t h u f p = slope A t h u f (p.succAbove r) := by
    unfold slope
    rw [stage_full, stage_full, hc, ha]
  unfold step
  congr 2
  have hp (j : Fin n) : slope (mergeOne A p r hr) t h u f j =
      slope A t h u f (p.succAbove j) := by
    unfold slope
    rw [mergeOne_stages A p r hr hc ha]
    rfl
  simp_rw [hp]
  exact merge_sum p r A.b _ hk

theorem exists_reduced_same_step (A : Tableau n) :
    ∃ (m : ℕ) (_ : m ≤ n) (B : Tableau m),
      (∀ i j, i < j → B.c i = B.c j → B.a i ≠ B.a j) ∧
      (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        (t h : ℝ) (u : E) (f : ℝ → E → E), step B t h u f = step A t h u f) := by
  classical
  induction n with
  | zero =>
    exact ⟨0, le_rfl, A, fun i => Fin.elim0 i, fun _ _ _ _ _ _ _ => rfl⟩
  | succ n ih =>
    by_cases hA : ∀ i j, i < j → A.c i = A.c j → A.a i ≠ A.a j
    · exact ⟨n+1, le_rfl, A, hA, fun _ _ _ _ _ _ _ => rfl⟩
    · push_neg at hA
      obtain ⟨i, j, hij, hc, ha⟩ := hA
      obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq (ne_of_lt hij)
      have hlt : j.succAbove r < j := hr ▸ hij
      rw [← hr] at hc ha
      obtain ⟨m, hmn, B, hred, hs⟩ := ih (mergeOne A j r hlt)
      refine ⟨m, Nat.le_succ_of_le hmn, B, hred, ?_⟩
      intro H _ _ t h u f
      rw [hs H t h u f, mergeOne_step A j r hlt hc.symm ha.symm]

#print axioms mergeOne_stages
#print axioms mergeOne_step
#print axioms exists_reduced_same_step
end
end RKUniform


namespace RKUniform
noncomputable section
variable {n : ℕ}

theorem exact_uniform_criterion_all_tableaux (A : Tableau n) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ (m : ℕ) (_ : m ≤ n) (B : Tableau m),
      ReducedKeys B ∧
      (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        (t h : ℝ) (u : H) (f : ℝ → H → H), step B t h u f = step A t h u f) ∧
      (ActualUniform A ρ ↔ (∀ i, 0 ≤ B.b i) ∧
        ∃ γ : Edges B → ℝ, (∀ e, 0 ≤ γ e) ∧ (certificate B ρ γ).PosSemidef) := by
  obtain ⟨m, hm, B, hB, hStep⟩ := exists_reduced_same_step A
  have hred : ReducedKeys B := by
    intro i j hij hc ha
    rcases lt_or_gt_of_ne hij with h | h
    · exact hB i j h hc ha
    · exact hB j i h hc.symm ha.symm
  refine ⟨m,hm,B,hred,hStep,?_⟩
  have hu : ActualUniform A ρ ↔ ActualUniform B ρ := by
    constructor
    · intro hu H _ _ _ t h L u f hh hL hf hs hp
      rw [hStep H t h u f]
      exact hu H t h L u f hh hL hf hs hp
    · intro hu H _ _ _ t h L u f hh hL hf hs hp
      rw [← hStep H t h u f]
      exact hu H t h L u f hh hL hf hs hp
  exact hu.trans (exact_uniform_criterion_for_reduced B hred ρ hρ)

theorem no_uniform_method_of_classical_order_five (A : Tableau n)
    (ρ : ℝ) (hρ : 0 < ρ) (ho : classicalOrderAtLeastFivePlane A) :
    ¬ActualUniform A ρ := by
  obtain ⟨m,_,B,_,hStep,hiff⟩ := exact_uniform_criterion_all_tableaux A ρ hρ
  have hbo : classicalOrderAtLeastFivePlane B := by
    intro f u t hf hd
    obtain ⟨C,ε,hC,hε,h⟩ := ho f u t hf hd
    refine ⟨C,ε,hC,hε,?_⟩
    intro x hx hx'
    rw [hStep Plane5]
    exact h x hx hx'
  intro hu
  obtain ⟨hb,γ,hγ,hcert⟩ := hiff.mp hu
  exact no_classical_order_five_uniform_certificate B hbo ρ hρ hb γ hγ hcert

#print axioms exact_uniform_criterion_all_tableaux
#print axioms no_uniform_method_of_classical_order_five
end
end RKUniform
