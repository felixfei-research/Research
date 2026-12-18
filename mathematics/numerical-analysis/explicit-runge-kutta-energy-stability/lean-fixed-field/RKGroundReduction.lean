import RKChronologicalReduction

namespace RKUniform
open scoped BigOperators
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n : ℕ}

def prependGround (A : Tableau n) : Tableau (n+1) where
  a := Fin.cases (fun _ => 0) (fun i => Fin.cases 0 (A.a i))
  b := Fin.cases 0 A.b
  c := Fin.cases 0 A.c
  explicit i j hij := by
    refine Fin.cases ?_ (fun i => ?_) i hij
    · intro; rfl
    · refine Fin.cases ?_ (fun j => ?_) j
      · intro; rfl
      · intro hh
        exact A.explicit i j (by simpa using hh)

theorem prependGround_stages (A : Tableau n)
    (t h : ℝ) (u : E) (f : ℝ → E → E) :
    ∀ i : Fin n, stage (prependGround A) t h u f i.succ = stage A t h u f i := by
  intro i
  apply (measure (fun i : Fin n => i.val)).wf.induction i
  intro i ih
  rw [stage_full,stage_full,Fin.sum_univ_succ]
  simp only [prependGround, Fin.cases_succ, Fin.cases_zero, zero_smul, zero_add]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j.val < i.val
  · change A.a i j • f (t+A.c j*h) (stage (prependGround A) t h u f j.succ) =
      A.a i j • f (t+A.c j*h) (stage A t h u f j)
    rw [ih j hj]
  · rw [A.explicit _ _ (Nat.le_of_not_gt hj), zero_smul, zero_smul]

theorem prependGround_step (A : Tableau n)
    (t h : ℝ) (u : E) (f : ℝ → E → E) :
    step (prependGround A) t h u f = step A t h u f := by
  unfold step
  rw [Fin.sum_univ_succ]
  simp only [prependGround,Fin.cases_zero,Fin.cases_succ,zero_smul,zero_add]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  change A.b j • f (t+A.c j*h) (stage (prependGround A) t h u f j.succ) =
    A.b j • f (t+A.c j*h) (stage A t h u f j)
  rw [prependGround_stages]

theorem merge_keeps_first_time (A : Tableau (n+1+1)) (p : Fin (n+1+1)) (r : Fin (n+1))
    (hr : p.succAbove r < p) :
    (mergeOne A p r hr).c 0 = A.c 0 := by
  change A.c (p.succAbove 0) = _
  have hlt : (0 : Fin (n+1+1)) < p := lt_of_le_of_lt (Fin.zero_le _) hr
  rw [Fin.succAbove_of_castSucc_lt]
  · rfl
  · simpa using hlt

theorem exists_reduced_grounded_same_step (A : Tableau (n+1)) (hc0 : A.c 0 = 0) :
    ∃ (m : ℕ) (_ : m ≤ n) (B : Tableau (m+1)),
      B.c 0 = 0 ∧ (∀ i j, i < j → B.c i = B.c j → B.a i ≠ B.a j) ∧
      (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        (t h : ℝ) (u : E) (f : ℝ → E → E), step B t h u f = step A t h u f) := by
  classical
  induction n with
  | zero =>
      refine ⟨0, le_rfl, A, hc0, ?_, fun _ _ _ _ _ _ _ => rfl⟩
      intro i j hij
      have hi := i.isLt
      have hj := j.isLt
      change i.val < j.val at hij
      omega
  | succ n ih =>
      by_cases hA : ∀ i j, i < j → A.c i = A.c j → A.a i ≠ A.a j
      · exact ⟨n+1,le_rfl,A,hc0,hA,fun _ _ _ _ _ _ _ => rfl⟩
      · push_neg at hA
        obtain ⟨i,j,hij,hc,ha⟩ := hA
        obtain ⟨r,hr⟩ := Fin.exists_succAbove_eq (ne_of_lt hij)
        have hlt : j.succAbove r < j := hr ▸ hij
        rw [← hr] at hc ha
        obtain ⟨m, hm, B, hcB, hrB, hStep⟩ :=
          ih (mergeOne A j r hlt) ((merge_keeps_first_time A j r hlt).trans hc0)
        refine ⟨m,Nat.le_succ_of_le hm,B,hcB,hrB,?_⟩
        intro H _ _ t h u f
        rw [hStep H t h u f,mergeOne_step A j r hlt hc.symm ha.symm]

def removeGround (B : Tableau (n+1)) : Tableau n where
  a i j := B.a i.succ j.succ
  b i := B.b i.succ
  c i := B.c i.succ
  explicit i j hij := B.explicit i.succ j.succ (by simpa using hij)

theorem removeGround_stage_zero (B : Tableau (n+1))
    (t h : ℝ) (u : E) (f : ℝ → E → E) :
    stage B t h u f 0 = u := by
  rw [stage_full]
  have hz (j : Fin (n+1)) : B.a 0 j = 0 := B.explicit _ _ (Nat.zero_le _)
  simp [hz]

theorem removeGround_stages (B : Tableau (n+1)) (hc : B.c 0 = 0)
    (t h : ℝ) (u : E) (f : ℝ → E → E) (hf : f t u = 0) :
    ∀ i, stage (removeGround B) t h u f i = stage B t h u f i.succ := by
  have hz : slope B t h u f 0 = 0 := by
    unfold slope
    rw [hc,zero_mul,add_zero,removeGround_stage_zero,hf]
  intro i
  apply (measure (fun i : Fin n => i.val)).wf.induction i
  intro i ih
  rw [stage_full,stage_full,Fin.sum_univ_succ,hz,smul_zero,zero_add]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  dsimp [removeGround]
  by_cases hj : j.val < i.val
  · change B.a i.succ j.succ • f (t+B.c j.succ*h) (stage (removeGround B) t h u f j) =
      B.a i.succ j.succ • f (t+B.c j.succ*h) (stage B t h u f j.succ)
    rw [ih j hj]
  · rw [B.explicit _ _ (by simpa using (Nat.le_of_not_gt hj)), zero_smul, zero_smul]

theorem removeGround_step (B : Tableau (n+1)) (hc : B.c 0 = 0)
    (t h : ℝ) (u : E) (f : ℝ → E → E) (hf : f t u = 0) :
    step (removeGround B) t h u f = step B t h u f := by
  have hz : slope B t h u f 0 = 0 := by
    unfold slope
    rw [hc,zero_mul,add_zero,removeGround_stage_zero,hf]
  unfold step
  rw [Fin.sum_univ_succ,hz,smul_zero,zero_add]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  unfold slope
  rw [removeGround_stages B hc t h u f hf]
  rfl


def clearGroundColumn (B : Tableau (n+1)) : Tableau (n+1) where
  a i j := if j = 0 then 0 else B.a i j
  b := B.b
  c := B.c
  explicit i j hij := by simp [B.explicit i j hij]

theorem clearGroundColumn_stages (B : Tableau (n+1)) (hc : B.c 0 = 0)
    (t h : ℝ) (u : E) (f : ℝ → E → E) (hf : f t u = 0) :
    ∀ i, stage (clearGroundColumn B) t h u f i = stage B t h u f i := by
  have hz : slope B t h u f 0 = 0 := by
    unfold slope
    rw [hc,zero_mul,add_zero,removeGround_stage_zero,hf]
  have hhco (i : Fin (n+1)) : (clearGroundColumn B).c i = B.c i := rfl
  intro i
  apply (measure (fun i : Fin (n+1) => i.val)).wf.induction i
  intro i ih
  rw [stage_full,stage_full]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = 0
  · subst j
    simp [clearGroundColumn, hz]
  · by_cases hji : j.val < i.val
    · unfold slope
      rw [hhco, ih j hji]
      simp [clearGroundColumn,hj]
    · have hij := Nat.le_of_not_gt hji
      rw [(clearGroundColumn B).explicit i j hij,B.explicit i j hij]
      simp

theorem clearGroundColumn_step (B : Tableau (n+1)) (hc : B.c 0 = 0)
    (t h : ℝ) (u : E) (f : ℝ → E → E) (hf : f t u = 0) :
    step (clearGroundColumn B) t h u f = step B t h u f := by
  unfold step slope
  simp_rw [clearGroundColumn_stages B hc t h u f hf]
  rfl

theorem exists_ground_reduced_restricted (A : Tableau (n+1)) (hc0 : A.c 0 = 0) :
    ∃ (m : ℕ) (_ : m ≤ n) (B : Tableau (m+1)),
      B.c 0 = 0 ∧ (∀ i, B.a i 0 = 0) ∧
      (∀ i j, i < j → B.c i = B.c j → B.a i ≠ B.a j) ∧
      (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        (t h : ℝ) (u : E) (f : ℝ → E → E), f t u = 0 →
          step B t h u f = step A t h u f) := by
  classical
  induction n with
  | zero =>
      refine ⟨0, le_rfl, clearGroundColumn A, hc0, by simp [clearGroundColumn], ?_,
        fun _ _ _ => clearGroundColumn_step A hc0⟩
      intro i j hij
      have hi := i.isLt
      have hj := j.isLt
      change i.val < j.val at hij
      omega
  | succ n ih =>
      let P := clearGroundColumn A
      have hcP : P.c 0 = 0 := hc0
      have haP : ∀ i, P.a i 0 = 0 := by simp [P,clearGroundColumn]
      by_cases hP : ∀ i j, i < j → P.c i = P.c j → P.a i ≠ P.a j
      · exact ⟨n+1,le_rfl,P,hcP,haP,hP,fun _ _ _ => clearGroundColumn_step A hc0⟩
      · push_neg at hP
        obtain ⟨i,j,hij,hc,ha⟩ := hP
        obtain ⟨r,hr⟩ := Fin.exists_succAbove_eq (ne_of_lt hij)
        have hlt : j.succAbove r < j := hr ▸ hij
        rw [← hr] at hc ha
        have hco := (merge_keeps_first_time P j r hlt).trans hcP
        obtain ⟨m, hm, B, hcB, haB, hrB, hStep⟩ := ih (mergeOne P j r hlt) hco
        refine ⟨m,Nat.le_succ_of_le hm,B,hcB,haB,hrB,?_⟩
        intro H _ _ t h u f hf
        rw [hStep H t h u f hf,mergeOne_step P j r hlt hc.symm ha.symm]
        exact clearGroundColumn_step A hc0 t h u f hf

theorem reduced_ground_nontrivial_active_zero_row (B : Tableau (n+1)) (hc : B.c 0 = 0)
    (hground : ∀ i, B.a i 0 = 0)
    (hB : ∀ i j, i < j → B.c i = B.c j → B.a i ≠ B.a j)
    (i : Fin n) (hi : (removeGround B).c i = 0) :
    (removeGround B).a i ≠ 0 := by
  intro hz
  apply hB 0 i.succ (Fin.succ_pos _) (hc.trans hi.symm)
  funext j
  induction j using Fin.cases with
  | zero => rw [hground, hground]
  | succ j =>
      rw [B.explicit 0 j.succ (Nat.zero_le _)]
      exact (congrFun hz j).symm


theorem reduction_with_zero_sample (A : Tableau n) :
    ∃ (m : ℕ) (_ : m ≤ n) (C : Tableau m),
      (∀ i j, i < j → C.c i = C.c j → C.a i ≠ C.a j) ∧
      (∀ i, C.c i = 0 → C.a i ≠ 0) ∧
      (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        (t h : ℝ) (u : E) (f : ℝ → E → E), f t u = 0 →
          step C t h u f = step A t h u f) := by
  obtain ⟨m,hm,B,hc,hg,hB,hstep⟩ := exists_ground_reduced_restricted (prependGround A) rfl
  refine ⟨m,hm,removeGround B,?_,reduced_ground_nontrivial_active_zero_row B hc hg hB,?_⟩
  · intro i j hij hcij ha
    apply hB i.succ j.succ (by simpa using hij) hcij
    funext k
    refine Fin.cases ?_ (fun k => ?_) k
    · rw [hg,hg]
    · exact congrFun ha k
  · intro H _ _ t h u f hf
    rw [removeGround_step B hc t h u f hf,hstep H t h u f hf,prependGround_step]

#print axioms reduction_with_zero_sample
end
end RKUniform
