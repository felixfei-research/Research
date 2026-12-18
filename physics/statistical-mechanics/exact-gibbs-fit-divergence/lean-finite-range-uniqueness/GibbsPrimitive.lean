import GibbsPF
open scoped BigOperators
namespace GibbsFit
variable {V : Type*} [Fintype V] [Nonempty V]
theorem positive_eigenvectors_proportional (B : V → V → ℝ) (hp : ∀ i j, 0 < B i j)
    (x y : V → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (l m : ℝ) (hl : ∀ i, matApply B x i = l*x i)
    (hm : ∀ i, matApply B y i = m*y i) : ∃ a : ℝ, 0 < a ∧ x = a • y := by
  classical
  have hratio (u v : V → ℝ) (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
      (l₁ l₂ : ℝ) (h₁ : ∀ i, matApply B u i = l₁*u i)
      (h₂ : ∀ i, matApply B v i = l₂*v i) :
      l₁ ≤ l₂ ∧ ∃ a : ℝ, 0 < a ∧ (∀ i, u i ≤ a*v i) ∧ ∃ i, u i = a*v i := by
    let a := Finset.univ.sup' Finset.univ_nonempty (fun j => u j / v j)
    obtain ⟨j,hj,ha⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty : (Finset.univ : Finset V).Nonempty)
      (fun j => u j / v j)
    change a = u j / v j at ha
    have hapos : 0 < a := by rw [ha]; exact div_pos (hu j) (hv j)
    have hle (i : V) : u i ≤ a*v i :=
      (div_le_iff₀ (hv i)).mp (Finset.le_sup' (fun j => u j/v j) (Finset.mem_univ i))
    have he : u j = a*v j := by rw [ha,div_mul_cancel₀ _ (hv j).ne']
    have hB : matApply B u j ≤ matApply B (a • v) j := by
      exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hle i) (hp j i).le)
    rw [h₁,mat_apply_smul,h₂,← mul_left_comm,← he] at hB
    have hel : l₁ ≤ l₂ := by
      by_contra! hn
      exact (not_lt_of_ge hB) (mul_lt_mul_of_pos_right hn (hu j))
    exact ⟨hel,a,hapos,hle,j,he⟩
  obtain ⟨hlm,a,ha,hxy,j,hj⟩ := hratio x y hx hy l m hl hm
  have hml := (hratio y x hy hx m l hm hl).1
  have he := le_antisymm hlm hml
  refine ⟨a,ha, ?_⟩
  funext i
  by_contra hneq
  have hlt : x i < a*y i := lt_of_le_of_ne (hxy i) hneq
  have hB := positive_mat_strict B hp x (a • y) hxy ⟨i,hlt⟩ j
  rw [hl,mat_apply_smul,hm,← mul_left_comm,← hj,he] at hB
  exact (lt_irrefl _ hB)

theorem matApply_of_nonneg (A : V → V → ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (x : V → ℝ) (hx : ∀ i, 0 ≤ x i) (i : V) : 0 ≤ matApply A x i :=
  Finset.sum_nonneg (fun j _ => mul_nonneg (hA i j) (hx j))

theorem matApply_positive_of_outgoing (A : V → V → ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (hOut : ∀ i, ∃ j, 0 < A i j) (x : V → ℝ) (hx : ∀ i, 0 < x i) (i : V) :
    0 < matApply A x i := by
  classical
  obtain ⟨j,hj⟩ := hOut i
  exact (mul_pos hj (hx j)).trans_le (Finset.single_le_sum (f:=fun k => A i k*x k)
    (fun k _ => mul_nonneg (hA i k) (hx k).le) (Finset.mem_univ j))

def matProd (A B : V → V → ℝ) (i j : V) : ℝ := ∑ k, A i k*B k j
theorem matApply_prod (A B : V → V → ℝ) (x : V → ℝ) :
    matApply (matProd A B) x = matApply A (matApply B x) := by
  funext i
  unfold matApply matProd
  simp_rw [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring
noncomputable def matPower (A : V → V → ℝ) (n : ℕ) : V → V → ℝ := by
  classical
  induction n with
  | zero => exact fun i j => if i=j then 1 else 0
  | succ n B => exact matProd A B
theorem matApply_power (A : V → V → ℝ) (n : ℕ) (x : V → ℝ) :
    matApply (matPower A n) x = (matApply A)^[n] x := by
  classical
  induction n with
  | zero =>
    funext i
    simp [matPower,matApply,ite_mul]
  | succ n ih =>
    change matApply (matProd A (matPower A n)) x = _
    rw [matApply_prod,ih,Function.iterate_succ_apply']

theorem primitive_matrix_has_positive_eigenpair (A : V → V → ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hOut : ∀ i, ∃ j, 0 < A i j)
    (n : ℕ) (hp : ∀ i j, 0 < matPower A n i j) :
    ∃ l : ℝ, 0 < l ∧ ∃ x : V → ℝ, (∀ i, 0 < x i) ∧ ∀ i, matApply A x i = l*x i := by
  let B := matPower A n
  obtain ⟨m,hm,x,hx,hB⟩ := positive_matrix_has_positive_eigenpair B hp
  let y := matApply A x
  have hy : ∀ i, 0 < y i := matApply_positive_of_outgoing A hA hOut x hx
  have hBye : matApply B y = m • y := by
    have hb : matApply B x = m • x := funext hB
    have he : matApply B (matApply A x) = matApply A (matApply B x) := by
      rw [show B = matPower A n by rfl,matApply_power,matApply_power,
        ← Function.iterate_succ_apply,Function.iterate_succ_apply']
    change matApply B (matApply A x) = m • matApply A x
    rw [he,hb]
    exact funext (mat_apply_smul A m x)
  obtain ⟨l,hl,he⟩ := positive_eigenvectors_proportional B hp y x hy hx m m
    (fun i => congrFun hBye i) hB
  exact ⟨l,hl,x,hx,fun i => congrFun he i⟩
end GibbsFit
