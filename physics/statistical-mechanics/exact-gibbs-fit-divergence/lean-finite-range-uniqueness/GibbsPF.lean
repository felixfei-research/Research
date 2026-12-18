import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic
open scoped BigOperators
open Set Metric
namespace GibbsFit
variable {V : Type*} [Fintype V] [Nonempty V]
def matApply (B : V → V → ℝ) (x : V → ℝ) (i : V) : ℝ := ∑ j, B i j * x j

theorem positive_mat_apply (B : V → V → ℝ) (hp : ∀ i j, 0 < B i j)
    (x : V → ℝ) (hx : ∀ i, 0 ≤ x i) (hn : ∃ i, 0 < x i) (i : V) :
    0 < matApply B x i := by
  classical
  obtain ⟨j,hj⟩ := hn
  exact (mul_pos (hp i j) hj).trans_le
    (Finset.single_le_sum (f := fun j => B i j * x j)
      (fun j _ => mul_nonneg (hp i j).le (hx j)) (Finset.mem_univ j))

theorem positive_mat_strict (B : V → V → ℝ) (hp : ∀ i j, 0 < B i j)
    (x y : V → ℝ) (h : ∀ j, x j ≤ y j) (h' : ∃ j, x j < y j) (i : V) :
    matApply B x i < matApply B y i := by
  classical
  obtain ⟨j,hj⟩ := h'
  exact Finset.sum_lt_sum
    (fun j (_ : j ∈ Finset.univ) => mul_le_mul_of_nonneg_left (h j) (hp i j).le)
    ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left hj (hp i j)⟩

theorem mat_apply_smul (B : V → V → ℝ) (a : ℝ) (x : V → ℝ) (i : V) :
    matApply B (a • x) i = a * matApply B x i := by
  unfold matApply
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change B i j * (a*x j) = a*(B i j*x j)
  ring

theorem positive_matrix_has_positive_eigenpair (B : V → V → ℝ) (hp : ∀ i j, 0 < B i j) :
    ∃ l : ℝ, 0 < l ∧ ∃ x : V → ℝ, (∀ i, 0 < x i) ∧ ∀ i, matApply B x i = l*x i := by
  classical
  let M : ℝ := 1 + ∑ i : V, matApply B (fun _ => 1) i
  have hM (i : V) : matApply B (fun _ => 1) i ≤ M := by
    have h := Finset.single_le_sum (f := fun i => matApply B (fun _ => 1) i)
      (fun j _ => Finset.sum_nonneg (fun k _ => by simp [(hp j k).le])) (Finset.mem_univ i)
    dsimp [M]; linarith
  let i₀ : V := Classical.choice inferInstance
  have hMpos : 0 < M := (positive_mat_apply B hp _ (fun i => zero_le_one)
    ⟨i₀, zero_lt_one⟩ i₀).trans_le (hM i₀)
  let K := {z : (V → ℝ) × ℝ |
    z.1 ∈ stdSimplex ℝ V ∧ z.2 ∈ Icc 0 M ∧ ∀ i, matApply B z.1 i ≤ z.2*z.1 i}
  have hc : ∀ i, Continuous (fun z : (V → ℝ) × ℝ => matApply B z.1 i) := by
    intro i
    unfold matApply
    exact continuous_finset_sum _ (fun j _ => continuous_const.mul ((continuous_apply j).comp continuous_fst))
  have hK : IsCompact K := by
    have hEq : K = ((stdSimplex ℝ V ×ˢ Icc (0:ℝ) M) ∩
      ⋂ i : V, {z : (V → ℝ) × ℝ | matApply B z.1 i ≤ z.2*z.1 i}) := by
      ext z
      simp [K,and_assoc]
    rw [hEq]
    apply ((isCompact_stdSimplex V).prod isCompact_Icc).inter_right
    apply isClosed_iInter
    intro i
    exact isClosed_le (hc i) (continuous_snd.mul ((continuous_apply i).comp continuous_fst))
  have hn : K.Nonempty := by
    let N : ℝ := Fintype.card V
    have hN : 0 < N := by dsimp [N]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
    refine ⟨⟨fun _ => N⁻¹,M⟩, ⟨?_,?_,?_⟩⟩
    · refine ⟨(fun _ => inv_nonneg.mpr hN.le), ?_⟩
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      change N * N⁻¹ = 1
      exact mul_inv_cancel₀ hN.ne'
    · exact ⟨hMpos.le,le_rfl⟩
    · intro i
      have h := mul_le_mul_of_nonneg_left (hM i) (inv_nonneg.mpr hN.le)
      change matApply B (fun _ : V => N⁻¹) i ≤ M*N⁻¹
      have he : (fun _ : V => N⁻¹) = N⁻¹ • (fun _ : V => (1:ℝ)) := by ext; simp
      rw [he,mat_apply_smul,mul_comm M]
      exact h
  obtain ⟨z,hz,hmin⟩ := hK.exists_isMinOn hn continuous_snd.continuousOn
  have hx : ∀ i, 0 ≤ z.1 i := hz.1.1
  have hx' : ∃ i, 0 < z.1 i := by
    by_contra! h
    have hh (i : V) : z.1 i = 0 := le_antisymm (h i) (hx i)
    have hh' := hz.1.2
    simp [hh] at hh'
  have hBx (i : V) : 0 < matApply B z.1 i := positive_mat_apply B hp _ hx hx' i
  have hzl : 0 < z.2 := by
    have hh := (hBx i₀).trans_le (hz.2.2 i₀)
    exact pos_of_mul_pos_left hh (hx i₀)
  have hzx (i : V) : 0 < z.1 i :=
    pos_of_mul_pos_right ((hBx i).trans_le (hz.2.2 i)) hzl.le
  refine ⟨z.2,hzl,z.1,hzx,fun i => le_antisymm (hz.2.2 i) ?_⟩
  by_contra! hstrict
  let y := matApply B z.1
  let C : ℝ := ∑ j, y j
  have hC : 0 < C := (hBx i₀).trans_le
    (Finset.single_le_sum (f:=y) (fun j _ => (hBx j).le) (Finset.mem_univ i₀))
  have hBy (j : V) : matApply B y j < z.2*y j := by
    rw [← mat_apply_smul B z.2 z.1 j]
    exact positive_mat_strict B hp y (z.2 • z.1) (hz.2.2) ⟨i,hstrict⟩ j
  let a : ℝ := Finset.univ.sup' ⟨i₀,Finset.mem_univ _⟩ (fun j => matApply B y j / y j)
  have ha₁ (j : V) : matApply B y j / y j ≤ a := Finset.le_sup' (fun j => matApply B y j / y j) (Finset.mem_univ j)
  have ha₂ : a < z.2 := (Finset.sup'_lt_iff _).mpr (fun j _ => (div_lt_iff₀ (hBx j)).mpr (hBy j))
  have ha₀ : 0 ≤ a := (div_pos (positive_mat_apply B hp y (fun j => (hBx j).le)
      ⟨i₀,hBx i₀⟩ i₀) (hBx i₀)).le.trans (ha₁ i₀)
  let w : (V → ℝ) × ℝ := (C⁻¹ • y,a)
  have hw : w ∈ K := by
    refine ⟨⟨?_, ?_⟩, ⟨ha₀,ha₂.le.trans hz.2.1.2⟩,?_⟩
    · intro j
      exact mul_nonneg (inv_nonneg.mpr hC.le) (hBx j).le
    · change (∑ j, C⁻¹ * y j) = 1
      rw [← Finset.mul_sum,inv_mul_cancel₀ hC.ne']
    · intro j
      change matApply B (C⁻¹ • y) j ≤ a * (C⁻¹*y j)
      rw [mat_apply_smul, ← mul_left_comm]
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (hBx j)).mp (ha₁ j)) (inv_nonneg.mpr hC.le)
  exact (not_le_of_gt ha₂) (hmin hw)
end GibbsFit
