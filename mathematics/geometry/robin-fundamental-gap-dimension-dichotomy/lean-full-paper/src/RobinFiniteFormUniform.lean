import RobinNonorthogonalTrial
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
set_option maxHeartbeats 800000
def coefficientEnergy {N : ℕ} (a : Fin N→ℝ) : ℝ := ∑ i,(a i)^2
def matrixForm {N : ℕ} (T : Fin N→Fin N→ℝ) (a : Fin N→ℝ) : ℝ :=
  ∑ i,∑ j,(a i*a j)*T i j
theorem matrix_form_bound {N : ℕ} (T : Fin N→Fin N→ℝ) {δ : ℝ} (hδ : 0≤δ)
    (hT : ∀ i j,|T i j|≤δ) (a : Fin N→ℝ) :
    |matrixForm T a|≤(N:ℝ)^2*δ*coefficientEnergy a := by
  unfold matrixForm
  have hh (i : Fin N) : (a i)^2≤coefficientEnergy a :=
    Finset.single_le_sum (fun j _=>sq_nonneg (a j)) (Finset.mem_univ i)
  have he (i j : Fin N) : |a i*a j|≤coefficientEnergy a := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|a i|-|a j|),sq_abs (a i),sq_abs (a j),hh i,hh j]
  have H (i j : Fin N) : |(a i*a j)*T i j|≤δ*coefficientEnergy a := by
    rw [abs_mul]
    exact (mul_le_mul (he i j) (hT i j) (abs_nonneg _) (Finset.sum_nonneg fun _ _=>sq_nonneg _)).trans_eq (mul_comm _ _)
  calc
    _ ≤ ∑ i, |∑ j,(a i*a j)*T i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin N,∑ j : Fin N,|(a i*a j)*T i j| :=
      Finset.sum_le_sum fun i _=>Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin N,∑ _j : Fin N,δ*coefficientEnergy a :=
      Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>H i j
    _ = _ := by simp; ring

theorem matrix_form_sub {N : ℕ} (S T : Fin N→Fin N→ℝ) (a : Fin N→ℝ) :
    matrixForm S a-matrixForm T a=matrixForm (fun i j=>S i j-T i j) a := by
  unfold matrixForm
  simp_rw [mul_sub,Finset.sum_sub_distrib]
theorem matrix_form_uniform {N : ℕ} (S : ℕ→Fin N→Fin N→ℝ) (T : Fin N→Fin N→ℝ)
    (h : ∀ i j,Tendsto (fun n=>S n i j) atTop (𝓝 (T i j))) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n in atTop,∀ a : Fin N→ℝ,|matrixForm (S n) a-matrixForm T a|≤ε*coefficientEnergy a := by
  let δ:=ε/((N:ℝ)^2+1)
  have hd : 0<δ := by dsimp [δ]; positivity
  have H (i j : Fin N) : ∀ᶠ n in atTop,|S n i j-T i j|≤δ :=
    ((Metric.tendsto_nhds.mp (h i j)) δ hd).mono fun n hn=>by
      rw [Real.dist_eq] at hn
      exact hn.le
  have H' : ∀ᶠ n in atTop, ∀ i j, |S n i j-T i j|≤δ := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    exact H i
  filter_upwards [H'] with n hn a
  rw [matrix_form_sub]
  refine (matrix_form_bound _ hd.le hn a).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _=>sq_nonneg _)
  dsimp [δ]
  have he : (N:ℝ)^2*(ε/((N:ℝ)^2+1))=ε*(N:ℝ)^2/((N:ℝ)^2+1) := by ring
  rw [he,div_le_iff₀ (by positivity : 0<(N:ℝ)^2+1)]
  nlinarith
theorem norm_linear_combination_matrix {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {N : ℕ} (u : Fin N→H) (a : Fin N→ℝ) :
    ‖∑ i,a i•u i‖^2=matrixForm (fun i j=>⟪u i,u j⟫_ℝ) a := by
  rw [←real_inner_self_eq_norm_sq, sum_inner]
  unfold matrixForm
  apply Finset.sum_congr rfl
  intro i hi
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [real_inner_smul_left,real_inner_smul_right]
  ring
#print axioms matrix_form_bound
#print axioms matrix_form_sub
#print axioms matrix_form_uniform
#print axioms norm_linear_combination_matrix
end RobinFull
