import RobinChartMinmax

open Filter Topology Set
open scoped BigOperators InnerProductSpace

noncomputable section
namespace RobinSmoothing

variable {V H G K ι : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- Coercivity and compactness are on the one fixed reference graph form.
The compact embedding is stated before multiplying trial functions by any
varying chart coefficient or selecting any spectral space. -/
structure ChartTransferCore (V H G K ι : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K] where
  P : ℕ → MinmaxFrame V H K ι
  P₀ : MinmaxFrame V H K ι
  bulk : V →L[ℝ] H
  derivativesAndTrace : V →L[ℝ] G
  massWeight : ℕ → H →L[ℝ] H
  massWeight₀ : H →L[ℝ] H
  formWeight : ℕ → G →L[ℝ] K
  formWeight₀ : G →L[ℝ] K
  mass_eq : ∀ n u, (P n).mass u = massWeight n (bulk u)
  mass_eq₀ : ∀ u, P₀.mass u = massWeight₀ (bulk u)
  energy_eq : ∀ n u, (P n).energy u = formWeight n (derivativesAndTrace u)
  energy_eq₀ : ∀ u, P₀.energy u = formWeight₀ (derivativesAndTrace u)
  massBound : ℝ
  uniformMassOperator : ∀ n, ‖massWeight n‖ ≤ massBound
  coerciveConstant : ℝ
  coerciveConstant_nonneg : 0≤coerciveConstant
  uniformCoercivity : ∀ n u, ‖u‖ ≤ coerciveConstant*(‖(P n).mass u‖+‖(P n).energy u‖)
  chartCompactEmbedding : ∀ (U : ℕ → ι → V) (C : ℝ),
    (∀ n j, ‖U n j‖≤C) →
    ∃ s : ℕ→ℕ, Tendsto s atTop atTop ∧ ∃ v : ι→V, ∀ (c : ι→ℝ),
      Tendsto (fun n => bulk (trialCombination (U (s n)) c)) atTop
        (𝓝 (bulk (trialCombination v c))) ∧
      WeakConvergence (fun n => derivativesAndTrace (trialCombination (U (s n)) c))
        (derivativesAndTrace (trialCombination v c))

structure ChartTransferData (V H G K ι : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    extends ChartTransferCore V H G K ι where
  weightedMassStrong : ∀ u, Tendsto (fun n => massWeight n u) atTop (𝓝 (massWeight₀ u))
  weightedEnergyStrong : ∀ u, Tendsto (fun n => formWeight n u) atTop (𝓝 (formWeight₀ u))
  weightedAdjointStrong : ∀ u,
    Tendsto (fun n => (formWeight n).adjoint u) atTop (𝓝 (formWeight₀.adjoint u))

theorem single_coeffs [DecidableEq ι] (j : ι) :
    UnitCoefficients (fun i : ι => if i=j then 1 else 0) := by
  unfold UnitCoefficients
  simp [ite_pow]

theorem trial_single [DecidableEq ι] (u : ι → V) (j : ι) :
    trialCombination u (fun i : ι => if i=j then 1 else 0) = u j := by
  unfold trialCombination
  simp [ite_smul]

theorem chart_mode_bound (A : ChartTransferData V H G K ι)
    (r : ℕ→ℕ) (C : ℝ) (hC : ∀ n, (A.P (r n)).value≤C) :
    ∀ n j, ‖(A.P (r n)).modes j‖≤A.coerciveConstant*(1+Real.sqrt C) := by
  classical
  intro n j
  have hC0 : 0≤C := (A.P (r n)).value_nonneg.trans (hC n)
  have hm := (A.P (r n)).mode_mass _ (single_coeffs j)
  have he := ((A.P (r n)).mode_energy _ (single_coeffs j)).trans (hC n)
  rw [trial_single] at hm he
  apply (A.uniformCoercivity (r n) ((A.P (r n)).modes j)).trans
  rw [hm]
  apply mul_le_mul_of_nonneg_left (add_le_add_left _ 1) A.coerciveConstant_nonneg
  exact (Real.le_sqrt (norm_nonneg _) hC0).mpr he

theorem varying_mass_strong (A : ChartTransferData V H G K ι)
    (s : ℕ→ℕ) (hs : Tendsto s atTop atTop) (u : ℕ→H) (u₀ : H)
    (hu : Tendsto u atTop (𝓝 u₀)) :
    Tendsto (fun n => A.massWeight (s n) (u n)) atTop (𝓝 (A.massWeight₀ u₀)) := by
  have hsmall : Tendsto (fun n => A.massWeight (s n) (u n-u₀)) atTop (𝓝 0) := by
    have hdist := tendsto_iff_norm_sub_tendsto_zero.mp hu
    have hbound := (tendsto_const_nhds (x := A.massBound)).mul hdist
    rw [mul_zero] at hbound
    apply squeeze_zero_norm (fun n => ?_) hbound
    exact ((A.massWeight (s n)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (A.uniformMassOperator (s n)) (norm_nonneg _))
  have hconst := (A.weightedMassStrong u₀).comp hs
  simpa only [Function.comp_apply,map_sub,sub_add_cancel,zero_add] using hsmall.add hconst

theorem chart_mode_compactness (A : ChartTransferData V H G K ι) :
    ModeCompactness A.P A.P₀ := by
  classical
  intro r hr ⟨C,hC⟩
  let U := fun n => (A.P (r n)).modes
  obtain ⟨s,hs,v,hv⟩ := A.chartCompactEmbedding U _ (chart_mode_bound A r C hC)
  refine ⟨s,hs,v,fun c hc => ?_⟩
  refine ⟨?_,?_⟩
  · simp only [A.mass_eq,A.mass_eq₀]
    exact varying_mass_strong A (r ∘ s) (hr.comp hs) _ _ (hv c).1
  · simp only [A.energy_eq,A.energy_eq₀]
    let L := A.coerciveConstant*(1+Real.sqrt C)
    have hL : 0≤L := mul_nonneg A.coerciveConstant_nonneg (by positivity)
    have hbound (n : ℕ) :
        ‖A.derivativesAndTrace (trialCombination (U (s n)) c)‖ ≤
        ‖A.derivativesAndTrace‖*((Fintype.card ι : ℝ)*L) := by
      apply (A.derivativesAndTrace.le_opNorm _).trans
      gcongr
      unfold trialCombination
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ _ : ι, L := by
          apply Finset.sum_le_sum
          intro j _
          rw [norm_smul,Real.norm_eq_abs]
          simpa only [one_mul] using mul_le_mul (unit_coeff_bound hc j)
            (chart_mode_bound A r C hC (s n) j) (norm_nonneg _) zero_le_one
        _ = _ := by simp
    exact weakConvergence_linear (fun n => A.formWeight (r (s n))) A.formWeight₀
      _ _ _ hbound (hv c).2 (fun w => (A.weightedAdjointStrong w).comp (hr.comp hs))

theorem robin_chart_fixed_index_converges (A : ChartTransferData V H G K ι) :
    Tendsto (fun n => (A.P n).value) atTop (𝓝 A.P₀.value) :=
  fixed_index_value_convergence A.P A.P₀
    (fun u => by simpa only [A.mass_eq,A.mass_eq₀] using A.weightedMassStrong (A.bulk u))
    (fun u => by simpa only [A.energy_eq,A.energy_eq₀] using A.weightedEnergyStrong (A.derivativesAndTrace u))
    (chart_mode_compactness A)

#print axioms robin_chart_fixed_index_converges

end RobinSmoothing
