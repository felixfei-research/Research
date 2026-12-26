import NativeFockR75
import NeutralFrohlichActualScaledShortFrame

/-! The actual moving short profiles of the paper are now substituted
in the physical Fock B-field and residual estimates. The previous
short-frame constructor's abstract CCR premise is no longer required. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

theorem actual_scaled_short_Fock_B_gram (K : ℕ) (x : ι → PhysSpace) (hx : Function.Injective x)
    (c0 α : ℝ) (hc0 : 0 < c0) (hα : 0 < α)
    (h : Fin 3 → PhysSpace → ℝ) (L : PhysSpace → ℝ) (ψ : ∀ n, Sector n → E)
    (hhs : ∀ l y, 1 ≤ ‖y‖ → h l y=0)
    (hhm : ∀ l, Measurable (h l)) (hhI : ∀ l, Integrable (fun y => ‖h l y‖^2) volume)
    (hL : MemLp L 2 volume) (hψ : ∀ n ≤ K, MemLp (ψ n) 2 (ν n)) (hB : ∀ n ≤ K, Bosonic (ψ n)) :
    (∑ i, ∑ l, fieldEnergyActual K (shortHFrame x c0 α h i l)
      (scalarOverlap (shortHFrame x c0 α h i l) L) ψ) ≤
      4*(globalRadius c0 α * shortHUnitTrace h)*shiftedNumberActual K L ψ +
      2*(globalRadius c0 α * shortHUnitTrace h)*(Fintype.card ι : ℝ)*finiteFockEnergy K ψ := by
  let s : ι → Set PhysSpace := fun i => Metric.ball (x i) (localRadius c0 α (nearestSeparation x i))
  have hzero (i : ι) (l : Fin 3) (y : PhysSpace) (hy : y ∉ s i) : shortHFrame x c0 α h i l y = 0 :=
    actual_scaled_profile_support _ _ (actual_short_frame_radius_pos x hx c0 α hc0 hα i)
      _ (hhs l) _ y hy
  have hh (i : ι) (l : Fin 3) : MemLp (shortHFrame x c0 α h i l) 2 volume := by
    have hm : Measurable (shortHFrame x c0 α h i l) := by
      unfold shortHFrame scaledShortProfile
      dsimp only
      exact ((hhm l).comp (by fun_prop)).const_mul _
    exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2
      (actual_scaled_profile_sq_integrable _ _ (actual_short_frame_radius_pos x hx c0 α hc0 hα i)
      _ (hhI l) _)
  have hC := mul_nonneg (globalRadius_pos hc0 hα).le (shortHUnitTrace_nonneg h)
  have htrace (i : ι) : ∑ l, smearEnergy (shortHFrame x c0 α h i l) ≤ globalRadius c0 α * shortHUnitTrace h := by
    rw [mul_comm]
    exact actual_h_trace_uniform_cap _ c0 α (actual_short_frame_radius_pos x hx c0 α hc0 hα i)
      (min_le_left _ _) h (x i)
  exact physical_actual_B_field_gram K s (fun _ => Metric.isOpen_ball.measurableSet)
    (actual_moving_balls_pairwise_disjoint x c0 α) _ L ψ hzero hh hL hψ hB _ hC htrace

theorem actual_scaled_short_Fock_residual (K : ℕ) (x : ι → PhysSpace) (hx : Function.Injective x)
    (c0 α : ℝ) (hc0 : 0 < c0) (hα : 0 < α)
    (a : ι → Fin 3 → ℝ) (D : Fin 3 → PhysSpace → ℝ) (L : PhysSpace → ℝ)
    (ψ : ∀ n, Sector n → E)
    (hDs : ∀ l y, 1 ≤ ‖y‖ → D l y=0) (hDm : ∀ l, Measurable (D l))
    (hDI : ∀ l, Integrable (fun y => ‖D l y‖^2) volume) (ha : ∀ i, (∑ l, (a i l)^2)≤1/16)
    (hL : MemLp L 2 volume) (hψ : ∀ n ≤ K, MemLp (ψ n) 2 (ν n)) (hB : ∀ n ≤ K, Bosonic (ψ n)) :
    |physical_field_pair K (fun y => ∑ i, shortRFrame x c0 α a D i y)
      (scalarOverlap (fun y => ∑ i, shortRFrame x c0 α a D i y) L) ψ| ≤
      2 * Real.sqrt (finiteFockEnergy K ψ) *
        Real.sqrt ((shortRUnitTrace D * frameRadiusCost x c0 α) * shiftedNumberActual K L ψ) := by
  let s : ι → Set PhysSpace := fun i => Metric.ball (x i) (localRadius c0 α (nearestSeparation x i))
  have hrzero (i : ι) (y : PhysSpace) (hy : y ∉ s i) : shortRFrame x c0 α a D i y = 0 :=
    actual_residual_profile_support _ (actual_short_frame_radius_pos x hx c0 α hc0 hα i)
      (a i) D hDs _ y hy
  have hr (i : ι) : MemLp (shortRFrame x c0 α a D i) 2 volume := by
    have hm : Measurable (shortRFrame x c0 α a D i) := by
      unfold shortRFrame actualResidualProfile scaledShortProfile
      exact Finset.measurable_sum _ (fun l _=>(((hDm l).comp (by fun_prop)).const_mul _).const_mul _)
    exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2
      (actual_residual_profile_trace _ (actual_short_frame_radius_pos x hx c0 α hc0 hα i)
      (a i) (ha i) D hDI _ hDm).1
  have hsum : MemLp (fun y => ∑ i, shortRFrame x c0 α a D i y) 2 volume :=
    memLp_finset_sum _ (fun i _ => hr i)
  have htrace : smearEnergy (fun y => ∑ i, shortRFrame x c0 α a D i y) ≤
      shortRUnitTrace D * frameRadiusCost x c0 α := by
    unfold smearEnergy
    rw [disjoint_supported_real_sum_integral_sq volume s
      (actual_moving_balls_pairwise_disjoint x c0 α) _ hrzero hr]
    unfold shortRFrame frameRadiusCost shortRUnitTrace
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hi := (actual_residual_profile_trace _ (actual_short_frame_radius_pos x hx c0 α hc0 hα i)
      (a i) (ha i) D hDI (x i) hDm).2
    exact hi.trans_eq (by ring)
  have hg : 0 ≤ shiftedNumberActual K L ψ := by
    unfold shiftedNumberActual columnEnergy smearEnergy sectorEnergy
    exact add_nonneg (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
      (mul_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _))
  refine (physical_residual_field_expectation_bound K _ L ψ hsum hL hψ hB).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right htrace hg)) (by positivity)

end NeutralFrohlichFock
