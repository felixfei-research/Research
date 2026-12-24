import IwaniecActualPeriodicAverage

/-! The actual symmetric averaging deficit of the minimizing periodic
potential is second order in the translation error. This is the
quantitative variational estimate preceding the slack cutoff in §2. -/
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace
namespace IwaniecMartin
local instance : Fact ((1:ℝ≥0∞)≤2) := ⟨by norm_num⟩
attribute [local instance] Real.fact_zero_lt_one
variable {d : Type*} [Fintype d] [DecidableEq d]
variable {U E : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
local notation "μ" => actualTorusHaar d

theorem actual_periodic_symmetric_deficit_pointwise (y : ActualTorus d) (h ζ : H2 μ U) :
    ⟪h,ζ-actualTorusShift y ζ⟫+⟪h,ζ-actualTorusShift (-y) ζ⟫ =
      ⟪h-actualTorusShift y h,ζ-actualTorusShift y ζ⟫ := by
  simp only [inner_sub_left,inner_sub_right]
  rw [(actualTorusShift (E:=U) y).inner_map_map h ζ,(actualTorusShift (E:=U) y).inner_map_eq_flip h ζ,actualTorusShift_inverse]
  ring

theorem actual_periodic_residual_translation_bound (A : d→E→L[ℝ]U) (a : E) (R : ℝ)
    (η ζ : H2 μ U) (hζ : ζ∈actualPeriodicConstraint A a R)
    (hmin : ‖η-ζ‖=⨅ v : actualPeriodicConstraint A a R,‖η-(v:H2 μ U)‖)
    (y : ActualTorus d) :
    ‖(η-ζ)-actualTorusShift y (η-ζ)‖≤2*‖η-actualTorusShift y η‖ := by
  have hC := literal_periodic_minimizer_translation_contraction A a R y η ζ hζ hmin
  rw [norm_sub_rev, norm_sub_rev (actualTorusShift y η)] at hC
  rw [map_sub,show (η-ζ)-(actualTorusShift y η-actualTorusShift y ζ) =
    (η-actualTorusShift y η)-(ζ-actualTorusShift y ζ) by abel]
  exact (norm_sub_le _ _).trans (by linarith)

theorem literal_periodic_even_average_deficit (A : d→E→L[ℝ]U) (a : E) (R : ℝ) (hR:0≤R)
    (η ζ : H2 μ U) (hζ : ζ∈actualPeriodicConstraint A a R)
    (hmin : ‖η-ζ‖=⨅ v : actualPeriodicConstraint A a R,‖η-(v:H2 μ U)‖)
    (ν : Measure (ActualTorus d)) [IsProbabilityMeasure ν]
    (heven : MeasurePreserving (fun y : ActualTorus d=>-y) ν ν)
    (B : ℝ) (hB : 0≤B) (hbound : ∀ᵐ y ∂ν,‖η-actualTorusShift y η‖≤B) :
    0≤⟪η-ζ,ζ-actualPeriodicAverage ν ζ⟫ ∧
      ⟪η-ζ,ζ-actualPeriodicAverage ν ζ⟫≤B^2 := by
  let h := η-ζ
  let g (y : ActualTorus d) := ⟪h,ζ-actualTorusShift y ζ⟫
  have hgc : Continuous g := continuous_const.inner (continuous_const.sub (actualTorusShift_continuous_orbit ζ))
  have hgi : Integrable g ν := hgc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hgNeg : Integrable (fun y=>g (-y)) ν := (hgc.comp continuous_neg).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hEq : (∫ y,g (-y) ∂ν)=∫ y,g y ∂ν :=
    heven.integral_comp (Homeomorph.neg (ActualTorus d)).measurableEmbedding g
  have hg : (∫ y,g y ∂ν)=⟪h,ζ-actualPeriodicAverage ν ζ⟫ := by
    dsimp [g]
    simp_rw [inner_sub_right]
    have hi : Integrable (fun y=>⟪h,actualTorusShift y ζ⟫) ν :=
      (innerSL ℝ h).integrable_comp (actualTorusShift_integrable_orbit ν ζ)
    rw [integral_sub (integrable_const _) hi,←actualPeriodicAverage_inner]
    simp
  have hbound' : ∀ᵐ y ∂ν,g y+g (-y)≤2*B^2 := by
    filter_upwards [hbound] with y hy
    dsimp [g]
    rw [actual_periodic_symmetric_deficit_pointwise]
    have hηζ := literal_periodic_minimizer_translation_contraction A a R y η ζ hζ hmin
    rw [norm_sub_rev (actualTorusShift y ζ),norm_sub_rev (actualTorusShift y η)] at hηζ
    have hr := actual_periodic_residual_translation_bound A a R η ζ hζ hmin y
    change ‖h-actualTorusShift y h‖≤2*‖η-actualTorusShift y η‖ at hr
    have h1 : ‖h-actualTorusShift y h‖≤2*B := hr.trans (by linarith)
    have h2 : ‖ζ-actualTorusShift y ζ‖≤B := hηζ.trans hy
    exact (real_inner_le_norm _ _).trans (by
      have ht := mul_le_mul h1 h2 (norm_nonneg _) (by positivity : 0≤2*B)
      nlinarith only [ht])
  have hInt := integral_mono_ae (hgi.add hgNeg) (integrable_const (2*B^2)) hbound'
  change (∫ y,g y+g (-y) ∂ν)≤∫ _y : ActualTorus d,2*B^2 ∂ν at hInt
  rw [integral_add hgi hgNeg,hEq,hg,integral_const] at hInt
  simp at hInt
  have hC : Convex ℝ (actualPeriodicConstraint (d:=d) A a R) := literal_convex_weak_constraint μ _ _ _ _
  have hvar := (norm_eq_iInf_iff_real_inner_le_zero hC hζ).mp hmin
    (actualPeriodicAverage ν ζ) (actualPeriodicAverage_admissible A a R hR ν ζ hζ)
  change ⟪h,actualPeriodicAverage ν ζ-ζ⟫≤0 at hvar
  rw [show actualPeriodicAverage ν ζ-ζ=-(ζ-actualPeriodicAverage ν ζ) by abel,inner_neg_right] at hvar
  exact ⟨by linarith,by linarith⟩

#print axioms IwaniecMartin.actual_periodic_symmetric_deficit_pointwise
#print axioms IwaniecMartin.actual_periodic_residual_translation_bound
#print axioms IwaniecMartin.literal_periodic_even_average_deficit
end IwaniecMartin

