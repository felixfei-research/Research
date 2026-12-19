import IRWPositiveLimit
import Mathlib.Analysis.SpecificLimits.Basic
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators ProbabilityTheory
namespace IRWHarmonic

noncomputable def quarterScale (x : ℝ) := Real.sqrt (Real.sqrt x)

def scaleBy (s : ℝ) (z : State) : State := (s^3*z.1,s*z.2)
noncomputable def scaledState (t : ℝ) (z : State) : State := scaleBy (Real.sqrt t)⁻¹ z

lemma quarterScale_pos {x : ℝ} (hx : 0<x) : 0<quarterScale x :=
  Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx)
lemma quarterScale_nonneg (x : ℝ) : 0≤quarterScale x := Real.sqrt_nonneg _
lemma quarterScale_mono {x y : ℝ} (h : x≤y) : quarterScale x≤quarterScale y :=
  Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h)
lemma quarterScale_mul {x y : ℝ} (hx : 0≤x) (_hy : 0≤y) :
    quarterScale (x*y)=quarterScale x*quarterScale y := by
  unfold quarterScale
  rw [Real.sqrt_mul hx,Real.sqrt_mul (Real.sqrt_nonneg _)]
lemma quarterScale_div {x y : ℝ} (hx : 0≤x) (_hy : 0≤y) :
    quarterScale (x/y)=quarterScale x/quarterScale y := by
  unfold quarterScale
  rw [Real.sqrt_div hx,Real.sqrt_div (Real.sqrt_nonneg _)]
lemma quarterScale_real_rpow {x : ℝ} (hx : 0≤x) : quarterScale x=x^((1:ℝ)/4) := by
  unfold quarterScale
  rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,←Real.rpow_mul hx]
  norm_num
lemma quarterScale_continuous : Continuous quarterScale := Real.continuous_sqrt.comp Real.continuous_sqrt
lemma quarterScale_one : quarterScale 1=1 := by simp [quarterScale]

lemma scaledState_measurable (t : ℝ) : Measurable (scaledState t) := by unfold scaledState scaleBy; fun_prop

noncomputable def scaledExpectation (μ : Measure ℝ) [IsFiniteMeasure μ]
    (F : State→ℝ) (n : ℕ) (t : ℝ) (z : State) :=
  expect μ (F ∘ scaledState t) n z

noncomputable def survMass (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℕ) (z : State) : ℝ :=
  (killedStep μ n z).real univ

theorem killedStep_add (μ : Measure ℝ) [IsFiniteMeasure μ] (k m : ℕ) :
    killedStep μ (k+m) = killedStep μ m ∘ₖ killedStep μ k := by
  induction k with
  | zero => simp [killedStep]
  | succ k ih => rw [Nat.succ_add,killedStep,ih,killedStep,Kernel.comp_assoc]

theorem killedStep_mass_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (n : ℕ) (z : State) : killedStep μ n z univ≤1 := by
  classical
  have h1 (x : State) : killed μ x univ ≤ 1 := by
    by_cases h : x∈admissible
    · rw [killed_apply_exact μ x h MeasurableSet.univ]
      exact (measure_mono (Set.subset_univ _)).trans_eq (measure_univ)
    · unfold killed
      rw [Kernel.piecewise_apply,if_neg h]
      simp
  induction n generalizing z with
  | zero => simp [killedStep,Kernel.id,Kernel.deterministic_apply]
  | succ n ih =>
    rw [killedStep,Kernel.comp_apply' _ _ _ MeasurableSet.univ]
    exact (lintegral_mono (fun _=>ih _)).trans (by simpa [lintegral_const] using h1 z)

theorem scaled_integrable (μ : Measure ℝ) [IsFiniteMeasure μ]
    {F : State→ℝ} (hF : Measurable F) {M : ℝ} (hM : ∀ y, |F y|≤M)
    (n : ℕ) (t : ℝ) (z : State) :
    Integrable (F ∘ scaledState t) (killedStep μ n z) := by
  apply Integrable.of_bound ((hF.comp (scaledState_measurable t)).aestronglyMeasurable) M
  exact ae_of_all _ (fun y=>by simpa [Function.comp_def,Real.norm_eq_abs] using hM (scaledState t y))

theorem abs_scaled_expectation_le (μ : Measure ℝ) [IsFiniteMeasure μ]
    {F : State→ℝ} (hF : Measurable F) {M : ℝ} (hM : ∀ y, |F y|≤M)
    (n : ℕ) (t : ℝ) (z : State) :
    |scaledExpectation μ F n t z|≤M*survMass μ n z := by
  unfold scaledExpectation expect survMass
  rw [←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have h := integral_mono (scaled_integrable μ hF hM n t z).norm (integrable_const (M:ℝ))
    (fun v=>by simpa [Function.comp_def,Real.norm_eq_abs] using hM (scaledState t v))
  simpa [integral_const,smul_eq_mul,mul_comm] using h

theorem scaled_markov_split (μ : Measure ℝ) [IsFiniteMeasure μ]
    {F : State→ℝ} (hF : Measurable F) {M : ℝ} (hM : ∀ y, |F y|≤M)
    (k m : ℕ) (t : ℝ) (z : State) :
    scaledExpectation μ F (k+m) t z = ∫ v,scaledExpectation μ F m t v ∂killedStep μ k z := by
  have hi := scaled_integrable μ hF hM (k+m) t z
  unfold scaledExpectation expect
  rw [killedStep_add] at hi ⊢
  exact Kernel.integral_comp hi

end IRWHarmonic
