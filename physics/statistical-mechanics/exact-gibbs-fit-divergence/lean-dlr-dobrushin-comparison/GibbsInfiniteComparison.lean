import GibbsJointCost
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open scoped BigOperators ENNReal
open Set Function Filter MeasureTheory
namespace GibbsFit.Binary

noncomputable def mismatchExpectation (γ : Measure SpinPair) (j : ℤ) : ℝ :=
  ∫ x,siteMismatch j x ∂γ
theorem siteMismatch_integrable (γ : Measure SpinPair) [IsFiniteMeasure γ] (j : ℤ) :
    Integrable (siteMismatch j) γ :=
  (siteMismatch_cont j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
theorem mismatchExpectation_bounds (γ : Measure SpinPair) [IsProbabilityMeasure γ] (j : ℤ) :
    mismatchExpectation γ j ∈ Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg (siteMismatch_nonneg j),?_⟩
  have h := integral_mono (siteMismatch_integrable γ j) (integrable_const (1:ℝ))
    (siteMismatch_le_one j)
  simpa [mismatchExpectation] using h
theorem mismatchField_as_siteMismatch (a : ℕ→ℝ) (j : ℤ) (r : ℕ) (x : SpinPair) :
    mismatchField a j x.1 x.2 r =
      |a r| *(siteMismatch (j+r) x+siteMismatch (j-r) x) := by
  unfold mismatchField siteMismatch
  split <;> split <;> ring

theorem integrate_mismatchField_bound (a : ℕ→ℝ) (ha : Summable (fun r=>|a r|)) (j : ℤ)
    (γ : Measure SpinPair) [IsProbabilityMeasure γ] (D : ℝ)
    (hD : ∀ i, mismatchExpectation γ i ≤ D) :
    (∫ x,∑' r, mismatchField a j x.1 x.2 r ∂γ) ≤ (2*∑' r, |a r|)*D := by
  let G (r : ℕ) (x : SpinPair) := mismatchField a j x.1 x.2 r
  have hi (r : ℕ) : Integrable (G r) γ := by
    have h := ((siteMismatch_integrable γ (j+r)).add (siteMismatch_integrable γ (j-r))).const_mul |a r|
    exact h.congr (Eventually.of_forall (fun x => (mismatchField_as_siteMismatch a j r x).symm))
  have hf (r : ℕ) : (∫ x,G r x ∂γ) = |a r| *(mismatchExpectation γ (j+r)+mismatchExpectation γ (j-r)) := by
    simp_rw [G,mismatchField_as_siteMismatch]
    rw [integral_const_mul,integral_add (siteMismatch_integrable γ (j+r))
      (siteMismatch_integrable γ (j-r))]
    rfl
  have hn (r : ℕ) : (∫ x,‖G r x‖ ∂γ) = ∫ x,G r x ∂γ := by
    apply integral_congr_ae
    exact Eventually.of_forall (fun x => Real.norm_of_nonneg (mismatchField_nonneg a j x.1 x.2 r))
  have hsum : Summable (fun r=>∫ x,G r x ∂γ) := by
    refine Summable.of_nonneg_of_le
      (fun r=> integral_nonneg (fun x=>mismatchField_nonneg a j x.1 x.2 r)) ?_ (ha.mul_right 2)
    intro r
    rw [hf]
    exact mul_le_mul_of_nonneg_left
      (by linarith [(mismatchExpectation_bounds γ (j+r)).2,(mismatchExpectation_bounds γ (j-r)).2])
      (abs_nonneg _)
  have ham : Summable (fun r=>∫ x,‖G r x‖ ∂γ) := by simpa only [hn] using hsum
  change (∫ x, ∑' r,G r x ∂γ)≤_
  rw [← integral_tsum_of_summable_integral_norm hi ham]
  calc
    _ ≤ ∑' r, |a r| *(2*D) :=
      hsum.tsum_le_tsum (fun r => by
        rw [hf]
        exact mul_le_mul_of_nonneg_left (by linarith [hD (j+r),hD (j-r)]) (abs_nonneg _))
        (ha.mul_right _)
    _ = _ := by rw [tsum_mul_right]; ring

theorem integrable_mismatchField_tsum (a : ℕ→ℝ) (ha : Summable (fun r=>|a r|)) (j : ℤ)
    (γ : Measure SpinPair) [IsProbabilityMeasure γ] :
    Integrable (fun x => ∑' r,mismatchField a j x.1 x.2 r) γ := by
  have hc (r : ℕ) : Continuous (fun x : SpinPair=>mismatchField a j x.1 x.2 r) := by
    simp_rw [mismatchField_as_siteMismatch]
    exact continuous_const.mul ((siteMismatch_cont _).add (siteMismatch_cont _))
  have hb (r : ℕ) (x : SpinPair) : ‖mismatchField a j x.1 x.2 r‖≤2*|a r| := by
    rw [Real.norm_of_nonneg (mismatchField_nonneg a j x.1 x.2 r),mismatchField_as_siteMismatch,two_mul,
        ← mul_two (|a r|)]
    exact mul_le_mul_of_nonneg_left (by linarith [siteMismatch_le_one (j+r) x,siteMismatch_le_one (j-r) x])
      (abs_nonneg _)
  have h := (tendstoUniformly_tsum (ha.mul_left 2) hb).continuous (Eventually.of_forall
    (fun S=>continuous_finset_sum _ (fun r _=>hc r)))
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem actual_infinite_Dobrushin_coupling (a b : ℕ→ℝ)
    (ha : Summable (fun r=>|a r|)) (hb : Summable (fun r=>|b r|))
    (hθ : 2*(∑' r, |a r|)<1) (μ ν : Measure Configuration)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ j, pairHeatBathLaw a j μ=μ) (hν : ∀ j, pairHeatBathLaw b j ν=ν) :
    ∃ (γ : Measure SpinPair) (hγ : IsProbabilityMeasure γ), InfiniteCoupling μ ν γ ∧
      ∀ j, mismatchExpectation γ j ≤ (∑' r, |a r-b r|)/(1-2*(∑' r, |a r|)) := by
  obtain ⟨γ,hγ,hc,hmin⟩ := exists_minimal_infinite_coupling μ ν
  letI := hγ
  let D := sSup (range (mismatchExpectation γ))
  have hbdd : BddAbove (range (mismatchExpectation γ)) := ⟨1,by rintro _ ⟨j,rfl⟩; exact (mismatchExpectation_bounds γ j).2⟩
  have hD (j : ℤ) : mismatchExpectation γ j≤D := le_csSup hbdd (mem_range_self j)
  let θ := 2*(∑' r, |a r|)
  let δ := ∑' r, |a r-b r|
  have hd : D ≤ δ+θ*D := by
    apply csSup_le (range_nonempty _)
    rintro _ ⟨j,rfl⟩
    have hp : Continuous (fun x : SpinPair=>|generalPairKernel a j x.1-generalPairKernel b j x.2|) :=
      (((generalPairKernel_continuous a ha j).comp continuous_fst).sub
        ((generalPairKernel_continuous b hb j).comp continuous_snd)).abs
    calc
      _ ≤ ∫ x, |generalPairKernel a j x.1-generalPairKernel b j x.2| ∂γ :=
        infinite_optimal_coupling_site_update_bound a b ha hb j μ ν γ hc (hμ j) (hν j) hmin
      _ ≤ ∫ x, δ+(∑' r,mismatchField a j x.1 x.2 r) ∂γ :=
        integral_mono (hp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          ((integrable_const δ).add (integrable_mismatchField_tsum a ha j γ))
          (fun x=> actual_infinite_pair_kernel_comparison a b ha hb j x.1 x.2)
      _ ≤ _ := by
        have hin := integrable_mismatchField_tsum a ha j γ
        rw [integral_add (integrable_const δ) hin,integral_const]
        simpa using add_le_add_left (integrate_mismatchField_bound a ha j γ D hD) δ
  refine ⟨γ,hγ,hc,fun j=> (hD j).trans ((le_div_iff₀ (sub_pos.mpr hθ)).mpr ?_)⟩
  change D*(1-θ)≤δ
  nlinarith
#print axioms actual_infinite_Dobrushin_coupling
end GibbsFit.Binary

