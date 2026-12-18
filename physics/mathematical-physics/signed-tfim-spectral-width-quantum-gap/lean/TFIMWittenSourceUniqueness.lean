import TFIMSchrodingerCoercive
namespace SignedTFIM
open MeasureTheory Filter
open scoped Topology
variable {E I J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Fintype I] [Fintype J]

/-- Homogeneous uniqueness identifies two L² solutions of the same forced tested
equation, even if only one was initially constructed in the vector energy graph. -/
theorem gibbsWitten_distributional_same_source
    (μ : Measure E) [SFinite μ] [μ.IsAddHaarMeasure] [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] (b : I → E) (V : E → ℝ) (hV : ContDiff ℝ 3 V) [DecidableEq J]
    (A : J → J → E → ℝ) (hA : ∀ i j, ContDiff ℝ 1 (A i j)) (κ : ℝ) (hκ : 0 < κ)
    (hPos : ∀ x (v : J → ℝ), κ*(∑ i, (v i)^2) ≤ ∑ i, ∑ j, v i*(A i j x*v j))
    (u v f : J → E → ℝ) (um : ∀ i, Measurable (u i)) (vm : ∀ i, Measurable (v i))
    (iU : ∀ i, Integrable (fun x => (u i x)^2) (gibbsMeasure μ V))
    (iV : ∀ i, Integrable (fun x => (v i x)^2) (gibbsMeasure μ V))
    (hU : ∀ i (φ : E → ℝ), ContDiff ℝ 3 φ → HasCompactSupport φ →
      (∫ y, u i y * gibbsGenerator b V φ y ∂gibbsMeasure μ V) =
        ∫ y, (-∑ j, A i j y*u j y)*φ y ∂gibbsMeasure μ V +
        ∫ y, f i y*φ y ∂gibbsMeasure μ V)
    (hVt : ∀ i (φ : E → ℝ), ContDiff ℝ 3 φ → HasCompactSupport φ →
      (∫ y, v i y * gibbsGenerator b V φ y ∂gibbsMeasure μ V) =
        ∫ y, (-∑ j, A i j y*v j y)*φ y ∂gibbsMeasure μ V +
        ∫ y, f i y*φ y ∂gibbsMeasure μ V) :
    ∀ i, u i =ᵐ[gibbsMeasure μ V] v i := by
  let ν := gibbsMeasure μ V
  letI := gibbsMeasure_compact (μ := μ) V hV.continuous
  let w := fun i => u i-v i
  have wm i : Measurable (w i) := (um i).sub (vm i)
  have iW i : Integrable (fun x => (w i x)^2) ν :=
    squareDiff_integrable ν _ _ (um i) (vm i) (iU i) (iV i)
  have hDist (i : J) (φ : E → ℝ) (hφ : ContDiff ℝ 3 φ) (hcφ : HasCompactSupport φ) :
      (∫ y, w i y * gibbsGenerator b V φ y ∂ν) =
        ∫ y, (-(∑ j, A i j y*w j y))*φ y ∂ν := by
    let T := gibbsGenerator b V φ
    let U := fun y => -(∑ j, A i j y*u j y)
    let W := fun y => -(∑ j, A i j y*v j y)
    have iU₂ (j : J) : MemLp (u j) 2 ν := (memLp_two_iff_integrable_sq (um j).aestronglyMeasurable).2 (iU j)
    have iV₂ (j : J) : MemLp (v j) 2 ν := (memLp_two_iff_integrable_sq (vm j).aestronglyMeasurable).2 (iV j)
    have iT : MemLp T 2 ν :=
      compactContinuous_memLp (μ := ν) (generatorTest b V φ (hV.of_le (by norm_num)) (hφ.of_le (by norm_num)) hcφ)
    have iUT : Integrable (fun y => u i y*T y) ν := (iU₂ i).integrable_mul iT
    have iVT : Integrable (fun y => v i y*T y) ν := (iV₂ i).integrable_mul iT
    have iAφ (j : J) : MemLp (A i j*φ) 2 ν :=
      ((hA i j).continuous.mul hφ.continuous).memLp_of_hasCompactSupport hcφ.mul_left
    have iUφ : Integrable (fun y => U y*φ y) ν := by
      unfold U
      simp only [neg_mul,Finset.sum_mul]
      refine (integrable_finset_sum _ (fun j _ => ?_)).neg
      convert (iU₂ j).integrable_mul (iAφ j) using 1
      funext y
      change A i j y*u j y*φ y=u j y*(A i j y*φ y)
      ring
    have iVφ : Integrable (fun y => W y*φ y) ν := by
      unfold W
      simp only [neg_mul,Finset.sum_mul]
      refine (integrable_finset_sum _ (fun j _ => ?_)).neg
      convert (iV₂ j).integrable_mul (iAφ j) using 1
      funext y
      change A i j y*v j y*φ y=v j y*(A i j y*φ y)
      ring
    have L : (fun y => w i y*T y) = fun y => u i y*T y-v i y*T y := by
      funext y
      exact sub_mul _ _ _
    have R : (fun y => (-(∑ j, A i j y*w j y))*φ y) = fun y => U y*φ y-W y*φ y := by
      funext y
      simp only [U,W,w,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
      ring
    change (∫ y, w i y*T y ∂ν) = _
    rw [L,R,integral_sub iUT iVT,integral_sub iUφ iVφ]
    rw [hU i φ hφ hcφ,hVt i φ hφ hcφ]
    ring
  have H := gibbsWitten_distributional_homogeneous_zero μ b V hV A hA κ hκ hPos w wm iW hDist
  intro i
  filter_upwards [H i] with x hx
  exact sub_eq_zero.mp hx
#print axioms gibbsWitten_distributional_same_source
end SignedTFIM
