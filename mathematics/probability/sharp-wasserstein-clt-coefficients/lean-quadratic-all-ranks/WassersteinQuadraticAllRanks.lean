import WassersteinQuadraticCoefficient
import WassersteinHermiteLiteralDraft
open MeasureTheory
namespace WassersteinHermite
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def originalQuadraticAdmissible (K : CubicTensor E) (b : OrthonormalBasis ι ℝ E) (U : E → E) :=
  MemLp U 2 (standardGaussianMeasure E) ∧ K.HasGaussianSource b U

lemma gaussian_quadratic_minimizer (K : CubicTensor E) (b : OrthonormalBasis ι ℝ E) :
    let V := K.hermiteField (K.traceIn b)
    originalQuadraticAdmissible K b V ∧
    ∀ U, originalQuadraticAdmissible K b U →
      (∫ x, ‖V x‖^2 ∂standardGaussianMeasure E) ≤ (∫ x, ‖U x‖^2 ∂standardGaussianMeasure E) := by
  have h := (K.standard_gaussian_original_optimal_iff 2 le_rfl b).mpr (Or.inl rfl)
  have hm (U : E → E) : MemLp U 2 (standardGaussianMeasure E) ↔
      AEStronglyMeasurable U (standardGaussianMeasure E) ∧
      Integrable (fun x => ‖U x‖^2) (standardGaussianMeasure E) := by
    simpa only [ENNReal.ofReal_ofNat, Real.rpow_two] using
      (memLp_real_exponent 2 (by norm_num) U (standardGaussianMeasure E))
  refine ⟨⟨(hm _).mpr ⟨h.1,?_⟩,h.2.2.1⟩,?_⟩
  · simpa only [Real.rpow_two] using h.2.1
  · intro U hU
    have hUp := (hm _).mp hU.1
    have hUn := h.2.2.2 U hUp.1 (by simpa only [Real.rpow_two] using hUp.2) hU.2
    have hp := (lpCost_mono_iff 2 (by norm_num) (standardGaussianMeasure E)
      (K.hermiteField (K.traceIn b)) U).mp hUn
    simpa only [momentAction,Real.rpow_two] using hp

variable {S : Submodule ℝ E} (Λ : AddSubgroup S)
  [MeasurableSpace S] [BorelSpace S] [BorelSpace (S ⧸ Λ)]
  [Countable Λ] [Countable Λ.op] [T2Space (S ⧸ Λ)] [SecondCountableTopology (S ⧸ Λ)]
  [PolishSpace S]
variable {j : Type*} [Fintype j]

theorem original_all_rank_quadratic_minimum (K : CubicTensor E) (b : OrthonormalBasis ι ℝ E)
    (hk : GaussianRawMoments b) (B : Module.Basis j ℝ S)
    (hb : Λ=(Submodule.span ℤ (Set.range B)).toAddSubgroup) (hclosed : IsClosed (Λ : Set S))
    (ν : Measure S) [ν.IsAddHaarMeasure] [ν.IsNegInvariant] (hn : ν≠0) :
    IsLeast {r : ℝ | ∃ U : E → E, originalQuadraticAdmissible K b U ∧
      (∫ x, WQuad.Ψ₂ Λ ν (U x) ∂standardGaussianMeasure E)=r}
      (cubicHS₂ K b / 18 +(ν.real (WQuad.voronoi Λ))⁻¹*(∫ z in WQuad.voronoi Λ, ‖z‖^2 ∂ν)) := by
  letI := standardGaussianMeasure_probability (E:=E)
  let C := (ν.real (WQuad.voronoi Λ))⁻¹*(∫ z in WQuad.voronoi Λ, ‖z‖^2 ∂ν)
  let μ := standardGaussianMeasure E
  let V := K.hermiteField (K.traceIn b)
  have hmin := gaussian_quadratic_minimizer K b
  have hE : (∫ x, ‖V x‖^2 ∂μ)=cubicHS₂ K b /18 := original_hermite_quadratic_energy K b hk
  have hoff (U : E → E) (hU : originalQuadraticAdmissible K b U) :
      (∫ x,WQuad.Ψ₂ Λ ν (U x) ∂μ)=(∫ x, ‖U x‖^2 ∂μ)+C := by
    have hInt : Integrable (fun x => ‖U x‖^2) μ := by
      have hm : MemLp U (ENNReal.ofReal (2:ℝ)) μ := by simpa using hU.1
      simpa only [Real.rpow_two] using ((memLp_real_exponent 2 (by norm_num) U μ).mp hm).2
    have heq (x : E) : WQuad.Ψ₂ Λ ν (U x)=‖U x‖^2+C :=
      WQuad.actual_rank_quadratic_cell Λ B hb hclosed ν hn _
    simp_rw [heq]
    rw [integral_add hInt (integrable_const C)]
    simp
  refine ⟨⟨V,hmin.1,?_⟩,?_⟩
  · rw [hoff V hmin.1,hE]
  · rintro r ⟨U, hU, rfl⟩
    rw [hoff U hU,←hE]
    exact add_le_add_right (hmin.2 U hU) _
end
end WassersteinHermite
