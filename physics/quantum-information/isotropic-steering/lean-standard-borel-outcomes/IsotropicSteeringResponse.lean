import IsotropicSteeringBorelModels
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.DotProduct

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory ContinuousMap BigOperators ComplexConjugate
noncomputable section
namespace IsotropicBorel

theorem labelMoment_apply_kernel {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    (μ : Measure X) [IsFiniteMeasure μ] (κ : Kernel X Ω) [IsMarkovKernel κ]
    {w : X → ℝ≥0∞} (hw : Measurable w) {s : Set Ω} (hs : MeasurableSet s) :
    labelMoment w (μ ⊗ₘ κ) s = ∫⁻ x,w x * κ x s ∂μ := by
  unfold labelMoment
  rw [Measure.map_apply measurable_snd hs,withDensity_apply _ (measurable_snd hs),
    ← lintegral_indicator (measurable_snd hs)]
  rw [Measure.lintegral_compProd (by exact (hw.comp measurable_fst).indicator (measurable_snd hs))]
  apply lintegral_congr
  intro x
  have h : (fun y => (Prod.snd ⁻¹' s).indicator (fun p : X × Ω => w p.1) (x,y)) =
      s.indicator (fun _=>w x) := by
    funext y
    by_cases hy : y∈s <;> simp [hy]
  rw [h,lintegral_indicator hs,lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter]

variable {ι : Type*} [Fintype ι]

abbrev StateVector (ι : Type*) [Fintype ι] := EuclideanSpace ℂ ι

def rayProjector (x : StateVector ι) : ι → ι → ℂ :=
  fun i j => x i * conj (x j)

def PureRays (ι : Type*) [Fintype ι] :=
  rayProjector '' Metric.sphere (0 : StateVector ι) 1

instance : MetricSpace (PureRays ι) := inferInstanceAs (MetricSpace {p // p ∈ PureRays ι})
instance : MeasurableSpace (PureRays ι) := inferInstanceAs (MeasurableSpace {p // p ∈ PureRays ι})
instance : BorelSpace (PureRays ι) := inferInstanceAs (BorelSpace {p // p ∈ PureRays ι})

theorem continuous_rayProjector : Continuous (rayProjector (ι:=ι)) := by
  unfold rayProjector
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact ((PiLp.continuous_apply 2 _ i)).mul (Complex.continuous_conj.comp (PiLp.continuous_apply 2 _ j))

instance : CompactSpace (PureRays ι) :=
  isCompact_iff_compactSpace.mp ((isCompact_sphere (0 : StateVector ι) 1).image continuous_rayProjector)

def matrixQuadratic (v : ι → ℂ) (R : ι → ι → ℂ) : ℂ :=
  ∑ i,∑ j,conj (v i) * R i j * v j

theorem matrixQuadratic_ray (v : ι → ℂ) (x : StateVector ι) :
    matrixQuadratic v (rayProjector x) =
      (∑ i,conj (v i)*x i) * conj (∑ i,conj (v i)*x i) := by
  have hbar : conj (∑ i,conj (v i)*x i) = ∑ j, v j * conj (x j) := by
    simp only [map_sum,map_mul,Complex.conj_conj]
  rw [hbar,Finset.sum_mul]
  unfold matrixQuadratic rayProjector
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem matrixQuadratic_ray_nonneg (v : ι → ℂ) (R : PureRays ι) :
    0 ≤ (matrixQuadratic v R.1).re := by
  obtain ⟨x,_,hx⟩ := R.2
  rw [← hx,matrixQuadratic_ray]
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  nlinarith [sq_nonneg (∑ i,conj (v i)*x i).re,
    sq_nonneg (∑ i,conj (v i)*x i).im]

def rayEffect (v : ι → ℂ) : C(PureRays ι, ℝ≥0) :=
  ⟨fun R => Real.toNNReal (matrixQuadratic v R.1).re, by
    apply continuous_real_toNNReal.comp (Complex.continuous_re.comp _)
    unfold matrixQuadratic
    refine continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => ?_
    have hp : Continuous (fun R : PureRays ι => R.1 i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
    exact (continuous_const.mul hp).mul continuous_const⟩

theorem rayEffect_coe (v : ι → ℂ) (R : PureRays ι) :
    (rayEffect v R : ℝ) = (matrixQuadratic v R.1).re :=
  Real.coe_toNNReal _ (matrixQuadratic_ray_nonneg v R)

def traceAndRayEffects (i : Unit ⊕ (ι → ℂ)) : C(PureRays ι,ℝ≥0) :=
  Sum.elim (fun _=>ContinuousMap.const _ 1) rayEffect i

theorem ray_outcome_response {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    (μ : Measure (PureRays ι)) [IsProbabilityMeasure μ]
    (τ : (Unit ⊕ (ι → ℂ)) → Measure Ω) [∀ i, IsFiniteMeasure (τ i)]
    (hfin : ∀ (N : ℕ) (q : Ω → Fin N), Measurable q →
      ∃ κ : Kernel (PureRays ι) (Fin N), IsMarkovKernel κ ∧
        ∀ i,labelMoment (fun x=>(traceAndRayEffects i x : ℝ≥0∞)) (μ ⊗ₘ κ) = (τ i).map q) :
    ∃ (e : Ω → CompactLabel) (_he : MeasurableEmbedding e)
      (ν : Measure (PureRays ι × CompactLabel)), IsProbabilityMeasure ν ∧
        ν.map Prod.fst = μ ∧ ν (Prod.snd ⁻¹' (range e)ᶜ) = 0 ∧
        (∀ i,labelMoment (fun x=>(traceAndRayEffects i x : ℝ≥0∞)) ν = (τ i).map e) ∧
        ∃ κ : Kernel (PureRays ι) Ω, IsMarkovKernel κ ∧
          (∀ A : Set Ω, MeasurableSet A →
            (∫⁻ R, κ R A ∂μ) = τ (Sum.inl ()) A ∧
            ∀ v : ι → ℂ,
              (∫⁻ R, ENNReal.ofReal (matrixQuadratic v R.1).re * κ R A ∂μ) =
                τ (Sum.inr v) A) := by
  obtain ⟨e,he,ν,hν,hm,hs,hνmom,κ,hκ,hKm⟩ :=
    standard_borel_outcome_model μ traceAndRayEffects τ (Sum.inl ()) (fun _=>rfl) hfin
  letI := hκ
  have heq (i : Unit ⊕ (ι → ℂ)) (A : Set Ω) (hA : MeasurableSet A) :
      (∫⁻ R, (traceAndRayEffects i R : ℝ≥0∞) * κ R A ∂μ) = τ i A := by
    have hw : Measurable (fun R=>(traceAndRayEffects i R : ℝ≥0∞)) :=
      ENNReal.continuous_coe.measurable.comp (traceAndRayEffects i).continuous.measurable
    rw [← labelMoment_apply_kernel μ κ hw hA,hKm]
  refine ⟨e,he,ν,hν,hm,hs,hνmom,κ,hκ,fun A hA=>⟨?_,fun v=>?_⟩⟩
  · simpa [traceAndRayEffects] using heq (Sum.inl ()) A hA
  · simpa [traceAndRayEffects,rayEffect,ENNReal.ofReal] using heq (Sum.inr v) A hA

#print axioms ray_outcome_response
end IsotropicBorel
