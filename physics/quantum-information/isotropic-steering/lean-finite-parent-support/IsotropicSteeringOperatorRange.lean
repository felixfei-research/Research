import IsotropicSteeringPhysicalTests
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal ContinuousMap ComplexConjugate BigOperators CompactlySupported
noncomputable section
namespace IsotropicBorel
variable {ι Y : Type*} [Fintype ι] [Fintype Y] [Nonempty Y] [DecidableEq Y]
  [TopologicalSpace Y] [T2Space Y] [DiscreteTopology Y] [CompactSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] [StandardBorelSpace Y]

abbrev EntryTestIndex (Y ι : Type*) := Y × (ι × (ι × Bool))
def matrixCoord (A : RayMatrix ι) (i j : ι) (b : Bool) : ℝ :=
  if b then (A i j).im else (A i j).re

theorem continuous_projector_entry (i j : ι) :
    Continuous (fun R : PureRays ι => R.1 i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)

def entryTest (t : EntryTestIndex Y ι) : C(PureRays ι × Y,ℝ) :=
  ⟨fun p=> if p.2=t.1 then matrixCoord p.1.1 t.2.1 t.2.2.1 t.2.2.2 else 0, by
    let f := fun R : PureRays ι => matrixCoord R.1 t.2.1 t.2.2.1 t.2.2.2
    have hf : Continuous f := by
      exact Continuous.if_const _ (Complex.continuous_im.comp (continuous_projector_entry _ _))
        (Complex.continuous_re.comp (continuous_projector_entry _ _))
    let a : Y → ℝ := fun y=>if y=t.1 then 1 else 0
    have ha : Continuous a := continuous_of_discreteTopology
    convert (hf.comp continuous_fst).mul (ha.comp continuous_snd) using 1
    funext p
    by_cases hp : p.2=t.1 <;> simp [f,a,hp]⟩

def matrixTupleCoord (T : Y → RayMatrix ι) (t : EntryTestIndex Y ι) : ℝ :=
  matrixCoord (T t.1) t.2.1 t.2.2.1 t.2.2.2

def testsFromCoefficients (a : EntryTestIndex Y ι → ℝ) (q : Y) (i j : ι) : ℂ :=
  ⟨a (q,i,j,false),a (q,i,j,true)⟩

theorem matrixTuple_pair (a : EntryTestIndex Y ι → ℝ) (T : Y → RayMatrix ι) :
    (∑ t,a t * matrixTupleCoord T t) = ∑ q,rayPair (testsFromCoefficients a q) (T q) := by
  simp only [Fintype.sum_prod_type,rayPair]
  congr 1
  funext q
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [show (Finset.univ : Finset Bool) = {false,true} by decide]
  simp [testsFromCoefficients,matrixTupleCoord,matrixCoord]

theorem matrixTuple_score (a : EntryTestIndex Y ι → ℝ) (p : PureRays ι × Y) :
    scoreSum entryTest a p = rayPair (testsFromCoefficients a p.2) p.1.1 := by
  simp only [scoreSum,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single p.2]
  · simp only [entryTest,ContinuousMap.coe_mk,if_true,rayPair]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [show (Finset.univ : Finset Bool) = {false,true} by decide]
    simp [testsFromCoefficients,matrixCoord]
  · intro q _ hq
    simp [entryTest,Ne.symm hq]
  · simp

theorem entryTest_joint (q : Y) (i j : ι)
    (ρ : Measure (PureRays ι × Y)) [IsProbabilityMeasure ρ] (b : Bool) :
    (∫ p,entryTest (q,i,j,b) p ∂ρ) =
    if b then (∫ p,if p.2=q then p.1.1 i j else 0 ∂ρ).im
         else (∫ p,if p.2=q then p.1.1 i j else 0 ∂ρ).re := by
  let f : PureRays ι × Y → ℂ := fun p=>if p.2=q then p.1.1 i j else 0
  have hf : Continuous f := by
    let b : Y → ℂ := fun y=>if y=q then 1 else 0
    have hb : Continuous b := continuous_of_discreteTopology
    convert ((continuous_projector_entry i j).comp continuous_fst).mul (hb.comp continuous_snd) using 1
    funext p
    by_cases hp : p.2=q <;> simp [f,b,hp]
  have hi : Integrable f ρ := hf.integrable_of_hasCompactSupport isClosed_closure.isCompact
  cases b
  · simp only [Bool.false_eq_true,if_false]
    change _ = RCLike.re (∫ p,f p ∂ρ)
    rw [← integral_re hi]
    exact integral_congr_ae (Eventually.of_forall fun p=>by by_cases hp : p.2=q <;>
      simp [entryTest,matrixCoord,f,hp])
  · simp only [if_true]
    change _ = RCLike.im (∫ p,f p ∂ρ)
    rw [← integral_im hi]
    exact integral_congr_ae (Eventually.of_forall fun p=>by by_cases hp : p.2=q <;>
      simp [entryTest,matrixCoord,f,hp])

theorem operator_moment_joint_iff (μ : Measure (PureRays ι)) [IsProbabilityMeasure μ]
    (T : Y → RayMatrix ι) :
    matrixTupleCoord T∈finiteMomentRange μ entryTest ↔
      ∃ (ρ : Measure (PureRays ι × Y)), ρ∈FixedMarginal μ ∧
        ∀ (q : Y) (i j : ι), T q i j=∫ p,if p.2=q then p.1.1 i j else 0 ∂ρ := by
  constructor
  · rintro ⟨ρ,hρ,h⟩
    letI := hρ.1
    refine ⟨ρ,hρ,fun q i j=> Complex.ext ?_ ?_⟩
    · simpa [entryTest_joint,matrixTupleCoord,matrixCoord] using h (q,i,j,false)
    · simpa [entryTest_joint,matrixTupleCoord,matrixCoord] using h (q,i,j,true)
  · rintro ⟨ρ,hρ,h⟩
    letI := hρ.1
    refine ⟨ρ,hρ,?_⟩
    rintro ⟨q,i,j,b⟩
    rw [entryTest_joint]
    simp [matrixTupleCoord,matrixCoord,h]

theorem kernel_moment_joint (μ : Measure (PureRays ι)) [IsProbabilityMeasure μ]
    (κ : Kernel (PureRays ι) Y) [IsMarkovKernel κ] (q : Y) (i j : ι) :
    (∫ p,if p.2=q then p.1.1 i j else 0 ∂(μ ⊗ₘ κ)) =
    ∫ R, (κ R).real {q} • R.1 i j ∂μ := by
  let f : PureRays ι × Y → ℂ := fun p=>if p.2=q then p.1.1 i j else 0
  have hf : Continuous f := by
    let b : Y → ℂ := fun y=>if y=q then 1 else 0
    have hb : Continuous b := continuous_of_discreteTopology
    convert ((continuous_projector_entry i j).comp continuous_fst).mul (hb.comp continuous_snd) using 1
    funext p
    by_cases hp : p.2=q <;> simp [f,b,hp]
  have hi : Integrable f (μ ⊗ₘ κ) := hf.integrable_of_hasCompactSupport isClosed_closure.isCompact
  change (∫ p,f p ∂(μ ⊗ₘ κ)) = _
  rw [Measure.integral_compProd hi]
  refine integral_congr_ae (Eventually.of_forall fun R=>?_ )
  have he : (fun y=>f (R,y)) = ({q}:Set Y).indicator (fun _=>R.1 i j) := by
    funext y
    by_cases hy : y=q <;> simp [hy,f]
  change (∫ y,f (R,y) ∂κ R) = _
  rw [he,integral_indicator (measurableSet_singleton _),setIntegral_const]

theorem actual_finite_parent_Hermitian_support_iff
    (μ : Measure (PureRays ι)) [IsProbabilityMeasure μ]
    (T : Y → RayMatrix ι) (hT : ∀ q,RayHermitian (T q)) :
    (∃ κ : Kernel (PureRays ι) Y, IsMarkovKernel κ ∧
      ∀ (q : Y) (i j : ι), T q i j = ∫ R,(κ R).real {q} • R.1 i j ∂μ) ↔
    ∀ A : Y → RayMatrix ι, (∀ q,RayHermitian (A q)) →
      (∑ q,rayPair (A q) (T q)) ≤
        ∫ R,finiteOutcomeMax (fun p : PureRays ι × Y=>rayPair (A p.2) p.1.1) R ∂μ := by
  have hrepr :
      (∃ κ : Kernel (PureRays ι) Y, IsMarkovKernel κ ∧
        ∀ (q : Y) (i j : ι), T q i j = ∫ R,(κ R).real {q} • R.1 i j ∂μ) ↔
        matrixTupleCoord T ∈ finiteMomentRange μ entryTest := by
    rw [operator_moment_joint_iff]
    constructor
    · rintro ⟨κ,hκ,h⟩
      letI := hκ
      exact ⟨μ ⊗ₘ κ,⟨inferInstance,Measure.fst_compProd μ κ⟩,fun q i j=>by rw [kernel_moment_joint]; exact h q i j⟩
    · rintro ⟨ρ,hρ,h⟩
      letI := hρ.1
      let κ := condDistrib Prod.snd Prod.fst ρ
      have hκ : μ ⊗ₘ κ = ρ := by
        rw [← hρ.2]
        change (ρ.map Prod.fst) ⊗ₘ condDistrib Prod.snd Prod.fst ρ = ρ
        rw [compProd_map_condDistrib measurable_snd.aemeasurable]
        exact Measure.map_id
      refine ⟨κ,inferInstance,fun q i j=>?_⟩
      rw [← kernel_moment_joint,hκ]
      exact h q i j
  rw [hrepr,finite_parent_support_iff]
  constructor
  · intro h A _
    let a (t : EntryTestIndex Y ι) := matrixTupleCoord A t
    have hA (q : Y) : testsFromCoefficients a q = A q := by
      ext i j
      exact Complex.ext (by rfl) (by rfl)
    have hs : (scoreSum entryTest a : PureRays ι × Y → ℝ) =
        fun p=>rayPair (A p.2) p.1.1 := by
      funext p
      rw [matrixTuple_score,hA]
    simpa only [matrixTuple_pair,hs,hA] using h a
  · intro h a
    let A q := hermitianPart (testsFromCoefficients a q)
    have hs : (scoreSum entryTest a : PureRays ι × Y → ℝ) =
        fun p=>rayPair (A p.2) p.1.1 := by
      funext p
      rw [matrixTuple_score]
      exact (rayPair_hermitianPart _ _ (ray_hermitian p.1)).symm
    have hleft (q : Y) : rayPair (A q) (T q) =
        rayPair (testsFromCoefficients a q) (T q) :=
      rayPair_hermitianPart _ _ (hT q)
    simpa only [matrixTuple_pair,hs,hleft] using h A (fun _=>hermitianPart_hermitian _)

#print axioms actual_finite_parent_Hermitian_support_iff
end IsotropicBorel
