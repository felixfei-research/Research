import LyonsDevAlgebra
import Mathlib.MeasureTheory.Measure.FiniteMeasureExt

noncomputable section
namespace LyonsTransport
open Complex Matrix MeasureTheory Set Metric
open scoped BigOperators
variable {d : ℕ}
local notation "State" => SignatureState d
local notation "Funcs" => State → ℂ

abbrev Disk := closedBall (0:ℂ) 1
instance : PolishSpace (↥Disk) := isClosed_closedBall.polishSpace
abbrev DetectorSpace (d : ℕ) := (List (Fin d)×ℕ)→ ↥Disk

theorem realScale_skew {k : ℕ} (B : Fin d→Mat k) (hB : ∀ i,(B i)ᴴ= -B i)
    (x : ℝ) (i : Fin d) : ((x:ℂ) • B i)ᴴ = -((x:ℂ) • B i) := by
  simp [hB]

def boundedDetectors (q : State) (p : List (Fin d)×ℕ) : ↥Disk :=
  ⟨detectors q.val p,by
    change dist (detectors q.val p) 0 ≤ 1
    rw [dist_zero_right]
    unfold detectors
    rw [← matrixDev_scale]
    exact matrixDev_unit_bound _
      (realScale_skew _ (letterPath_skew _) _) q _ _⟩

theorem measurable_boundedDetectors : Measurable (boundedDetectors (d:=d)) := by
  apply measurable_pi_lambda
  intro p
  exact (measurable_pi_apply p |>.comp measurable_detectors).subtype_mk

def diskCoord (p : List (Fin d)×ℕ) : BoundedContinuousFunction (DetectorSpace d) ℂ :=
  ⟨⟨fun x => (x p).val, continuous_subtype_val.comp (continuous_apply p)⟩, by
    refine ⟨2,fun x y => ?_⟩
    have hx : ‖(x p).val‖≤1 := by
      rw [← dist_zero_right]
      exact mem_closedBall.mp (x p).property
    have hy : ‖(y p).val‖≤1 := by
      rw [← dist_zero_right]
      exact mem_closedBall.mp (y p).property
    change dist (x p).val (y p).val≤2
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith)⟩

def diskPullback : (BoundedContinuousFunction (DetectorSpace d) ℂ) →⋆ₐ[ℂ] Funcs :=
  { toFun := fun f q => f (boundedDetectors q)
    map_zero' := rfl
    map_one' := rfl
    map_add' := fun _ _ => rfl
    map_mul' := fun _ _ => rfl
    commutes' := fun _ => rfl
    map_star' := fun _ => rfl }

theorem diskCoord_development (p : List (Fin d)×ℕ) :
    diskPullback (diskCoord p) ∈ developmentGenerators d := by
  refine ⟨p.1.length,(fun i => detectorTime p.2 • letterPath p.1 i),0,Fin.last _,
    realScale_skew _ (letterPath_skew _) _,?_⟩
  funext q
  change detectors q.val p=_
  unfold detectors
  rw [matrixDev_scale]

theorem signature_law_determined_by_developments (μ ν : Measure State)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hyp : ∀ f ∈ developmentGenerators d, (∫ q, f q ∂μ) = ∫ q, f q ∂ν) : μ=ν := by
  let f := boundedDetectors (d:=d)
  let A : StarSubalgebra ℂ (BoundedContinuousFunction (DetectorSpace d) ℂ) := (devAlgebra d).comap diskPullback
  let P := Measure.map f μ
  let P' := Measure.map f ν
  haveI : IsFiniteMeasure P := Measure.isFiniteMeasure_map μ f
  haveI : IsFiniteMeasure P' := Measure.isFiniteMeasure_map ν f
  have hsep : (A.map (BoundedContinuousFunction.toContinuousMapStarₐ ℂ)).SeparatesPoints := by
    intro x y hxy
    have H : ∃ p : List (Fin d)×ℕ, (x p).val ≠ (y p).val := by
      by_contra! h
      exact hxy (funext (fun p => Subtype.ext (h p)))
    obtain ⟨p,hp⟩ := H
    refine ⟨BoundedContinuousFunction.toContinuousMapStarₐ ℂ (diskCoord p),?_,hp⟩
    refine ⟨BoundedContinuousFunction.toContinuousMapStarₐ ℂ (diskCoord p), ?_,rfl⟩
    change BoundedContinuousFunction.toContinuousMapStarₐ ℂ (diskCoord p) ∈ A.map _
    apply StarSubalgebra.mem_map.mpr
    refine ⟨diskCoord p,?_,rfl⟩
    exact Submodule.subset_span (diskCoord_development p)
  have hP : P=P' := by
    apply ext_of_forall_mem_subalgebra_integral_eq_of_polish hsep
    intro g hg
    have HG := (expectation_agrees_on_devAlgebra hyp _ (show diskPullback g∈devAlgebra d from hg)).2.2
    rw [integral_map measurable_boundedDetectors.aemeasurable g.continuous.measurable.aestronglyMeasurable,
      integral_map measurable_boundedDetectors.aemeasurable g.continuous.measurable.aestronglyMeasurable]
    exact HG
  apply law_eq_of_detector_law_eq
  have hval : Measurable (fun x : DetectorSpace d => fun p => (x p).val) :=
    measurable_pi_lambda _ fun p => measurable_subtype_coe.comp (measurable_pi_apply p)
  have hadd (m : Measure State) : Measure.map (fun q : State => detectors q.val) m =
      Measure.map (fun x : DetectorSpace d => fun p => (x p).val) (Measure.map f m) := by
    rw [Measure.map_map hval measurable_boundedDetectors]
    rfl
  rw [hadd μ,hadd ν]
  change Measure.map _ P = Measure.map _ P'
  rw [hP]

theorem published_reference_analytic_law_determination (μ ν : Measure State)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ w, Integrable (fun q : State => q.val w) μ)
    (hν : ∀ w, Integrable (fun q : State => q.val w) ν)
    (hm : ∀ w, (∫ q : State, q.val w ∂μ) = ∫ q : State, q.val w ∂ν)
    (hstrip : ∀ (k : ℕ) (B : Fin d→Mat k), (∀ i,(B i)ᴴ= -B i) →
      ∃ (D : Set ℂ) (F : Fin (k+1) → Fin (k+1) → ℂ → L2 State μ),
        IsOpen D ∧ IsPreconnected D ∧ (0:ℂ)∈D ∧ (1:ℂ)∈D ∧
        (∀ a b, AnalyticOnNhd ℂ (F a b) D) ∧
        (∀ a b z, z∈D → (fun q => F a b z q) =ᵐ[μ] fun q => matrixDev B a b q.val z)) :
    μ=ν := by
  apply signature_law_determined_by_developments μ ν
  rintro f ⟨k,B,a,b,hB,rfl⟩
  obtain ⟨D,F,ho,hc,h0,h1,hF,hrep⟩ := hstrip k B hB
  have H := published_arbitrary_competitor_transform B Subtype.val Subtype.val hμ hν
    (Filter.Eventually.of_forall fun q : State => q.property.2)
    (Filter.Eventually.of_forall fun q : State => q.property.2)
    (Filter.Eventually.of_forall fun q : State => q.property.1)
    (Filter.Eventually.of_forall fun q : State => q.property.1)
    hm D ho hc h0 F hF hrep 1 h1
  exact congrArg (fun M : Mat k => M a b) H

#print axioms signature_law_determined_by_developments
#print axioms published_reference_analytic_law_determination
end LyonsTransport
