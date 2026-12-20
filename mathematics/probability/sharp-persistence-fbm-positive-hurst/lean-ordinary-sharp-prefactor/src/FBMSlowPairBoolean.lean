import FBMRegressionBaseProduct
import FBMSlowLikelihood
import FBMEndpointLikelihoodGlue

/-!
The two literal slow head coordinates in Bool-indexed form, matching
the actual regression law. Their independent normal law is identified
by measurable rectangles, not by a new limiting approximation.
-/

noncomputable section
set_option maxHeartbeats 900000
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

def boolSlowPairEquiv : (Bool → ℝ) ≃ᵐ (ℝ × ℝ) where
  toFun z := (z true,z false)
  invFun z := fun i ↦ if i then z.1 else z.2
  left_inv z := by funext i; cases i <;> rfl
  right_inv z := by rcases z with ⟨a,b⟩; rfl
  measurable_toFun := (measurable_pi_apply true).prodMk (measurable_pi_apply false)
  measurable_invFun := measurable_pi_iff.mpr fun i ↦ by
    cases i
    · exact measurable_snd
    · exact measurable_fst

theorem independentSlowNormals_as_pair :
    independentSlowNormals.map boolSlowPairEquiv =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  let γ := gaussianReal 0 1
  letI : IsProbabilityMeasure independentSlowNormals := by unfold independentSlowNormals; infer_instance
  letI : IsProbabilityMeasure (independentSlowNormals.map boolSlowPairEquiv) :=
    Measure.isProbabilityMeasure_map boolSlowPairEquiv.measurable.aemeasurable
  apply Measure.ext_prod
  intro A B hA hB
  let Z (i : Bool) := if i then A else B
  have hZ (i : Bool) : MeasurableSet (Z i) := by cases i <;> assumption
  have hPre : boolSlowPairEquiv ⁻¹' (A ×ˢ B) = Set.univ.pi Z := by
    ext x
    change (x true ∈ A ∧ x false ∈ B) ↔ ∀ i ∈ (Set.univ : Set Bool), x i ∈ Z i
    simp only [Set.mem_univ,true_implies]
    constructor
    · intro h i
      cases i
      · exact h.2
      · exact h.1
    · intro h
      exact ⟨h true,h false⟩
  rw [Measure.map_apply boolSlowPairEquiv.measurable (hA.prod hB),hPre,
    independentSlowNormals,Measure.pi_pi,Fintype.prod_bool,Measure.prod_prod] <;> rfl

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem map_input_withDensity (m : Measure X) {F : X → Y} (hF : Measurable F)
    {w : Y → ℝ≥0∞} (hw : Measurable w) :
    (m.withDensity (w ∘ F)).map F = (m.map F).withDensity w := by
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_map hg hF]
  change (∫⁻ x, (g ∘ F) x ∂m.withDensity (w ∘ F)) =
    ∫⁻ y, g y ∂(m.map F).withDensity w
  rw [lintegral_withDensity_eq_lintegral_mul _ (hw.comp hF) (hg.comp hF),
    lintegral_withDensity_eq_lintegral_mul _ hw hg]
  have hWG : Measurable (w*g) := hw.mul hg
  rw [lintegral_map hWG hF] <;> rfl

theorem slowPairBoolAffine_density (a v : Bool → ℝ) (hv : ∀ i, 0 < v i) :
    independentSlowNormals.map (fun z i ↦ a i + Real.sqrt (v i)*z i) =
      independentSlowNormals.withDensity (fun z ↦ ENNReal.ofReal
        (slowPairLikelihood (a true) (a false) (v true) (v false) (boolSlowPairEquiv z))) := by
  let e := boolSlowPairEquiv
  let F (z : Bool → ℝ) (i : Bool) := a i+Real.sqrt (v i)*z i
  let V (z : ℝ × ℝ) := (a true+Real.sqrt (v true)*z.1,a false+Real.sqrt (v false)*z.2)
  let q (z : ℝ × ℝ) := ENNReal.ofReal (slowPairLikelihood (a true) (a false) (v true) (v false) z)
  have hmF : Measurable F := measurable_pi_iff.mpr fun i ↦ ((measurable_pi_apply i).const_mul _).const_add _
  have hmV : Measurable V :=
    ((measurable_fst.const_mul _).const_add _).prodMk ((measurable_snd.const_mul _).const_add _)
  have hq : Measurable q :=
    (((measurable_shiftedNormalLikelihood (v true)).comp (measurable_const.prodMk measurable_fst)).mul
      ((measurable_shiftedNormalLikelihood (v false)).comp (measurable_const.prodMk measurable_snd))).ennreal_ofReal
  have hComp : e ∘ F = V ∘ e := rfl
  have hA : (independentSlowNormals.map F).map e = (independentSlowNormals.map e).withDensity q := by
    rw [Measure.map_map e.measurable hmF,hComp,← Measure.map_map hmV e.measurable,
      independentSlowNormals_as_pair]
    exact slowPairAffine_density (a true) (a false) (hv true) (hv false)
  have hB := map_input_withDensity independentSlowNormals e.measurable hq
  have hSame : (independentSlowNormals.map F).map e =
      (independentSlowNormals.withDensity (q ∘ e)).map e := hA.trans hB.symm
  change independentSlowNormals.map F = independentSlowNormals.withDensity (q ∘ e)
  exact MeasurableEquiv.map_measurableEquiv_injective e hSame

theorem slowPairBoolLikelihood_sq_integrable (a v : Bool → ℝ)
    (hv : ∀ i, 0 < v i) (hv₂ : ∀ i, v i < 2) :
    Integrable (fun z : Bool → ℝ ↦
      (slowPairLikelihood (a true) (a false) (v true) (v false) (boolSlowPairEquiv z))^2)
      independentSlowNormals := by
  have h : Integrable (fun z ↦ (slowPairLikelihood (a true) (a false) (v true) (v false) z)^2)
        (independentSlowNormals.map boolSlowPairEquiv) := by
    rw [independentSlowNormals_as_pair]
    exact slowPairLikelihood_sq_integrable (a true) (a false) (hv true) (hv₂ true) (hv false) (hv₂ false)
  exact h.comp_measurable boolSlowPairEquiv.measurable

theorem integral_slowPairBoolLikelihood_sq (a v : Bool → ℝ)
    (hv : ∀ i, 0 < v i) (hv₂ : ∀ i, v i < 2) :
    (∫ z, (slowPairLikelihood (a true) (a false) (v true) (v false) (boolSlowPairEquiv z))^2
      ∂independentSlowNormals) =
      (slowSquarePrefactor (v true) * Real.exp ((a true)^2/(2-v true))) *
      (slowSquarePrefactor (v false) * Real.exp ((a false)^2/(2-v false))) := by
  have h : Integrable (fun z ↦ (slowPairLikelihood (a true) (a false) (v true) (v false) z)^2)
        (independentSlowNormals.map boolSlowPairEquiv) := by
    rw [independentSlowNormals_as_pair]
    exact slowPairLikelihood_sq_integrable (a true) (a false) (hv true) (hv₂ true) (hv false) (hv₂ false)
  rw [← integral_map boolSlowPairEquiv.measurable.aemeasurable h.aestronglyMeasurable,
    independentSlowNormals_as_pair]
  exact integral_slowPairLikelihood_sq (a true) (a false) (hv true) (hv₂ true) (hv false) (hv₂ false)

#print axioms slowPairBoolAffine_density
#print axioms integral_slowPairBoolLikelihood_sq

end PositiveHurstFBM
