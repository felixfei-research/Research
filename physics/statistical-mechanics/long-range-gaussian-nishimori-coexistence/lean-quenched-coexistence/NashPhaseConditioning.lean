import NashPhasePositive
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal Topology BigOperators ProbabilityTheory
noncomputable section
namespace NishimoriCoexistence
open NishimoriOrder

def GibbsSigned (β : ℝ) (J : Disorder) (ρ : Measure InfiniteSpin) : Prop :=
  ∀ (A : Finset ℤ) (s : Spin A),
    (ρ.withDensity (fun x=>spinBlockDensity A s (J,x))).map (outsideSpin A)=
      (ρ.withDensity (fun x=>kernelBlockDensity A β s (J,x))).map (outsideSpin A)

def exteriorFill (A : Finset ℤ) (u : Spin (Outside A)) : InfiniteSpin :=
  fun i=>if h : i∉A then u ⟨i,h⟩ else false

lemma exteriorFill_measurable (A : Finset ℤ) : Measurable (exteriorFill A) := by
  apply measurable_pi_lambda
  intro i
  unfold exteriorFill
  split
  · exact measurable_pi_apply _
  · exact measurable_const

lemma restrict_phase_gibbs {β : ℝ} {J : Disorder} {ρ : Measure InfiniteSpin}
    (hG : GibbsSigned β J ρ) {E : Set InfiniteSpin} (hE : MeasurableSet E)
    (hExt : ∀ (A : Finset ℤ) (x y : InfiniteSpin), (∀ i∉A,x i=y i) → (x∈E ↔ y∈E)) :
    GibbsSigned β J (ρ.restrict E) := by
  intro A s
  let B := exteriorFill A ⁻¹' E
  have hmB : MeasurableSet B := exteriorFill_measurable A hE
  have hB : outsideSpin A ⁻¹' B=E := by
    ext x
    have H (i : ℤ) (hi : i∉A) : x i=exteriorFill A (outsideSpin A x) i := by
      simp [exteriorFill,outsideSpin,hi]
    exact (hExt A x _ H).symm
  simp only [← restrict_withDensity hE]
  rw [← hB,← Measure.restrict_map (outsideSpin_measurable A) hmB,
    ← Measure.restrict_map (outsideSpin_measurable A) hmB,hG A s]

lemma gibbs_smul {β : ℝ} {J : Disorder} {ρ : Measure InfiniteSpin} (hG : GibbsSigned β J ρ) (c : ℝ≥0∞) :
    GibbsSigned β J (c • ρ) := by
  intro A s
  simp only [withDensity_smul_measure, Measure.map_smul, hG A s]

def conditionedPhase (ρ : Measure InfiniteSpin) (E : Set InfiniteSpin) : Measure InfiniteSpin :=
  (ρ E)⁻¹ • ρ.restrict E

lemma conditionedPhase_probability (ρ : Measure InfiniteSpin) [IsProbabilityMeasure ρ]
    (E : Set InfiniteSpin) (hE : 0<ρ E) : IsProbabilityMeasure (conditionedPhase ρ E) := by
  constructor
  rw [conditionedPhase,Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul,
    ENNReal.inv_mul_cancel hE.ne' (measure_ne_top _ _)]

lemma conditionedPhase_support (ρ : Measure InfiniteSpin) (E : Set InfiniteSpin)
    (hM : MeasurableSet E) : ∀ᵐ x ∂conditionedPhase ρ E,x∈E := by
  apply ae_iff.mpr
  change conditionedPhase ρ E Eᶜ=0
  rw [conditionedPhase,Measure.smul_apply,Measure.restrict_apply hM.compl]
  change (ρ E)⁻¹ * ρ (Eᶜ∩E)=0
  simp

lemma conditionedPhase_gibbs {β : ℝ} {J : Disorder} {ρ : Measure InfiniteSpin}
    (hG : GibbsSigned β J ρ) {E : Set InfiniteSpin} (hE : MeasurableSet E)
    (hExt : ∀ (A : Finset ℤ) (x y : InfiniteSpin), (∀ i∉A,x i=y i) → (x∈E ↔ y∈E)) :
    GibbsSigned β J (conditionedPhase ρ E) :=
  gibbs_smul (restrict_phase_gibbs hG hE hExt) (ρ E)⁻¹

lemma conditionedPhase_inherits {ρ : Measure InfiniteSpin} {E : Set InfiniteSpin} {p : InfiniteSpin→Prop}
    (hp : ∀ᵐ s ∂ρ,p s) : ∀ᵐ s ∂conditionedPhase ρ E,p s := by
  have H : ∀ᵐ s ∂ρ.restrict E,p s := ae_restrict_of_ae hp
  exact Measure.ae_smul_measure H _

end NishimoriCoexistence
