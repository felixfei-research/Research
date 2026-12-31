import SemidiskConvexSurfaceFinite
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal ContDiff
namespace SemidiskPhysical

def actualNormalFlux {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty)
    (hconv:Convex ℝ Ω) (u:H10 Ω) (hu:WeakGround u) (p:Point) : ℝ :=
  ((greenBoundaryMeasure ho hb hn hconv u hu).rnDeriv (euclideanBoundaryMeasure Ω) p).toReal

theorem actualNormalFlux_spec {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty)
    (hconv:Convex ℝ Ω) (u:H10 Ω) (hu:WeakGround u) :
    Measurable (actualNormalFlux ho hb hn hconv u hu) ∧
    (∀ p,0≤actualNormalFlux ho hb hn hconv u hu p) ∧
    (∃ B:ℝ,0<B ∧ ∀ᵐ p ∂euclideanBoundaryMeasure Ω,actualNormalFlux ho hb hn hconv u hu p≤B) ∧
    ∀ φ:Point→ℝ,ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ z,actualNormalFlux ho hb hn hconv u hu z*φ z ∂euclideanBoundaryMeasure Ω)=
      ∫ z,mass Ω u z*(planarLaplacian φ z+firstLambda Ω*φ z) := by
  let σ:=euclideanBoundaryMeasure Ω
  let μ:=greenBoundaryMeasure ho hb hn hconv u hu
  letI : IsFiniteMeasure σ:=actual_boundary_measure_finite ho hb hn hconv
  obtain ⟨B,hB,hdom⟩:=greenMeasure_euclidean_dom ho hb hn hconv u hu
  have hdom':μ≤ENNReal.ofReal B • σ:=hdom
  have hμσ:μ≪σ:=Measure.absolutelyContinuous_of_le_smul hdom'
  letI : IsFiniteMeasure μ:=⟨(hdom' univ).trans_lt (by rw [Measure.smul_apply,smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top σ _))⟩
  have hD:σ.withDensity (μ.rnDeriv σ)=μ:=Measure.withDensity_rnDeriv_eq μ σ hμσ
  have hbd:μ.rnDeriv σ ≤ᵐ[σ] fun _=>ENNReal.ofReal B := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (μ.measurable_rnDeriv σ)
    intro s hs _
    rw [←withDensity_apply _ hs,hD,lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter]
    simpa only [Measure.smul_apply,smul_eq_mul] using hdom' s
  refine ⟨(μ.measurable_rnDeriv σ).ennreal_toReal,fun p=>ENNReal.toReal_nonneg,⟨B,hB,?_⟩,?_⟩
  · filter_upwards [hbd] with p hp
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hp).trans_eq (ENNReal.toReal_ofReal hB.le)
  · intro φ hφ hpc
    change (∫ z,(μ.rnDeriv σ z).toReal*φ z ∂σ)=_
    change (∫ z,(μ.rnDeriv σ z).toReal • φ z ∂σ)=_
    rw [integral_rnDeriv_smul hμσ]
    exact greenBoundaryMeasure_test ho hb hn hconv u hu φ hφ hpc

#print axioms actualNormalFlux_spec
end SemidiskPhysical
