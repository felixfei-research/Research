import LuRowlettActualNearConvergence

open MeasureTheory Filter Set Real Metric
open scoped Topology ENNReal
namespace LuRowlettLogPotential
noncomputable section

def scaleNear (r:ℝ) (ζ:ℂ) := ζ/(r:ℂ)
def nearBall (r:ℝ) := closedBall (0:ℂ) (4*r)
def nearMap (r:ℝ) (μ:Measure ℂ) := Measure.map (scaleNear r) (μ.restrict (nearBall r))

theorem scaleNearMeasurable (r:ℝ) : Measurable (scaleNear r) := by unfold scaleNear; fun_prop
instance nearMapFinite (r:ℝ) (μ:Measure ℂ) [IsFiniteMeasure μ] : IsFiniteMeasure (nearMap r μ) :=
  Measure.isFiniteMeasure_map _ _

theorem nearMapSingular (r:ℝ) (hr:0<r) {μ ν:Measure ℂ} (h:μ ⟂ₘ ν) :
    nearMap r μ ⟂ₘ nearMap r ν := by
  obtain ⟨s,hs,hμ,hν⟩:=h
  let t: Set ℂ := (fun z:ℂ=>(r:ℂ)*z) ⁻¹' s
  have ht:MeasurableSet t:=hs.preimage (by fun_prop)
  have hrC:(r:ℂ)≠0:=by exact_mod_cast hr.ne'
  have hp:scaleNear r ⁻¹' t=s:=by
    ext x; change (r:ℂ)*(x/(r:ℂ))∈s ↔ x∈s
    have he:(r:ℂ)*(x/(r:ℂ))=x:=by field_simp
    rw [he]
  refine ⟨t,ht,?_,?_⟩
  · rw [nearMap,Measure.map_apply (scaleNearMeasurable r) ht,hp]
    exact le_antisymm ((Measure.restrict_le_self (μ:=μ)) _ |>.trans_eq hμ) (zero_le _) -- check
  · rw [nearMap,Measure.map_apply (scaleNearMeasurable r) ht.compl,preimage_compl,hp]
    exact le_antisymm ((Measure.restrict_le_self (μ:=ν)) _ |>.trans_eq hν) (zero_le _)

def nearJordan (r:ℝ) (hr:0<r) (μ:SignedMeasure ℂ) : JordanDecomposition ℂ :=
  ⟨nearMap r μ.toJordanDecomposition.posPart,nearMap r μ.toJordanDecomposition.negPart,
    nearMapSingular r hr μ.toJordanDecomposition.mutuallySingular⟩

def nearSigned (r:ℝ) (hr:0<r) (μ:SignedMeasure ℂ) := (nearJordan r hr μ).toSignedMeasure

theorem nearSignedTV (r:ℝ) (hr:0<r) (μ:SignedMeasure ℂ) :
    (nearSigned r hr μ).totalVariation = nearMap r μ.toJordanDecomposition.posPart+nearMap r μ.toJordanDecomposition.negPart := by
  unfold nearSigned SignedMeasure.totalVariation
  rw [SignedMeasure.toJordanDecomposition_eq rfl]
  rfl

theorem nearMapSupport (r:ℝ) (hr:0<r) (μ:Measure ℂ) :
    ∀ᵐ x∂nearMap r μ,x∈etaBall := by
  have hc:MeasurableSet etaBall:=isClosed_closedBall.measurableSet
  rw [ae_iff]
  change nearMap r μ etaBallᶜ=0
  rw [nearMap,Measure.map_apply (scaleNearMeasurable r) hc.compl,Measure.restrict_apply (hc.compl.preimage (scaleNearMeasurable r))]
  have he:scaleNear r ⁻¹' etaBallᶜ ∩ nearBall r=∅:=by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hnorm:‖x‖≤4*r:=by simpa [nearBall,mem_closedBall,dist_eq_norm] using hx.2
    have hscale:scaleNear r x∈etaBall:=by
      simp only [scaleNear,etaBall,mem_closedBall,dist_eq_norm,sub_zero,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
      exact (div_le_iff₀ hr).2 (by simpa [mul_comm] using hnorm)
    exact hx.1 hscale
  rw [he,measure_empty]

theorem nearSignedSupport (r:ℝ) (hr:0<r) (μ:SignedMeasure ℂ) :
    ∀ᵐ x∂(nearSigned r hr μ).totalVariation,x∈etaBall := by
  rw [nearSignedTV r hr μ,ae_add_measure_iff]
  exact ⟨nearMapSupport r hr _,nearMapSupport r hr _⟩

theorem nearSignedMass (r:ℝ) (hr:0<r) (μ:SignedMeasure ℂ) :
    variationMass (nearSigned r hr μ) = μ.totalVariation.real (nearBall r) := by
  unfold variationMass
  rw [nearSignedTV r hr μ]
  simp only [Measure.real,Measure.add_apply]
  rw [nearMap,nearMap,Measure.map_apply (scaleNearMeasurable r) MeasurableSet.univ,
    Measure.map_apply (scaleNearMeasurable r) MeasurableSet.univ]
  simp [Measure.restrict_apply,SignedMeasure.totalVariation]

#print axioms nearSignedSupport
#print axioms nearSignedMass
end
end LuRowlettLogPotential
