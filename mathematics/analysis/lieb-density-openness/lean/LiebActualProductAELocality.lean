import LiebActualCompactProductHilbertFibre

/-! Transfer slice-wise locality back to the full product measure
even for merely AE measurable norms, via their actual measurable
versions. This avoids applying Fubini to a nonmeasurable predicate. -/
set_option maxHeartbeats 2100000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace
namespace LiebFiniteSpinSewing

theorem actual_ae_product_zero_implication
    {Z X : Type*} [MeasurableSpace Z] [MeasurableSpace X] (μ : Measure Z) (ν : Measure X) [SFinite ν]
    (a b : Z×X→ℝ) (ha : AEMeasurable a (μ.prod ν)) (hb : AEMeasurable b (μ.prod ν))
    (h : ∀ᵐ z ∂μ,∀ᵐ x ∂ν,a (z,x)=0→b (z,x)=0) :
    ∀ᵐ p ∂μ.prod ν,a p=0→b p=0 := by
  let A := ha.mk a
  let B := hb.mk b
  have hMeas : MeasurableSet {p | A p=0→B p=0} := by
    classical
    have he : {p | A p=0→B p=0}={p | A p=0}ᶜ∪{p | B p=0} := by
      ext p
      simp only [mem_setOf_eq,mem_union,mem_compl_iff,imp_iff_not_or]
    rw [he]
    exact (measurableSet_eq_fun ha.measurable_mk measurable_const).compl.union
      (measurableSet_eq_fun hb.measurable_mk measurable_const)
  have hAe : ∀ᵐ z ∂μ,∀ᵐ x ∂ν,A (z,x)=0→B (z,x)=0 := by
    filter_upwards [h,Measure.ae_ae_of_ae_prod ha.ae_eq_mk,Measure.ae_ae_of_ae_prod hb.ae_eq_mk] with z hz hza hzb
    filter_upwards [hz,hza,hzb] with x hx hxa hxb
    simpa [A,B,←hxa,←hxb] using hx
  have h' := (Measure.ae_prod_iff_ae_ae hMeas).mpr hAe
  filter_upwards [h',ha.ae_eq_mk,hb.ae_eq_mk] with p hp hpa hpb
  simpa [A,B,←hpa,←hpb] using hp

#print axioms actual_ae_product_zero_implication
end LiebFiniteSpinSewing

