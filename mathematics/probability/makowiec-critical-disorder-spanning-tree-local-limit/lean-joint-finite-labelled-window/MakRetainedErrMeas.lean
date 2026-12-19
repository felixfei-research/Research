import MakMeasuredWindows
open Set Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace MakWindow
open WiredTransfer
variable {Ω V E : Type*} [MeasurableSpace Ω] [DecidableEq V] [DecidableEq E]
    [Countable V] [Countable E]

theorem retained_incident_loss_meas (N : Ω→Network V E) (P : Ω→E→Prop) (o : Ω→V)
    (ho : ∀ i,MeasurableSet {ω | o ω=i})
    (hP : ∀ e,MeasurableSet {ω | P ω e})
    (hH : ∀ e i,MeasurableSet {ω | (N ω).head e=i})
    (hT : ∀ e i,MeasurableSet {ω | (N ω).tail e=i})
    (hC : ∀ e,Measurable (fun ω => (N ω).conductance e))
    {ε : ℝ} (hε : 0<ε) :
    Measurable (fun ω => actualIncidentRetainedLoss (N ω) (P ω) ε (o ω)) := by
  classical
  have hEq (f : Ω→V) (hf : ∀ i,MeasurableSet {ω | f ω=i}) :
      MeasurableSet {ω | o ω=f ω} := by
    have h : {ω | o ω=f ω} = ⋃ i : V, {ω | f ω=i} ∩ {ω | o ω=i} := by
      ext ω
      simp only [mem_setOf_eq,mem_iUnion,mem_inter_iff]
      exact ⟨fun h => ⟨_,rfl,h⟩,fun ⟨i,h,k⟩ => k.trans h.symm⟩
    rw [h]
    exact MeasurableSet.iUnion fun i => (hf i).inter (ho i)
  have hShare (e : E) : Measurable (fun ω => endpointShare ((N ω).head e) ((N ω).tail e) (o ω)) := by
    unfold endpointShare
    exact (Measurable.ite (hEq _ (hH e)) measurable_const measurable_const).add
      (Measurable.ite (hEq _ (hT e)) measurable_const measurable_const)
  let f (ω : Ω) (e : E) : ℝ≥0∞ := endpointShare ((N ω).head e) ((N ω).tail e) (o ω) *
    ENNReal.ofReal (⟪incidence (N ω) e,vertexResolvent (subNetwork (N ω) (P ω)) ε (incidence (N ω) e)⟫_ℝ -
      ⟪incidence (N ω) e,vertexResolvent (N ω) ε (incidence (N ω) e)⟫_ℝ)
  have hf (e : E) : Measurable (fun ω => f ω e) :=
    (hShare e).mul (ENNReal.measurable_ofReal.comp
      ((masked_incidence_pair_measurable N P hP hH hT hC hε e e).sub
        (full_incidence_pair_measurable N hH hT hC hε e e)))
  have hSum (ω) : actualIncidentRetainedLoss (N ω) (P ω) ε (o ω) =
      ∑' e, if P ω e then f ω e else 0 := by
    exact tsum_subtype {e : E | P ω e} (f ω)
  simp_rw [hSum]
  exact Measurable.ennreal_tsum fun e => Measurable.ite (hP e) (hf e) measurable_const

end MakWindow
