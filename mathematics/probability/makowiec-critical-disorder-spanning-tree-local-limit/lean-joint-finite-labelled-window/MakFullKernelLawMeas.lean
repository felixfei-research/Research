import MakKernelLawMeas
open Set Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace MakWindow
open WiredTransfer
variable {Ω V E : Type*} [MeasurableSpace Ω] [DecidableEq V] [DecidableEq E]
    [Countable V] [Countable E]
theorem full_bilinear_measurable (N : Ω→Network V E) 
    (hH : ∀ e i,MeasurableSet {ω | (N ω).head e=i})
    (hT : ∀ e i,MeasurableSet {ω | (N ω).tail e=i})
    (hC : ∀ e,Measurable (fun ω => (N ω).conductance e))
    {ε : ℝ} (hε : 0<ε) (x y : L2 V) :
    Measurable (fun ω => ⟪x,vertexResolvent (N ω) ε y⟫_ℝ) := by
  have hQ := resolvent_quadratic_measurable N hH hT hC hε
  simp_rw [fun ω => vertex_resolvent_polar (N ω) hε x y]
  exact (((hQ (x+y)).sub (hQ x)).sub (hQ y)).div_const _

theorem full_incidence_pair_measurable (N : Ω→Network V E) 
    (hH : ∀ e i,MeasurableSet {ω | (N ω).head e=i})
    (hT : ∀ e i,MeasurableSet {ω | (N ω).tail e=i})
    (hC : ∀ e,Measurable (fun ω => (N ω).conductance e))
    {ε : ℝ} (hε : 0<ε) (e f : E) :
    Measurable (fun ω => ⟪incidence (N ω) e,vertexResolvent (N ω) ε (incidence (N ω) f)⟫_ℝ) := by
  let A ω := N ω
  let B ω i j := ⟪vertexDelta i,vertexResolvent (A ω) ε (vertexDelta j)⟫_ℝ
  have hB (i j) : Measurable (fun ω => B ω i j) :=
    full_bilinear_measurable N hH hT hC hε (vertexDelta i) (vertexDelta j)
  have hSel (u v : Ω→V) (hu : ∀ i,MeasurableSet {ω | u ω=i}) (hv : ∀ i,MeasurableSet {ω | v ω=i}) :
      Measurable (fun ω => B ω (u ω) (v ω)) :=
    measurable_chosen_row (fun ω j => B ω (u ω) j) v
      (fun j => measurable_chosen_row (fun ω i => B ω i j) u (fun i => hB i j) hu) hv
  have hm (e : E) := Real.continuous_sqrt.measurable.comp (hC e)
  have h₁ := hSel _ _ (hH e) (hH f)
  have h₂ := hSel _ _ (hH e) (hT f)
  have h₃ := hSel _ _ (hT e) (hH f)
  have h₄ := hSel _ _ (hT e) (hT f)
  have he (ω) : ⟪incidence (N ω) e,vertexResolvent (A ω) ε (incidence (N ω) f)⟫_ℝ =
      Real.sqrt ((N ω).conductance e) * (Real.sqrt ((N ω).conductance f) *
       (B ω ((N ω).head e) ((N ω).head f) - B ω ((N ω).head e) ((N ω).tail f) -
        (B ω ((N ω).tail e) ((N ω).head f) - B ω ((N ω).tail e) ((N ω).tail f)))) := by
    unfold incidence B
    rw [resolvent_smul,real_inner_smul_left,real_inner_smul_right]
    have hsub (u v : L2 V) : vertexResolvent (A ω) ε (u-v) =
        vertexResolvent (A ω) ε u-vertexResolvent (A ω) ε v := by
      rw [sub_eq_add_neg,← neg_one_smul ℝ v,resolvent_add,resolvent_smul,
        neg_one_smul,←sub_eq_add_neg]
    rw [hsub]
    simp only [inner_sub_left,inner_sub_right]
    ring
  change Measurable (fun ω => ⟪incidence (N ω) e,vertexResolvent (A ω) ε (incidence (N ω) f)⟫_ℝ)
  simp_rw [he]
  exact (hm e).mul ((hm f).mul ((h₁.sub h₂).sub (h₃.sub h₄)))

end MakWindow

namespace MakWindow
open WiredTransfer
variable {Ω V E : Type*} [MeasurableSpace Ω] [DecidableEq V] [DecidableEq E]
    [Countable V] [Countable E]

theorem measurable_regularized_entry (N : Ω→Network V E)
    (hH : ∀ e i,MeasurableSet {ω | (N ω).head e=i})
    (hT : ∀ e i,MeasurableSet {ω | (N ω).tail e=i})
    (hC : ∀ e,Measurable (fun ω => (N ω).conductance e))
    {ε : ℝ} (hε : 0<ε) (e f : E) :
    Measurable (fun ω => regularizedKernel (N ω) ε e f) := by
  simp_rw [fun ω => regularized_kernel_is_transfer_current (N ω) hε]
  exact full_incidence_pair_measurable N hH hT hC hε e f

theorem measurable_wired_entry (N : Ω→Network V E)
    (hH : ∀ e i,MeasurableSet {ω | (N ω).head e=i})
    (hT : ∀ e i,MeasurableSet {ω | (N ω).tail e=i})
    (hC : ∀ e,Measurable (fun ω => (N ω).conductance e))
    (e f : E) :
    Measurable (fun ω => wiredKernel (N ω) e f) := by
  refine measurable_of_tendsto_metrizable (fun k => measurable_regularized_entry N hH hT hC (εSeq_pos k) e f) ?_
  apply tendsto_pi_nhds.mpr
  intro ω
  exact ((((vertexEval E e).continuous.continuousAt).tendsto.comp
    (wired_transfer_strong_limit (N ω) (vertexDelta f))).comp εSeq_tendsto)

theorem projection_incident_meas (N : Ω→Network V E) (o : Ω→V)
    (ho : ∀ i,MeasurableSet {ω | o ω=i})
    (hH : ∀ e i,MeasurableSet {ω | (N ω).head e=i})
    (hT : ∀ e i,MeasurableSet {ω | (N ω).tail e=i})
    (hC : ∀ e,Measurable (fun ω => (N ω).conductance e))
    {ε : ℝ} (hε : 0<ε) :
    Measurable (fun ω => incidentProjectionLoss (N ω) ε (o ω)) := by
  classical
  have hEq (f : Ω→V) (hf : ∀ i,MeasurableSet {ω | f ω=i}) :
      MeasurableSet {ω | f ω=o ω} := by
    have h : {ω | f ω=o ω} = ⋃ i : V, {ω | f ω=i} ∩ {ω | o ω=i} := by
      ext ω
      simp only [mem_setOf_eq,mem_iUnion,mem_inter_iff]
      exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨i,h,k⟩ => h.trans k.symm⟩
    rw [h]
    exact MeasurableSet.iUnion fun i => (hf i).inter (ho i)
  unfold incidentProjectionLoss
  exact Measurable.ennreal_tsum fun e =>
    Measurable.ite ((hEq (fun ω => (N ω).head e) (hH e)).union (hEq (fun ω => (N ω).tail e) (hT e)))
      (ENNReal.measurable_ofReal.comp ((measurable_wired_entry N hH hT hC e e).sub
        (measurable_regularized_entry N hH hT hC hε e e))) measurable_const
end MakWindow
