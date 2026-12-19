import MakRationalGraphCore
import MakResolventEnergy
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Instances.ENNReal.Lemmas

open Set Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace MakWindow
open WiredTransfer
variable {Ω V E : Type*} [MeasurableSpace Ω] [DecidableEq V] [DecidableEq E]

theorem objective_continuous (ε : ℝ) (x : L2 V) :
    Continuous (objective (E := E) ε x) := by
  unfold objective
  fun_prop

theorem objective_nonneg_max (N : Network V E) {ε : ℝ} (hε : 0<ε) (x : L2 V) :
    0≤⟪x,vertexResolvent N ε x⟫_ℝ := by
  have h := objective_le_vertex_resolvent N hε x (0 : L2 V×L2 E) (graph N).zero_mem
  simpa [objective] using h

theorem objective_sup_rational (N : Network V E) {ε : ℝ} (hε : 0<ε) (x : L2 V) :
    ENNReal.ofReal ⟪x,vertexResolvent N ε x⟫_ℝ =
      ⨆ a : RationalTest V, ENNReal.ofReal (objective ε x (graphFromRat N a)) := by
  let F : L2 V×L2 E → ℝ≥0∞ := fun z => ENNReal.ofReal (objective ε x z)
  let z := (vertexResolvent N ε x,(vertexLifted N ε x).snd)
  have hEq : F z = ENNReal.ofReal ⟪x,vertexResolvent N ε x⟫_ℝ := by
    dsimp [F,z]
    rw [objective_at_vertex_resolvent N hε x]
  rw [← hEq]
  apply le_antisymm
  · let H : Set (L2 V×L2 E) := {v | F v ≤ ⨆ a : RationalTest V, F (graphFromRat N a)}
    have hClosed : IsClosed H := isClosed_le
      (ENNReal.continuous_ofReal.comp (objective_continuous ε x)) continuous_const
    have hSub : range (graphFromRat N) ⊆ H := by
      rintro _ ⟨a,rfl⟩
      exact le_iSup (fun b : RationalTest V => F (graphFromRat N b)) a
    apply closure_minimal hSub hClosed
    rw [rational_graph_core]
    exact vertex_resolvent_in_graph N ε x
  · apply iSup_le
    intro a
    rw [hEq]
    exact ENNReal.ofReal_le_ofReal (objective_le_vertex_resolvent N hε x _
      (graphFromReal_in_graph N a.1 _))

theorem measurable_countable_eval [Countable V] (f : Ω→V) (u : V→ℝ)
    (hf : ∀ v,MeasurableSet {ω | f ω=v}) :
    Measurable (fun ω => u (f ω)) := by
  intro s hs
  have he : (fun ω => u (f ω)) ⁻¹' s = ⋃ v : V, ⋃ _ : u v∈s,{ω | f ω=v} := by
    ext ω
    simp only [mem_preimage,mem_iUnion,mem_setOf_eq]
    exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨_,h,h'⟩ => h'.symm ▸ h⟩
  rw [he]
  exact MeasurableSet.iUnion fun v => MeasurableSet.iUnion fun _ => hf v

theorem rational_value_measurable [Countable V] [Countable E] (N : Ω→Network V E)
    (hH : ∀ e i,MeasurableSet {ω | (N ω).head e=i})
    (hT : ∀ e i,MeasurableSet {ω | (N ω).tail e=i})
    (hC : ∀ e,Measurable (fun ω => (N ω).conductance e))
    (ε : ℝ) (x : L2 V) (a : RationalTest V) :
    Measurable (fun ω => objective ε x (graphFromRat (N ω) a)) := by
  let uu : L2 V := ∑ i : {j // j∈a.1}, (a.2 i:ℝ) • vertexDelta i.val
  have hu (ω) : (graphFromRat (N ω) a).1=uu := by simp [graphFromRat,graphFromReal,uu,Prod.fst_sum]
  have hg (ω e) : (graphFromRat (N ω) a).2 e = edgeGrad (N ω) uu e := by
    have h := (graphFromReal_in_graph (N ω) a.1 (fun i => (a.2 i:ℝ))) e
    change (graphFromRat (N ω) a).2 e = edgeGrad (N ω) (graphFromRat (N ω) a).1 e at h
    simpa only [hu] using h
  have hgMeas (e : E) : Measurable (fun ω => edgeGrad (N ω) uu e) := by
    unfold edgeGrad
    exact (Real.continuous_sqrt.measurable.comp (hC e)).mul
      ((measurable_countable_eval (fun ω => (N ω).head e) uu (hH e)).sub
        (measurable_countable_eval (fun ω => (N ω).tail e) uu (hT e)))
  have ht (ω) : ‖(graphFromRat (N ω) a).2‖^2 =
      (∑' e, ENNReal.ofReal ((edgeGrad (N ω) uu e)^2)).toReal := by
    rw [ℓ2_norm_sq]
    have h := (ENNReal.ofReal_tsum_of_nonneg (fun e => sq_nonneg ((graphFromRat (N ω) a).2 e))
      (ℓ2_summable_sq (graphFromRat (N ω) a).2))
    simp_rw [hg] at h ⊢
    rw [← h,ENNReal.toReal_ofReal (tsum_nonneg fun e => sq_nonneg _)]
  simp_rw [objective,hu,ht]
  exact measurable_const.sub ((Measurable.ennreal_tsum fun e =>
    ENNReal.measurable_ofReal.comp ((hgMeas e).pow_const (2:ℕ))).ennreal_toReal)

theorem resolvent_quadratic_measurable [Countable V] [Countable E]
    (N : Ω→Network V E) (hH : ∀ e i,MeasurableSet {ω | (N ω).head e=i})
    (hT : ∀ e i,MeasurableSet {ω | (N ω).tail e=i})
    (hC : ∀ e,Measurable (fun ω => (N ω).conductance e))
    {ε : ℝ} (hε : 0<ε) (x : L2 V) :
    Measurable (fun ω => ⟪x,vertexResolvent (N ω) ε x⟫_ℝ) := by
  have h : Measurable (fun ω =>
    ⨆ a : RationalTest V, ENNReal.ofReal (objective ε x (graphFromRat (N ω) a))) :=
    Measurable.iSup fun a => ENNReal.measurable_ofReal.comp (rational_value_measurable N hH hT hC ε x a)
  have hEq (ω) : (⨆ a : RationalTest V, ENNReal.ofReal (objective ε x (graphFromRat (N ω) a))).toReal =
      ⟪x,vertexResolvent (N ω) ε x⟫_ℝ := by
    rw [← objective_sup_rational (N ω) hε x,ENNReal.toReal_ofReal (objective_nonneg_max _ hε _)]
  simpa only [hEq] using h.ennreal_toReal

end MakWindow
