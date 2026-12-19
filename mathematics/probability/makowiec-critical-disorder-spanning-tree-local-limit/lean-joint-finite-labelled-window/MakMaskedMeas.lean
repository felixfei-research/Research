import MakResolventMeasurable
import MakCutNetworks
import MakKernelCompare
open Set Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace MakWindow
open WiredTransfer
variable {Ω V E : Type*} [MeasurableSpace Ω] [DecidableEq V] [DecidableEq E]

theorem masked_quadratic_measurable [Countable V] [Countable E]
    (N : Ω→Network V E) (P : Ω→E→Prop)
    (hP : ∀e, MeasurableSet {ω | P ω e})
    (hH : ∀ e i,MeasurableSet {ω | (N ω).head e=i})
    (hT : ∀ e i,MeasurableSet {ω | (N ω).tail e=i})
    (hC : ∀ e,Measurable (fun ω => (N ω).conductance e))
    {ε : ℝ} (hε : 0<ε) (x : L2 V) :
    Measurable (fun ω => ⟪x,vertexResolvent (subNetwork (N ω) (P ω)) ε x⟫_ℝ) := by
  classical
  let uu (a : RationalTest V) : L2 V := ∑ i : {j // j∈a.1}, (a.2 i:ℝ) • vertexDelta i.val
  let A ω := subNetwork (N ω) (P ω)
  have aux (a : RationalTest V) : Measurable (fun ω => objective ε x (graphFromRat (A ω) a)) := by
    have hu (ω) : (graphFromRat (A ω) a).1=uu a := by simp [graphFromRat,graphFromReal,uu,Prod.fst_sum]
    have hg (ω) (e : {e // P ω e}) :
        (graphFromRat (A ω) a).2 e = edgeGrad (N ω) (uu a) e.val := by
      have h := (graphFromReal_in_graph (A ω) a.1 (fun i => (a.2 i:ℝ))) e
      change (graphFromRat (A ω) a).2 e = edgeGrad (A ω) (graphFromRat (A ω) a).1 e at h
      rw [hu] at h
      exact h
    have hgMeas (e : E) : Measurable (fun ω => edgeGrad (N ω) (uu a) e) := by
      unfold edgeGrad
      exact (Real.continuous_sqrt.measurable.comp (hC e)).mul
        ((measurable_countable_eval (fun ω => (N ω).head e) (uu a) (hH e)).sub
          (measurable_countable_eval (fun ω => (N ω).tail e) (uu a) (hT e)))
    let g (ω : Ω) (e : E) : ℝ≥0∞ := if P ω e then ENNReal.ofReal ((edgeGrad (N ω) (uu a) e)^2) else 0
    have ht (ω) : ‖(graphFromRat (A ω) a).2‖^2 = (∑' e, g ω e).toReal := by
      rw [ℓ2_norm_sq]
      have h := (ENNReal.ofReal_tsum_of_nonneg (fun e => sq_nonneg ((graphFromRat (A ω) a).2 e))
        (ℓ2_summable_sq (graphFromRat (A ω) a).2))
      rw [← ENNReal.toReal_ofReal (tsum_nonneg fun e => sq_nonneg ((graphFromRat (A ω) a).2 e)), h]
      congr 1
      simp_rw [hg]
      exact tsum_subtype {e : E | P ω e} (fun e => ENNReal.ofReal ((edgeGrad (N ω) (uu a) e)^2))
    simp_rw [objective, hu, ht]
    exact measurable_const.sub ((Measurable.ennreal_tsum fun e => show Measurable (fun ω => g ω e) from
      Measurable.ite (hP e) (ENNReal.measurable_ofReal.comp ((hgMeas e).pow_const (2:ℕ))) measurable_const).ennreal_toReal)
  have h : Measurable (fun ω =>
    ⨆ a : RationalTest V, ENNReal.ofReal (objective ε x (graphFromRat (A ω) a))) :=
    Measurable.iSup fun a => ENNReal.measurable_ofReal.comp (aux a)
  have hEq (ω) : (⨆ a : RationalTest V, ENNReal.ofReal (objective ε x (graphFromRat (A ω) a))).toReal =
      ⟪x,vertexResolvent (A ω) ε x⟫_ℝ := by
    rw [← objective_sup_rational (A ω) hε x,ENNReal.toReal_ofReal (objective_nonneg_max _ hε _)]
  simpa only [hEq] using h.ennreal_toReal

theorem vertex_resolvent_polar (N : Network V E) {ε : ℝ} (hε : 0 < ε) (x y : L2 V) :
    ⟪x,vertexResolvent N ε y⟫_ℝ =
      (⟪x+y,vertexResolvent N ε (x+y)⟫_ℝ - ⟪x,vertexResolvent N ε x⟫_ℝ -
        ⟪y,vertexResolvent N ε y⟫_ℝ)/2 := by
  rw [resolvent_add, inner_add_left, inner_add_right, inner_add_right,
    resolvent_symm N hε y x]
  ring

end MakWindow
