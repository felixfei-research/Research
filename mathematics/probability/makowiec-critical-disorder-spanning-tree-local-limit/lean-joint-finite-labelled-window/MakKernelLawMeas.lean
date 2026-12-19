import MakProjectionNoLoops
open Set Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace MakWindow
open WiredTransfer
variable {Ω V E : Type*} [MeasurableSpace Ω] [DecidableEq V] [DecidableEq E]
    [Countable V] [Countable E]

theorem masked_bilinear_measurable (N : Ω→Network V E) (P : Ω→E→Prop)
    (hP : ∀ e,MeasurableSet {ω | P ω e})
    (hH : ∀ e i,MeasurableSet {ω | (N ω).head e=i})
    (hT : ∀ e i,MeasurableSet {ω | (N ω).tail e=i})
    (hC : ∀ e,Measurable (fun ω => (N ω).conductance e))
    {ε : ℝ} (hε : 0<ε) (x y : L2 V) :
    Measurable (fun ω => ⟪x,vertexResolvent (subNetwork (N ω) (P ω)) ε y⟫_ℝ) := by
  have hQ := masked_quadratic_measurable N P hP hH hT hC hε
  simp_rw [fun ω => vertex_resolvent_polar (subNetwork (N ω) (P ω)) hε x y]
  exact (((hQ (x+y)).sub (hQ x)).sub (hQ y)).div_const _

theorem masked_incidence_pair_measurable (N : Ω→Network V E) (P : Ω→E→Prop)
    (hP : ∀ e,MeasurableSet {ω | P ω e})
    (hH : ∀ e i,MeasurableSet {ω | (N ω).head e=i})
    (hT : ∀ e i,MeasurableSet {ω | (N ω).tail e=i})
    (hC : ∀ e,Measurable (fun ω => (N ω).conductance e))
    {ε : ℝ} (hε : 0<ε) (e f : E) :
    Measurable (fun ω => ⟪incidence (N ω) e,vertexResolvent (subNetwork (N ω) (P ω)) ε (incidence (N ω) f)⟫_ℝ) := by
  let A ω := subNetwork (N ω) (P ω)
  let B ω i j := ⟪vertexDelta i,vertexResolvent (A ω) ε (vertexDelta j)⟫_ℝ
  have hB (i j) : Measurable (fun ω => B ω i j) :=
    masked_bilinear_measurable N P hP hH hT hC hε (vertexDelta i) (vertexDelta j)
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
