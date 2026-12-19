import MZFeedbackLift

open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace MZFeedbackUnrestricted
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Differentiate a path in a closed linear graph along actual positive time increments. -/
theorem right_derivatives_mem_closed_graph
    (A : H →ₗ.[ℂ] H) (hA : A.IsClosed)
    (x y : ℝ → H) {t : ℝ} {u v : H}
    (hx : HasDerivAt x u t) (hy : HasDerivAt y v t)
    (h0 : (x t,y t) ∈ A.graph)
    (hg : ∀ ε>0,(x (t+ε),y (t+ε)) ∈ A.graph) :
    (u,v) ∈ A.graph := by
  have hx' := hx.tendsto_slope_zero_right
  have hy' := hy.tendsto_slope_zero_right
  apply (show IsClosed (A.graph : Set (H×H)) from hA).mem_of_tendsto (hx'.prodMk_nhds hy')
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with ε hε
  exact (A.graph.restrictScalars ℝ).smul_mem ε⁻¹ (A.graph.sub_mem (hg ε hε) h0)

/-- The actual forced mild orbit belongs to the original generated graph whenever
it is differentiable. Existence of its integrated graph is not an input. -/
theorem actual_forced_differentiable_graph
    (A : H →ₗ.[ℂ] H) (hA : A.IsClosed)
    (S : ℝ → H →L[ℂ] H) (hS : MZRawDyson.SemigroupOnPositive S)
    (hgen : MZRawDyson.GeneratedBy A S) (hc : ∀ t≥0,∀ z,‖S t z‖≤‖z‖)
    (g : H) (f y : ℝ → H) (hf : Continuous f) (hy : Continuous y)
    (hm : ∀ t≥0,y t=S t g + MZRawDyson.forcingU S f t)
    {t : ℝ} (ht : 0≤t) {b : H} (hd : HasDerivAt y b t) :
    (y t,b-f t) ∈ A.graph := by
  have hg (s : ℝ) (hs : 0≤s) : (MZRaw.prim y s,y s-g-MZRaw.prim f s) ∈ A.graph := by
    have hT : 0<s+1 := by linarith
    have HH := MZRawDyson.dyson_integrated_graph A hA S hS hgen hT
      (show 0≤(1:ℝ) by norm_num)
      (fun τ hτ z => by simpa using hc τ hτ.1 z) g y (fun s=>-f s)
      ((hf.neg.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
      (fun τ hτ => by
        rw [hm τ hτ.1]
        simp [MZRawDyson.forcingU,intervalIntegral.integral_neg]) s ⟨hs,by linarith⟩
    simpa [MZRaw.prim,intervalIntegral.integral_neg,sub_eq_add_neg] using HH
  exact right_derivatives_mem_closed_graph A hA _ _ (MZRaw.prim_der hy t)
    ((hd.sub_const g).sub (MZRaw.prim_der hf t)) (hg t ht)
    (fun ε hε => hg (t+ε) (add_nonneg ht hε.le))

end MZFeedbackUnrestricted
