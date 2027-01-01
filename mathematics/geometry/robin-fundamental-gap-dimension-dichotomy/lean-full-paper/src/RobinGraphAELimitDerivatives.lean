import RobinLocalizedModeDerivatives
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1500000
theorem graph_ae_derivative_convergence (K:ℕ→DiameterAlignedBody) (β:ℕ→ℝ) (hβ:∀ n,0<β n)
    {l r δ:ℝ} (hδ:0<δ) (hlt:l+δ<r-δ)
    (hS:∀ n s,s∈Icc l r→localizedAxial (K n) (β n) (hβ n) s∈Ioo (0:ℝ) 1)
    (a b:ℝ)
    (hR:∀ s∈Icc l r,Tendsto (fun n=>localizedRoof (K n) (β n) (hβ n) s) atTop (𝓝 (a*s+b+1)))
    (hF:∀ s∈Icc l r,Tendsto (fun n=>localizedFloor (K n) (β n) (hβ n) s) atTop (𝓝 (a*s+b))) :
    ∀ᵐ s ∂(volume:Measure ℝ),s∈Ioo (l+δ) (r-δ)→
      (∀ n,DifferentiableAt ℝ (localizedRoof (K n) (β n) (hβ n)) s ∧ DifferentiableAt ℝ (localizedFloor (K n) (β n) (hβ n)) s) ∧
      Tendsto (fun n=>deriv (localizedRoof (K n) (β n) (hβ n)) s) atTop (𝓝 a) ∧
      Tendsto (fun n=>deriv (localizedFloor (K n) (β n) (hβ n)) s) atTop (𝓝 a) := by
  have hD:∀ n,∀ᵐ s ∂(volume:Measure ℝ),s∈Ioo (l+δ) (r-δ)→
      DifferentiableAt ℝ (localizedRoof (K n) (β n) (hβ n)) s ∧ DifferentiableAt ℝ (localizedFloor (K n) (β n) (hβ n)) s:=by
    intro n
    have H:=localized_graph_trim_lip (K n) (hβ n) (show l<r by linarith) hδ (hS n)
    filter_upwards [interval_lip_ae_derivative hlt H.1,interval_lip_ae_derivative hlt H.2] with s hs ht hu
    exact ⟨hs hu,ht hu⟩
  have hDA:=ae_all_iff.2 hD
  filter_upwards [hDA] with s hs hI
  have hD':∀ n,DifferentiableAt ℝ (localizedRoof (K n) (β n) (hβ n)) s ∧ DifferentiableAt ℝ (localizedFloor (K n) (β n) (hβ n)) s:=fun n=>hs n hI
  have hl:l<s:=by linarith [hI.1]
  have hr:s<r:=by linarith [hI.2]
  have hI':s∈Icc l r:=⟨hl.le,hr.le⟩
  have hL:l∈Icc l r:=⟨le_rfl,hl.le.trans hr.le⟩
  have hU:r∈Icc l r:=⟨hl.le.trans hr.le,le_rfl⟩
  have hP:=affine_convex_deriv_limit (fun n=>localizedFloor (K n) (β n) (hβ n)) hl hr
    (Eventually.of_forall fun n=>(localized_graphs_on_interval (K n) (hβ n) (hS n)).2.1)
    (Eventually.of_forall fun n=>(hD' n).2) (hF l hL) (hF s hI') (hF r hU)
  have hRN (x:ℝ) (hx:x∈Icc l r):Tendsto (fun n=> -localizedRoof (K n) (β n) (hβ n) x) atTop (𝓝 ((-a)*x+(-b-1))) :=by
    convert (hR x hx).neg using 1 <;> ring
  have H:=affine_convex_deriv_limit (fun n=> -localizedRoof (K n) (β n) (hβ n)) hl hr
    (Eventually.of_forall fun n=>(localized_graphs_on_interval (K n) (hβ n) (hS n)).1.neg)
    (Eventually.of_forall fun n=>(hD' n).1.neg) (hRN l hL) (hRN s hI') (hRN r hU)
  have H':Tendsto (fun n=>deriv (localizedRoof (K n) (β n) (hβ n)) s) atTop (𝓝 a):=by
    have h:=H.neg
    simpa only [deriv.neg,neg_neg] using h
  exact ⟨hD',H',hP⟩
#print axioms graph_ae_derivative_convergence
end RobinFull
