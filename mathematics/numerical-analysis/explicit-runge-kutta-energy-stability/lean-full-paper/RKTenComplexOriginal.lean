import RKTenPointwiseStability
import RKClassicalSmoothSemantics
open Filter Set Metric
open scoped Topology BigOperators InnerProductSpace
namespace RKFullPaper
open RKUniform
noncomputable section

theorem ten_complex_uniform_energy {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (t h L : ℝ) (u : H) (f : ℝ→H→H) (hh : 0≤h) (hL : 0≤L) (hcfl : h*L≤1/2048)
    (hSem : ∀ t x, (⟪x,f t x⟫_ℂ).re≤0) (hLip : ∀ t x y, ‖f t x-f t y‖≤L*‖x-y‖) :
    letI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
    ‖step tenTableau t h u f‖≤‖u‖ := by
  letI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  rw [ten_step_eq]
  exact RK10.energy_stable_complex t h L u f hh hL hcfl hSem hLip

theorem ten_complex_local_order (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (f : ℝ×H→H) (y : ℝ→H) (t : ℝ) :
    letI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
    ContDiffAt ℝ 5 f (t,y t) → (∀ᶠ s in 𝓝 t, HasDerivAt y (f (s,y s)) s) →
    ∃ C δ : ℝ, 0<C ∧ 0<δ ∧ ∀ h : ℝ, 0<h → h<δ →
      ‖step tenTableau t h (y t) (fun s x=>f (s,x))-y (t+h)‖≤C*h^5 := by
  letI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  intro hf hy
  exact ten_order_four H f y t hf hy

theorem ten_complex_pointwise (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (f : ℝ→H→H) (t : ℝ) (u : H) (hSem : ∀ t x, (⟪x,f t x⟫_ℂ).re≤0) :
    letI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
    ContDiffAt ℝ 1 (Function.uncurry f) (t,u) → ∃ δ : ℝ, 0<δ ∧ ∀ h, 0<h → h≤δ → ‖step tenTableau t h u f‖≤‖u‖ := by
  letI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  intro hf
  exact ten_pointwise_nonautonomous t u f hf hSem

end
end RKFullPaper
#print axioms RKFullPaper.ten_complex_local_order
#print axioms RKFullPaper.ten_complex_pointwise
#print axioms RKFullPaper.ten_complex_uniform_energy
