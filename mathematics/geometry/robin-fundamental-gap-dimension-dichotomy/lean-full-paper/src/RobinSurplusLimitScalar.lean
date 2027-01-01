import RobinSurplusWeightLp
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal
namespace RobinFull
open RobinInterval
set_option maxHeartbeats 1800000
theorem surplus_integral_finite_positive {p:ℕ→ℝ} {p₀ a L:ℝ} (hp:∀ n,0<p n) (hp₀:0<p₀) (hP:Tendsto p atTop (𝓝 p₀))
    (T B:ℕ→Fin 2→Lp ℝ 2 (volume:Measure ℝ)) (g:Lp ℝ 2 volume) {C:ℝ} (hC:0≤C)
    (hT:∀ n i,p n*‖T n i‖^2≤C)
    (hB:∀ i,Tendsto (fun n=>B n i) atTop (𝓝 ((p₀*(a^2/2)*cos (evenRoot (p₀/2)))•g)))
    (hG:Tendsto (fun n=>(∫ x,g x*T n 0 x)+(∫ x,g x*T n 1 x)) atTop (𝓝 L)):
    Tendsto (fun n=>(∫ x,B n 0 x*T n 0 x)+(∫ x,B n 1 x*T n 1 x)) atTop (𝓝 (p₀*(a^2/2)*cos (evenRoot (p₀/2))*L)) := by
  let b:=p₀*(a^2/2)*cos (evenRoot (p₀/2))
  have H (i:Fin 2):=lp_surplus_pair_error hp hp₀ hP (fun n=>T n i) (fun n=>B n i) (b•g) (hB i) hC (fun n=>hT n i)
  have HH:=((H 0).add (H 1)).add (hG.const_mul b)
  have hEq (n:ℕ) (i:Fin 2):(∫ x,(b•g) x*T n i x)=b*(∫ x,g x*T n i x):=by
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul b g] with x hx
    rw [hx]
    change b*g x*T n i x=_
    ring
  convert HH using 1
  · funext n
    simp only [hEq]
    ring
  · simp [b]
theorem surplus_integrals_extreme {p:ℕ→ℝ} (hp:∀ n,0<p n)
    (T B:ℕ→Fin 2→Lp ℝ 2 (volume:Measure ℝ)) {C M:ℝ} (hC:0≤C) (hM:0≤M)
    (hT:∀ n i,p n*‖T n i‖^2≤C)
    (hB:∀ n i,‖B n i‖≤M*p n ∧ ‖B n i‖≤M)
    (hP:Tendsto p atTop (𝓝 0) ∨ Tendsto p atTop atTop):
    Tendsto (fun n=>(∫ x,B n 0 x*T n 0 x)+(∫ x,B n 1 x*T n 1 x)) atTop (𝓝 0) := by
  have H (i:Fin 2):Tendsto (fun n=>∫ x,B n i x*T n i x) atTop (𝓝 0):=by
    rcases hP with hP|hP
    · exact trace_surplus_vanish_small hp hP volume (fun n=>T n i) (fun n=>B n i) hC hM (fun n=>hT n i) (fun n=>(hB n i).1)
    · exact trace_surplus_vanish_infty hp hP volume (fun n=>T n i) (fun n=>B n i) hC hM (fun n=>hT n i) (fun n=>(hB n i).2)
  simpa using (H 0).add (H 1)
#print axioms surplus_integral_finite_positive
#print axioms surplus_integrals_extreme
end RobinFull
