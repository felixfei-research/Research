import ThermalScalarBoundary

open Set
namespace ThermalScalar
noncomputable section

def affineThermalOutput (h e n : ℝ) := h*n+e

theorem active_channel_parameters {h e : ℝ} (hh : 0<h) (he : max 0 (h-1)≤e)
    (ha : h≠1 ∨ e≠0) :
    let k := e+1
    let ell := h/k
    (0<ell ∧ ell≤1 ∧ 1≤k ∧ (ell<1 ∨ 1<k)) ∧
    ∀ n : ℝ,activeOutMean ell k n=affineThermalOutput h e n := by
  let k := e+1
  let ell := h/k
  have he0 : 0≤e := (le_max_left _ _).trans he
  have heh : h≤k := by linarith [(le_max_right 0 (h-1)).trans he]
  have hk : 1≤k := by dsimp [k]; linarith
  have hk0 : 0<k := by linarith
  have hL : ell≤1 := (div_le_one hk0).2 heh
  have hA : ell<1 ∨ 1<k := by
    by_contra H
    have hEll : ell=1 := le_antisymm hL (le_of_not_gt fun hh=>H (Or.inl hh))
    have hK : k=1 := le_antisymm (le_of_not_gt fun hh=>H (Or.inr hh)) hk
    have heq : e=0 := by dsimp [k] at hK; linarith
    have hh1 : h=1 := by
      change h/k=1 at hEll
      rwa [hK,div_one] at hEll
    exact ha.elim (fun H=>H hh1) (fun H=>H heq)
  refine ⟨⟨div_pos hh hk0,hL,hk,hA⟩,fun n=>?_⟩
  have hp : k*ell=h := by unfold ell; field_simp [hk0.ne']
  unfold activeOutMean affineThermalOutput
  rw [hp]
  ring

theorem phase_insensitive_active_scalar_optimizers {h e : ℝ} (hh : 0<h) (he : max 0 (h-1)≤e)
    (ha : h≠1 ∨ e≠0) :
    (∀ p q : ℝ, 1<p → p<q → ∃ n : ℝ, 0<n ∧ ∀ x≥0, x≠n →
      thermalSchatten q (affineThermalOutput h e x)/thermalSchatten p x <
      thermalSchatten q (affineThermalOutput h e n)/thermalSchatten p n) ∧
    (∀ q : ℝ, 1<q → ∀ x>0,
      thermalSchatten q (affineThermalOutput h e x)/thermalSchatten 1 x <
      thermalSchatten q (affineThermalOutput h e 0)/thermalSchatten 1 0) ∧
    (∀ x>0, thermalSchattenInfinity (affineThermalOutput h e x)/thermalSchatten 1 x <
      thermalSchattenInfinity (affineThermalOutput h e 0)/thermalSchatten 1 0) ∧
    (∀ p : ℝ, 1<p →
      let r := (1-h/(e+1))^((p-1)⁻¹)
      let n := baseMean r
      0≤n ∧ meanBase n=r ∧ ∀ x≥0, x≠n →
        thermalSchattenInfinity (affineThermalOutput h e x)/thermalSchatten p x <
        thermalSchattenInfinity (affineThermalOutput h e n)/thermalSchatten p n) := by
  obtain ⟨⟨hL,hE,hk,hA⟩,hOut⟩ := active_channel_parameters hh he ha
  refine ⟨?_,?_,?_,?_⟩
  · intro p q hp hq
    simpa only [hOut] using active_unique_thermal_mean_open hL hE hk hA hp hq
  · intro q hq x hx
    simpa only [hOut] using active_vacuum_unique_trace_input hL hk hq hx
  · intro x hx
    simpa only [hOut] using active_vacuum_unique_trace_to_infty hL hk hx
  · intro p hp
    simpa only [hOut] using active_unique_thermal_mean_to_infty hL hE hk hp

#print axioms phase_insensitive_active_scalar_optimizers
end
end ThermalScalar
