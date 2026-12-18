import GranularConvergeTrial
import GranularDrift

open Filter Set MeasureTheory
open scoped Topology
namespace GranularLocal

set_option maxHeartbeats 500000 in
theorem shell_entropy_production_S8 (σ : Measure Impact) [IsFiniteMeasure σ]
    {e : ℝ} (he : 0≤e) (he1 : e≤1)
    (R : ℕ→ℝ) (hR : ∀ j,1≤R j) (hRt : Tendsto R atTop atTop)
    {f g ρ₀ ρ₁ η B : Vel→ℝ} (hf : ThirdMomentProfile f)
    (h₀ : ThirdMomentProfile ρ₀) (h₁ : ThirdMomentProfile ρ₁)
    (hη : ThirdMomentProfile η) (hgm : Measurable g)
    (hN : ∀ v,0≤η v) (hS : ∀ v,‖v‖<1 → η v=0)
    (hMass : (∫ v, f v)=1) (M : ℝ)
    {c K U D : ℝ} (hc : 0<c) (hK : 0≤K) (hU : 0<U) (hD : 0≤D)
    (hg : ∀ v,c*Real.exp (-K*‖v‖)≤g v)
    (hfBounds : ∀ v,(1/2)*g v≤f v ∧ f v≤U)
    (htrial : ∀ j v,(1/2)*g v≤repairedTrial f ρ₀ ρ₁ η (R j) M v ∧
      repairedTrial f ρ₀ ρ₁ η (R j) M v≤U)
    (hbase : Integrable (fun v => (f v-g v)*B v) volume)
    (h0 : Integrable (fun v => ρ₀ v*B v) volume)
    (h1 : Integrable (fun v => ρ₁ v*B v) volume)
    (hShell : ∀ j, Integrable (fun v => dilate (R j) η v*B v) volume)
    (hTail : ∀ j, |∫ v, dilate (R j) η v*B v|≤D*(1+R j)) :
    Tendsto (fun j => entropyProduction σ e (repairedTrial f ρ₀ ρ₁ η (R j) M) g B) atTop
      (𝓝 (entropyProduction σ e f g B +
        (collisionConstant e/(3/2))*M*thirdMom η*driftFunctional f g B)) := by
  let F j := repairedTrial f ρ₀ ρ₁ η (R j) M
  have hR0 j : 0<R j := zero_lt_one.trans_le (hR j)
  have hF j : ThirdMomentProfile (F j) :=
    (((hf.add (h₀.smul _)).add (h₁.smul _)).add ((hη.dilate _ (hR0 j)).smul _))
  have hFg j : ThirdMomentProfile (F j-f) := by
    convert (hF j).add (hf.smul (-1)) using 1
    ext v
    simp [sub_eq_add_neg]
  have hbound j : weightedNorm volume (F j) + weightedNorm volume f ≤
      weightedNorm volume (F j-f) + 2*weightedNorm volume f := by
    have h := weighted_add_bound (hFg j) hf
    rw [sub_add_cancel] at h
    linarith
  have hnorm : Tendsto (fun j => weightedNorm volume (F j-f)) atTop (𝓝 0) :=
    repaired_trial_L2 R hR hRt hf h₀ h₁ hη hN M
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (hnorm.eventually_lt_const (show (0:ℝ)<1 by norm_num))
  let n j := J+j
  have hn : Tendsto n atTop atTop := by
    refine tendsto_atTop.mpr ?_
    intro b
    exact eventually_atTop.mpr ⟨b,fun a ha => ha.trans (by dsimp [n]; omega)⟩
  let C := |Real.log (1/2)|+|Real.log (U/c)|+K
  have hφ j : Measurable (testLog (F j) g) := ((hF j).1.div hgm).log
  have hψ : Measurable (testLog f g) := (hf.1.div hgm).log
  have hpoint v : Tendsto (fun j => testLog (F j) g v) atTop (𝓝 (testLog f g v)) := by
    have hg0 : 0<g v := (show 0<c*Real.exp (-K*‖v‖) by positivity).trans_le (hg v)
    have hf0 : 0<f v := (mul_pos (by norm_num) hg0).trans_le (hfBounds v).1
    exact (Real.continuousAt_log (div_pos hf0 hg0).ne').tendsto.comp
      ((repaired_trial_pointwise R hR hRt f ρ₀ ρ₁ η hS M v).div_const _)
  have hcollTail := weak_collision_limit_S7 (σ:=σ) (m:=volume) he he1 (show 0≤C by dsimp [C]; positivity)
    (F ∘ n) f (fun j => testLog (F (n j)) g) (testLog f g)
    (fun j => (hF (n j)).1) hf.1 (fun j => hφ (n j)) hψ
    (fun j => (hF (n j)).second) hf.second (B:=1+2*weightedNorm volume f)
    (fun j => (hbound (n j)).trans (add_le_add_right (hJ _ (by dsimp [n]; omega)).le _))
    (fun j => log_envelope_of_exponential_tail hc hK hU hg (htrial (n j)))
    (log_envelope_of_exponential_tail hc hK hU hg hfBounds)
    (fun v => (hpoint v).comp hn) (hnorm.comp hn)
  have hcoll : Tendsto (fun j => collisionWeak σ volume e (F j) (testLog (F j) g))
      atTop (𝓝 (collisionWeak σ volume e f (testLog f g))) := by
    refine tendsto_def.mpr fun s hs => eventually_atTop.mpr ?_
    obtain ⟨i,hi⟩ := eventually_atTop.mp (tendsto_def.mp hcollTail s hs)
    refine ⟨J+i,fun a ha => ?_⟩
    have hh := hi (a-J) (by omega)
    have hna : n (a-J)=a := by dsimp [n]; omega
    simpa [Function.comp_def,hna] using hh
  obtain ⟨ha₀,ha₁⟩ := repair_coefficients_vanish ρ₀ ρ₁ η M R hR0 hRt
  have hcool := actual_cooling_limit_S6 hf h₀ h₁ hη hMass _ _ R ha₀ ha₁ hR hRt M e
  have hdrift := drift_trial_limit R hR hRt f g ρ₀ ρ₁ η B M hD hbase h0 h1 hShell hTail
  convert hcoll.add (hcool.mul hdrift) using 1
  congr 1
  unfold entropyProduction
  ring

end GranularLocal
