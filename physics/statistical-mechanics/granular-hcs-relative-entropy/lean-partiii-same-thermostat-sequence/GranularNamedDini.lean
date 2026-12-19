import GranularPositiveCross

open Set Metric Filter MeasureTheory
open scoped Topology
namespace GranularLocal

theorem constant_thermostat_repaired_tail_named_history {e Γ : ℝ} (he : 0≤e) (he1 : e≤1)
    (hΓ : 0<Γ) (u₀ : UnitSphere) :
    ∃ δ lam k : ℝ, 0<δ ∧ δ<Γ ∧ 0<lam ∧ 0<k ∧
    ∀ {W C D : ℝ}, 0≤W → 0≤C → 0≤D →
    ∃ R₀ : ℝ, ∀ {R : ℝ}, R₀≤R → 0<R →
    ∀ {p Filler Gcold Gtail g B : Vel→ℝ} {T a b L : ℝ},
    ∀ (hp : ThirdMomentProfile p) (hF : ThirdMomentProfile Filler)
      (hc : ThirdMomentProfile Gcold) (ht : ThirdMomentProfile Gtail),
    let G := Gcold+Gtail
    let F := G+(p+Filler)
    let φ := testLog F g
    let K := (32*T)*physicalArea.real univ
    let S := R^2*(∫ v,p v)
    0≤T → 0<b → 0<S → (∀ v,0≤p v) → (∀ v,0≤Gcold v) → (∀ v,0≤Gtail v) →
    (∀ v,0<g v) → (∀ v,0<F v) → Continuous φ →
    (∀ v,|φ v|≤T*(1+‖v‖)) →
    (∀ v,p v≠0 → R≤‖v‖ ∧ ‖v‖≤R+1) →
    (∀ w,Gcold w≠0 → ‖w‖≤W) →
    (∀ x,‖x‖≤2*R → Real.exp (-2*lam*R)≤Filler x) →
    (∀ x,(Γ-δ)*‖x‖-C≤ -Real.log (g x)) →
    (∀ v,R≤‖v‖ → ‖v‖≤R+1 → φ v≤(Γ+δ)*R) →
    (∀ w,‖w‖≤W → φ w≤D) →
    b ≤ (∫ w,Gcold w) →
    K*weightedNorm volume Gtail*weightedNorm volume p ≤ k*b*S/8 →
    K*weightedNorm volume G*weightedNorm volume Filler ≤ k*b*S/8 →
    K*(weightedNorm volume (p+Filler))^2/2 ≤ k*b*S/8 →
    L≤k*b*S/8 →
    -L≤collisionWeak physicalImpact volume e G φ + a*driftFunctional F g B →
    (∃ u : ℝ→Vel→ℝ, LocalWeakLogHistory F g
      (collisionWeak physicalImpact volume e F φ + a*driftFunctional F g B) u) →
    ∃ u : ℝ→Vel→ℝ, LocalWeakLogHistory F g
      (collisionWeak physicalImpact volume e F φ + a*driftFunctional F g B) u ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0,
      k*b*S/4<(relativeEntropy volume (u t) g-relativeEntropy volume F g)/t := by
  obtain ⟨δ,lam,k,hδ,hδΓ,hlam,hk,hwitness⟩ := constant_thermostat_hot_cold he he1 hΓ u₀
  refine ⟨δ,lam,k,hδ,hδΓ,hlam,hk,?_⟩
  intro W C D hW hC hD
  obtain ⟨R₀,hR₀⟩ := hwitness hW hC hD
  refine ⟨R₀,?_⟩
  intro R hR hRpos p Filler Gcold Gtail g B T a b L hp hF hc ht G F φ K S
    hT hb hS hp0 hc0 ht0 hg hFpos hφ hEnv hpSupp hcSupp hFill hCost hIn hCold hm
    hFar hFsmall hSelf hDrift hBase hHist
  have hfLower x (hx : ‖x‖≤2*R) : Real.exp (-2*lam*R)≤F x := by
    have H := hFill x hx
    dsimp [F,G]
    linarith only [H,hp0 x,hc0 x,ht0 x]
  have hFloor := filler_log_lower hfLower hg (show φ=testLog F g from rfl) hCost
  have hAngle v w hv hv' hw :=
    hR₀ hR v w hv hv' hw φ hφ hFloor (hIn v hv hv') (hCold w hw)
  have hMain := collision_production_repair_lower (D:=L) he he1 hT hφ.measurable hEnv
    hp hF hc ht hp0 hc0 hpSupp hcSupp hAngle g B hBase
  have hA := mul_le_mul_of_nonneg_left hm (mul_nonneg hk.le hS.le)
  have hMass : k*b*S≤k*R^2*(∫ v,p v)*(∫ w,Gcold w) := by
    convert hA using 1 <;> dsimp [S] <;> ring
  have hPos : k*b*S/4 < collisionWeak physicalImpact volume e F φ + a*driftFunctional F g B := by
    have hz : 0<k*b*S := by positivity
    dsimp only at hMain
    change _ - K*weightedNorm volume Gtail*weightedNorm volume p -
      K*weightedNorm volume G*weightedNorm volume Filler - K*(weightedNorm volume (p+Filler))^2/2 - L ≤
      collisionWeak physicalImpact volume e F φ + a*driftFunctional F g B at hMain
    linarith only [hMain,hMass,hFar,hFsmall,hSelf,hDrift,hz]
  obtain ⟨u,hu⟩ := hHist
  exact ⟨u,hu,localWeakLogHistory_dini hg hFpos hu _ hPos⟩

end GranularLocal
