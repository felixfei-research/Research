import GranularPhysicalPair

open Set Metric Filter MeasureTheory
open scoped Topology
namespace GranularLocal

theorem weighted_hot_cold_cross {e C k R W : ℝ} (he : 0≤e) (he1 : e≤1) (hC : 0≤C)
    {φ p G : Vel→ℝ} (hφ : Measurable φ) (hφ₁ : ∀ v, |φ v|≤C*(1+‖v‖))
    (hp : ThirdMomentProfile p) (hG : ThirdMomentProfile G)
    (hp0 : ∀ v,0≤p v) (hG0 : ∀ v,0≤G v)
    (hpSupp : ∀ v,p v≠0 → R≤‖v‖ ∧ ‖v‖≤R+1)
    (hGS : ∀ w,G w≠0 → ‖w‖≤W)
    (hK : ∀ v w : Vel,R≤‖v‖ → ‖v‖≤R+1 → ‖w‖≤W →
      k*R^2≤physicalAngularPair e φ v w) :
    k*R^2*(∫ v,p v)*(∫ w,G w) ≤ physicalPair e p G φ := by
  obtain ⟨hInt,hPair⟩ := physicalPair_tensor he he1 hC hφ hφ₁ hp hG
  rw [hPair]
  have H := (integral_mono (((density_integrable hp).mul_prod (density_integrable hG)).const_mul (k*R^2)) hInt)
  have hh := H (fun z => by
    by_cases hpz : p z.1=0
    · simp [hpz]
    by_cases hGz : G z.2=0
    · simp [hGz]
    have hz := hpSupp z.1 hpz
    calc k*R^2*(p z.1*G z.2)=p z.1*G z.2*(k*R^2) := by ring
      _≤_ := mul_le_mul_of_nonneg_left (hK z.1 z.2 hz.1 hz.2 (hGS z.2 hGz)) (mul_nonneg (hp0 _) (hG0 _)))
  rw [integral_const_mul,integral_prod_mul] at hh
  simpa only [mul_assoc] using hh

theorem collision_production_repair_lower {e T D k R W a : ℝ} (he : 0≤e) (he1 : e≤1) (hC : 0≤T)
    {φ p Filler Gcold Gtail : Vel→ℝ} (hφ : Measurable φ) (hφ₁ : ∀ v, |φ v|≤T*(1+‖v‖))
    (hp : ThirdMomentProfile p) (hF : ThirdMomentProfile Filler)
    (hCld : ThirdMomentProfile Gcold) (hT : ThirdMomentProfile Gtail)
    (hp0 : ∀ v,0≤p v) (hCld0 : ∀ v,0≤Gcold v)
    (hpSupp : ∀ v,p v≠0 → R≤‖v‖ ∧ ‖v‖≤R+1)
    (hGS : ∀ w,Gcold w≠0 → ‖w‖≤W)
    (hK : ∀ v w : Vel,R≤‖v‖ → ‖v‖≤R+1 → ‖w‖≤W → k*R^2≤physicalAngularPair e φ v w)
    (g : Vel→ℝ) (B : Vel→ℝ)
    (hD : -D≤collisionWeak physicalImpact volume e (Gcold+Gtail) φ +
       a*driftFunctional ((Gcold+Gtail)+(p+Filler)) g B) :
    let F := (Gcold+Gtail)+(p+Filler)
    let K := (32*T)*physicalArea.real univ
    k*R^2*(∫ v,p v)*(∫ w,Gcold w) -
      K*weightedNorm volume Gtail*weightedNorm volume p -
      K*weightedNorm volume (Gcold+Gtail)*weightedNorm volume Filler -
      K*(weightedNorm volume (p+Filler))^2/2 - D
      ≤ collisionWeak physicalImpact volume e F φ + a*driftFunctional F g B := by
  let G := Gcold+Gtail
  let P := p+Filler
  let K := (32*T)*physicalArea.real univ
  let cross f g := physicalPair e f g φ
  have hG : ThirdMomentProfile G := hCld.add hT
  have hP : ThirdMomentProfile P := hp.add hF
  have hQ := weighted_hot_cold_cross he he1 hC hφ hφ₁ hp hCld hp0 hCld0 hpSupp hGS hK
  have hh₁ := neg_le_of_abs_le (physicalPair_bound he he1 hC hφ hφ₁ hT hp)
  have hh₂ := neg_le_of_abs_le (physicalPair_bound he he1 hC hφ hφ₁ hG hF)
  have hh₃ := neg_le_of_abs_le (physicalPair_bound he he1 hC hφ hφ₁ hP hP)
  have hSymP := physicalPair_symm he he1 hC hφ hφ₁ hP (hG.add hP)
  have hExpand : cross (G+P) (G+P)=cross G G+2*cross G P+cross P P := by
    dsimp [cross]
    rw [physicalPair_add he he1 hC hφ hφ₁ hG hP (hG.add hP),hSymP,
      physicalPair_add he he1 hC hφ hφ₁ hG hP hP,
      physicalPair_symm he he1 hC hφ hφ₁ hG (hG.add hP),
      physicalPair_add he he1 hC hφ hφ₁ hG hP hG,
      physicalPair_symm he he1 hC hφ hφ₁ hP hG]
    ring
  have hCross : cross G P = cross p Gcold+cross Gtail p+cross G Filler := by
    dsimp [cross]
    rw [physicalPair_symm he he1 hC hφ hφ₁ hG hP,
      physicalPair_add he he1 hC hφ hφ₁ hp hF hG,
      physicalPair_symm he he1 hC hφ hφ₁ hp hG,
      physicalPair_symm he he1 hC hφ hφ₁ hF hG]
    dsimp [G]
    rw [physicalPair_add he he1 hC hφ hφ₁ hCld hT hp,
      physicalPair_symm he he1 hC hφ hφ₁ hCld hp]
  change k*R^2*(∫ v,p v)*(∫ w,Gcold w) -
      K*weightedNorm volume Gtail*weightedNorm volume p -
      K*weightedNorm volume G*weightedNorm volume Filler -
      K*(weightedNorm volume P)^2/2 - D ≤ _
  rw [physicalCollision_diagonal he he1 hC hφ hφ₁ (hG.add hP)]
  change _ ≤ (1/2)*cross (G+P) (G+P)+a*driftFunctional (G+P) g B
  rw [hExpand,hCross]
  rw [physicalCollision_diagonal he he1 hC hφ hφ₁ hG] at hD
  change -D ≤ (1/2)*cross G G + a*driftFunctional (G+P) g B at hD
  change -(K*weightedNorm volume Gtail*weightedNorm volume p)≤cross Gtail p at hh₁
  change -(K*weightedNorm volume G*weightedNorm volume Filler)≤cross G Filler at hh₂
  change -(K*weightedNorm volume P*weightedNorm volume P)≤cross P P at hh₃
  change _ ≤ (1/2)*(cross G G+2*(cross p Gcold+cross Gtail p+cross G Filler)+cross P P)
      + a*driftFunctional (G+P) g B
  change _ ≤ cross p Gcold at hQ
  ring_nf at hQ hh₁ hh₂ hh₃ hD ⊢
  linarith only [hD,hQ,hh₁,hh₂,hh₃]

end GranularLocal
