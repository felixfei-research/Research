import ChasmanActualBallCompact
import ChasmanActualClassicalSectorNoBoundary

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 1500000

structure PlateBallNormalizedTrial (d:ℕ) where
  F:(Fin d→ℝ)→ℝ
  G:Fin d→(Fin d→ℝ)→ℝ
  H:Fin d→Fin d→(Fin d→ℝ)→ℝ
  weak:PlateWeakH2 (actualOriginBall d) F G H
  mean:(∫x in actualOriginBall d,F x)=0
  mass:(∫x in actualOriginBall d,F x^2)=1

def PlateBallNormalizedTrial.energy {d:ℕ}(σ τ:ℝ)(T:PlateBallNormalizedTrial d):ℝ:=
  ∫x in actualOriginBall d,plateWeakEnergy σ τ T.G T.H x

lemma plate_weakEnergy_scale {d:ℕ}(σ τ a:ℝ)
    (G:Fin d→(Fin d→ℝ)→ℝ)(H:Fin d→Fin d→(Fin d→ℝ)→ℝ):
    plateWeakEnergy σ τ (fun j x=>a*G j x) (fun j k x=>a*H j k x)=
      (fun x=>a^2*plateWeakEnergy σ τ G H x):=by
  funext x
  unfold plateWeakEnergy
  simp only [mul_pow,←Finset.mul_sum]
  ring

lemma plate_ball_RayleighSet_nonempty {d:ℕ}(hd:2≤d)(σ τ:ℝ):
    (plateRayleighSet (actualOriginBall d) σ τ).Nonempty:=by
  let i:Fin d:=⟨0,by omega⟩
  have hH:=actual_ball_affine_weak_H2 hd i
  have hm:0<(∫x in actualOriginBall d,(x i)^2):=by
    rw [actual_ball_coordinate_sq_integral (by omega:0<d)]
    exact div_pos (actual_ball_volume_positive d) (by positivity)
  exact ⟨_,fun x=>x i,fun j _=>actualDelta i j,fun _ _ _=>0,hH,actual_ball_coordinate_mean i,hm,rfl⟩

/-- A normalized genuine weak-H² trial exists at every positive distance
above the actual Rayleigh infimum. No existence of an eigenfunction used. -/
theorem plate_ball_normalized_trial_close {d:ℕ}(hd:2≤d){σ τ ε:ℝ}(hε:0<ε):
    ∃T:PlateBallNormalizedTrial d,T.energy σ τ<plateFirstRayleigh (actualOriginBall d) σ τ+ε:=by
  let Ω:=actualOriginBall d
  let ω:=plateFirstRayleigh Ω σ τ
  obtain ⟨a,ha,hlt⟩:=exists_lt_of_csInf_lt (plate_ball_RayleighSet_nonempty hd σ τ)
    (show ω<ω+ε by linarith)
  obtain ⟨F,G,H,hH,hMean,hMass,ha⟩:=ha
  let m:=∫x in Ω,F x^2
  let c:ℝ:=(Real.sqrt m)⁻¹
  have hm:0<m:=hMass
  have hc:c^2*m=1:=by
    unfold c
    rw [inv_pow,Real.sq_sqrt hm.le,inv_mul_cancel₀ hm.ne']
  have hNorm:(∫x in Ω,(c*F x)^2)=1:=by
    simp only [mul_pow,integral_const_mul]
    exact hc
  let T:PlateBallNormalizedTrial d:=
    ⟨fun x=>c*F x,fun j x=>c*G j x,fun j k x=>c*H j k x,
      plate_weakH2_const_mul c hH,by rw [integral_const_mul,hMean,mul_zero],hNorm⟩
  refine ⟨T,?_⟩
  have HE:T.energy σ τ=c^2*(∫x in Ω,plateWeakEnergy σ τ G H x):=by
    unfold PlateBallNormalizedTrial.energy T
    rw [plate_weakEnergy_scale,integral_const_mul]
  have hc':c^2=m⁻¹:=by
    unfold c;rw [inv_pow,Real.sq_sqrt hm.le]
  rw [HE,hc',←div_eq_inv_mul,←ha];exact hlt

lemma plate_ball_normalized_trial_lower {d:ℕ}{σ τ:ℝ}(hτ:0≤τ)(hσ:σ<1)(hσ':0<1+((d:ℝ)-1)*σ)
    (T:PlateBallNormalizedTrial d):plateFirstRayleigh (actualOriginBall d) σ τ≤T.energy σ τ:=by
  have H:=plate_first_rayleigh_lower (actualOriginBall d) hτ hσ hσ' T.F T.G T.H T.weak T.mean
  rwa [T.mass,mul_one] at H

theorem plate_ball_minimizing_sequence {d:ℕ}(hd:2≤d){σ τ:ℝ}
    (hτ:0≤τ)(hσ:σ<1)(hσ':0<1+((d:ℝ)-1)*σ):
    ∃T:ℕ→PlateBallNormalizedTrial d,∀n,
      plateFirstRayleigh (actualOriginBall d) σ τ≤(T n).energy σ τ ∧
      (T n).energy σ τ<plateFirstRayleigh (actualOriginBall d) σ τ+1/((n:ℝ)+1):=by
  choose T hT using fun n:ℕ=>plate_ball_normalized_trial_close hd (σ:=σ) (τ:=τ)
    (ε:=1/((n:ℝ)+1)) (by positivity)
  exact ⟨T,fun n=>⟨plate_ball_normalized_trial_lower hτ hσ hσ' (T n),hT n⟩⟩

#print axioms plate_ball_normalized_trial_close
#print axioms plate_ball_minimizing_sequence
end
end ChasmanFreePlate
