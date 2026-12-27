import ChasmanActualEntireFirstEigenProfile

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 1200000

/-- A nonzero mean-zero actual weak graph attaining the first energy is
a weak first eigenfunction without normalization. -/
theorem plate_actual_weak_first_eigen_of_energy {d:ℕ}{σ τ:ℝ}
    (hτ:0≤τ)(hσ:σ<1)(hσ':0<1+((d:ℝ)-1)*σ)
    {F:(Fin d→ℝ)→ℝ}{G:Fin d→(Fin d→ℝ)→ℝ}{H:Fin d→Fin d→(Fin d→ℝ)→ℝ}
    (hW:PlateWeakH2 (actualOriginBall d) F G H)
    (hM:(∫x in actualOriginBall d,F x)=0)
    (hm:0<∫x in actualOriginBall d,F x^2)
    (hE:(∫x in actualOriginBall d,plateWeakEnergy σ τ G H x)=
      plateFirstRayleigh (actualOriginBall d) σ τ*(∫x in actualOriginBall d,F x^2)):
    PlateBallWeakFirstEigen σ τ F G H:=by
  let μ:=volume.restrict (actualOriginBall d)
  let m:=∫x,F x^2∂μ
  let a:ℝ:=(Real.sqrt m)⁻¹
  have ha:a≠0:=inv_ne_zero (Real.sqrt_pos.2 hm).ne'
  have hNorm:a^2*m=1:=by unfold a;rw [inv_pow,Real.sq_sqrt hm.le,inv_mul_cancel₀ hm.ne']
  have hMass:(∫x,(a*F x)^2∂μ)=1:=by simp only [mul_pow,integral_const_mul];exact hNorm
  let S:PlateBallNormalizedTrial d:=⟨fun x=>a*F x,fun j x=>a*G j x,fun j k x=>a*H j k x,
    plate_weakH2_const_mul a hW,by rw [integral_const_mul,hM,mul_zero],hMass⟩
  have hMin:S.energy σ τ=plateFirstRayleigh (actualOriginBall d) σ τ:=by
    unfold PlateBallNormalizedTrial.energy S
    rw [plate_weakEnergy_scale,integral_const_mul,hE]
    change a^2*(plateFirstRayleigh (actualOriginBall d) σ τ*m)=_
    rw [←mul_left_comm (plateFirstRayleigh (actualOriginBall d) σ τ),hNorm,mul_one]
  have hS:=plate_normalized_first_weak_eigen hτ hσ hσ' S hMin
  intro f g h hw hf
  have E:=hS f g h hw hf
  change plateBallBilinear σ τ (fun j x=>a*G j x) g (fun j k x=>a*H j k x) h=
    plateFirstRayleigh (actualOriginBall d) σ τ*plateBallPair (fun x=>a*F x) f at E
  rw [plate_ball_bilinear_weight,plate_ball_pair_weight] at E
  apply mul_left_cancel₀ ha
  linarith only [E,mul_comm a (plateFirstRayleigh (actualOriginBall d) σ τ),mul_assoc a (plateFirstRayleigh (actualOriginBall d) σ τ) (plateBallPair F f)]

lemma plate_ball_bilinear_linear_left {d:ℕ}{σ τ:ℝ}
    {F f u:(Fin d→ℝ)→ℝ}{G g v:Fin d→(Fin d→ℝ)→ℝ}
    {H h w:Fin d→Fin d→(Fin d→ℝ)→ℝ}
    (hW:PlateWeakH2 (actualOriginBall d) F G H)(hw:PlateWeakH2 (actualOriginBall d) f g h)
    (hU:PlateWeakH2 (actualOriginBall d) u v w)(a b:ℝ):
    plateBallBilinear σ τ (fun j x=>a*G j x+b*g j x) v
      (fun j k x=>a*H j k x+b*h j k x) w=
        a*plateBallBilinear σ τ G v H w+b*plateBallBilinear σ τ g v h w:=by
  unfold plateBallBilinear
  simp_rw [plate_ball_pair_linear_left (hW.2.2.1 _ _) (hw.2.2.1 _ _) (hU.2.2.1 _ _),
    plate_ball_pair_linear_left (hW.2.1 _) (hw.2.1 _) (hU.2.1 _),Finset.sum_add_distrib,←Finset.mul_sum]
  ring

structure PlateActualFirstWeakMember (d:ℕ)(σ τ:ℝ) where
  F:(Fin d→ℝ)→ℝ
  G:Fin d→(Fin d→ℝ)→ℝ
  H:Fin d→Fin d→(Fin d→ℝ)→ℝ
  weak:PlateWeakH2 (actualOriginBall d) F G H
  mean:(∫x in actualOriginBall d,F x)=0
  eigen:PlateBallWeakFirstEigen σ τ F G H

def PlateActualFirstWeakMember.zero (d:ℕ)(σ τ:ℝ)(hd:2≤d):PlateActualFirstWeakMember d σ τ where
  F:=fun _=>0
  G:=fun _ _=>0
  H:=fun _ _ _=>0
  weak:=plate_constant_weakH2 hd 0
  mean:=by simp
  eigen:=by
    intro f g h hw hh
    unfold plateBallBilinear plateBallPair
    simp

def PlateActualFirstWeakMember.affine {d:ℕ}{σ τ:ℝ}
    (S T:PlateActualFirstWeakMember d σ τ)(a b:ℝ):PlateActualFirstWeakMember d σ τ where
  F:=fun x=>a*S.F x+b*T.F x
  G:=fun j x=>a*S.G j x+b*T.G j x
  H:=fun j k x=>a*S.H j k x+b*T.H j k x
  weak:=plate_ball_weakH2_add (plate_weakH2_const_mul a S.weak) (plate_weakH2_const_mul b T.weak)
  mean:=plate_ball_variation_mean ((S.weak.1).const_mul a) T.weak.1
    (by rw [integral_const_mul,S.mean,mul_zero]) T.mean b
  eigen:=by
    intro f g h hw hm
    rw [plate_ball_bilinear_linear_left S.weak T.weak hw,plate_ball_pair_linear_left S.weak.1 T.weak.1 hw.1,
      S.eigen f g h hw hm,T.eigen f g h hw hm]
    ring

/-- Exact finite linear span of actual weak first eigenmembers, with the
physical weak derivatives and the mean and eigenform identities. -/
theorem plate_actual_first_finite_span {d:ℕ}{σ τ:ℝ}(hd:2≤d)
    (I:Finset (Fin d))(S:Fin d→PlateActualFirstWeakMember d σ τ)(c:Fin d→ℝ):
    ∃T:PlateActualFirstWeakMember d σ τ,T.F=(fun x=>∑i∈I,c i*(S i).F x):=by
  classical
  induction I using Finset.induction_on with
  | empty=>exact ⟨PlateActualFirstWeakMember.zero d σ τ hd,by funext x;simp [PlateActualFirstWeakMember.zero]⟩
  | insert i I hi IH=>
    obtain ⟨T,hT⟩:=IH
    refine ⟨(S i).affine T (c i) 1,?_⟩
    funext x
    change c i*(S i).F x+1*T.F x=∑j∈insert i I,c j*(S j).F x
    rw [hT,one_mul,Finset.sum_insert hi]

#print axioms plate_actual_weak_first_eigen_of_energy
#print axioms plate_ball_bilinear_linear_left
#print axioms plate_actual_first_finite_span
end
end ChasmanFreePlate
