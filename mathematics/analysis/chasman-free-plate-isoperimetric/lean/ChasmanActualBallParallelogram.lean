import ChasmanActualBallMinSequence

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 2000000

lemma plate_weakH2_ball_sub {d:ℕ}
    {F f:(Fin d→ℝ)→ℝ}{G g:Fin d→(Fin d→ℝ)→ℝ}{H h:Fin d→Fin d→(Fin d→ℝ)→ℝ}
    (hA:PlateWeakH2 (actualOriginBall d) F G H)(hB:PlateWeakH2 (actualOriginBall d) f g h):
    PlateWeakH2 (actualOriginBall d) (fun x=>F x-f x)
      (fun j x=>G j x-g j x) (fun j k x=>H j k x-h j k x):=by
  have HH:=plate_ball_weakH2_add hA (plate_weakH2_const_mul (-1) hB)
  simpa only [neg_one_mul,sub_eq_add_neg] using HH

/-- The full physical form controls both the squared gradient and
the full squared Hessian, even for negative Poisson ratios. -/
theorem plate_ball_integrated_coercive {d:ℕ}{σ τ:ℝ}
    (hτ:0≤τ)(hσ:σ<1)(hσ':0<1+((d:ℝ)-1)*σ)
    {F:(Fin d→ℝ)→ℝ}{G:Fin d→(Fin d→ℝ)→ℝ}{H:Fin d→Fin d→(Fin d→ℝ)→ℝ}
    (hH:PlateWeakH2 (actualOriginBall d) F G H):
    min (1-σ) (1+((d:ℝ)-1)*σ)*(∑j,∑k,∫x in actualOriginBall d,(H j k x)^2)+
      τ*(∑j,∫x in actualOriginBall d,(G j x)^2)≤
       ∫x in actualOriginBall d,plateWeakEnergy σ τ G H x:=by
  let μ:=volume.restrict (actualOriginBall d)
  let c:=min (1-σ) (1+((d:ℝ)-1)*σ)
  have HI:Integrable (plateWeakEnergy σ τ G H) μ:=plate_weak_energy_integrable hH
  have HH:Integrable (fun x=>∑ j,∑ k,(H j k x)^2) μ:=by
    convert integrable_finset_sum' (Finset.univ:Finset (Fin d))
      (fun j _=>integrable_finset_sum' (Finset.univ:Finset (Fin d)) (fun k _=>(hH.2.2.1 j k).integrable_sq)) using 1
    funext x;simp only [Finset.sum_apply]
  have HG:Integrable (fun x=>∑j,(G j x)^2) μ:=by
    convert integrable_finset_sum' (Finset.univ:Finset (Fin d)) (fun j _=>(hH.2.1 j).integrable_sq) using 1
    funext x;simp only [Finset.sum_apply]
  have hPoint(x:Fin d→ℝ):c*(∑j,∑k,(H j k x)^2)+τ*(∑j,(G j x)^2)≤plateWeakEnergy σ τ G H x:=
    add_le_add_right (actual_bending_coercive hσ hσ' (fun j k=>H j k x)).2 _
  have E:=integral_mono ((HH.const_mul c).add (HG.const_mul τ)) HI hPoint
  change (∫x,(fun x:Fin d→ℝ=>c*(∑ j,∑ k,H j k x^2)) x+
    (fun x=>τ*(∑j,G j x^2)) x ∂μ)≤_ at E
  rw [integral_add (HH.const_mul c) (HG.const_mul τ),integral_const_mul,integral_const_mul] at E
  have HHS:(∫x,∑j,∑k,H j k x^2 ∂μ)=∑j,∑k,∫x,H j k x^2 ∂μ:=by
    rw [integral_finset_sum _ (fun j _=>integrable_finset_sum _ (fun k _=>(hH.2.2.1 j k).integrable_sq))]
    exact Finset.sum_congr rfl (fun j _=>integral_finset_sum _ (fun k _=>(hH.2.2.1 j k).integrable_sq))
  rw [HHS,integral_finset_sum _ (fun j _=>(hH.2.1 j).integrable_sq)] at E
  exact E

lemma plate_sum_sq_parallelogram {ι:Type*}[Fintype ι](a b:ι→ℝ):
    (∑j,(a j+b j)^2)+(∑j,(a j-b j)^2)=2*(∑j,(a j)^2)+2*(∑j,(b j)^2):=by
  rw [←Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun j _=>by ring)

lemma plate_weakEnergy_parallelogram {d:ℕ}(σ τ:ℝ)(x:Fin d→ℝ)
    (G g:Fin d→(Fin d→ℝ)→ℝ)(H h:Fin d→Fin d→(Fin d→ℝ)→ℝ):
    plateWeakEnergy σ τ (fun j x=>G j x+g j x) (fun j k x=>H j k x+h j k x) x+
    plateWeakEnergy σ τ (fun j x=>G j x-g j x) (fun j k x=>H j k x-h j k x) x=
      2*plateWeakEnergy σ τ G H x+2*plateWeakEnergy σ τ g h x:=by
  have HG:=plate_sum_sq_parallelogram (fun j=>G j x) (fun j=>g j x)
  have HH:(∑j,∑k,(H j k x+h j k x)^2)+(∑j,∑k,(H j k x-h j k x)^2)=
      2*(∑j,∑k,(H j k x)^2)+2*(∑j,∑k,(h j k x)^2):=by
    rw [←Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _=>plate_sum_sq_parallelogram (fun k=>H j k x) (fun k=>h j k x))
  unfold plateWeakEnergy
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib]
  linear_combination (1-σ)*HH+τ*HG

theorem plate_ball_trial_diff_energy {d:ℕ}{σ τ:ℝ}
    (hτ:0≤τ)(hσ:σ<1)(hσ':0<1+((d:ℝ)-1)*σ)
    (T U:PlateBallNormalizedTrial d):
    (∫x in actualOriginBall d,plateWeakEnergy σ τ (fun j x=>T.G j x-U.G j x)
      (fun j k x=>T.H j k x-U.H j k x) x)≤
      2*(T.energy σ τ-plateFirstRayleigh (actualOriginBall d) σ τ)+
      2*(U.energy σ τ-plateFirstRayleigh (actualOriginBall d) σ τ)+
      plateFirstRayleigh (actualOriginBall d) σ τ*(∫x in actualOriginBall d,(T.F x-U.F x)^2):=by
  let μ:=volume.restrict (actualOriginBall d)
  let ω:=plateFirstRayleigh (actualOriginBall d) σ τ
  have hA:=plate_ball_weakH2_add T.weak U.weak
  have hB:=plate_weakH2_ball_sub T.weak U.weak
  have hMean:(∫x in actualOriginBall d,T.F x+U.F x)=0:=by
    letI:IsFiniteMeasure μ:=⟨by dsimp [μ];rw [Measure.restrict_apply_univ];exact (actual_ball_measure_finite d).lt_top⟩
    rw [integral_add (T.weak.1.integrable (by norm_num)) (U.weak.1.integrable (by norm_num)),T.mean,U.mean,add_zero]
  have hLow:=plate_first_rayleigh_lower (actualOriginBall d) hτ hσ hσ' _ _ _ hA hMean
  have hP:(∫x in actualOriginBall d,(T.F x+U.F x)^2)+(∫x in actualOriginBall d,(T.F x-U.F x)^2)=4:=by
    rw [←integral_add hA.1.integrable_sq hB.1.integrable_sq]
    have HE:(fun x:Fin d→ℝ=>(T.F x+U.F x)^2+(T.F x-U.F x)^2)=
      (fun x=>2*(T.F x)^2+2*(U.F x)^2):=by funext x;ring
    rw [HE,integral_add (T.weak.1.integrable_sq.const_mul 2) (U.weak.1.integrable_sq.const_mul 2),
      integral_const_mul,integral_const_mul,T.mass,U.mass];norm_num
  have hEA:Integrable (plateWeakEnergy σ τ (fun j x=>T.G j x+U.G j x)
    (fun j k x=>T.H j k x+U.H j k x)) μ:=plate_weak_energy_integrable hA
  have hEB:Integrable (plateWeakEnergy σ τ (fun j x=>T.G j x-U.G j x)
    (fun j k x=>T.H j k x-U.H j k x)) μ:=plate_weak_energy_integrable hB
  have hET:Integrable (plateWeakEnergy σ τ T.G T.H) μ:=plate_weak_energy_integrable T.weak
  have hEU:Integrable (plateWeakEnergy σ τ U.G U.H) μ:=plate_weak_energy_integrable U.weak
  have H: (∫x in actualOriginBall d,plateWeakEnergy σ τ
    (fun j x=>T.G j x+U.G j x) (fun j k x=>T.H j k x+U.H j k x) x)+
    (∫x in actualOriginBall d,plateWeakEnergy σ τ
    (fun j x=>T.G j x-U.G j x) (fun j k x=>T.H j k x-U.H j k x) x)=
    2*T.energy σ τ+2*U.energy σ τ:=by
    unfold PlateBallNormalizedTrial.energy
    rw [←integral_add hEA hEB,←integral_const_mul,←integral_const_mul,
      ←integral_add (hET.const_mul 2) (hEU.const_mul 2)]
    exact integral_congr_ae (Eventually.of_forall (fun x=>plate_weakEnergy_parallelogram σ τ x T.G U.G T.H U.H))
  change ω*_≤_ at hLow
  have hMP:=congrArg (fun z:ℝ=>ω*z) hP
  change _≤2*(T.energy σ τ-ω)+2*(U.energy σ τ-ω)+ω*_ 
  linarith only [H,hMP,hLow]

#print axioms plate_ball_integrated_coercive
#print axioms plate_ball_trial_diff_energy
end
end ChasmanFreePlate
