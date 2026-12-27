import ChasmanActualBallGraphClosed

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology BigOperators ENNReal InnerProductSpace
set_option maxHeartbeats 1800000

lemma plate_L2_pair_tendsto {X:Type*}[MeasurableSpace X]{μ:Measure X}
    (F G:ℕ→X→ℝ)(hF:∀n,MemLp (F n) 2 μ)(hG:∀n,MemLp (G n) 2 μ)
    (u v:Lp ℝ 2 μ)
    (h1:Tendsto (fun n=>(hF n).toLp (F n)) atTop (𝓝 u))
    (h2:Tendsto (fun n=>(hG n).toLp (G n)) atTop (𝓝 v)):
    Tendsto (fun n=>∫x,F n x*G n x ∂μ) atTop (𝓝 (∫x,u x*v x ∂μ)):=by
  have H:Tendsto (fun n=>⟪(hF n).toLp (F n),(hG n).toLp (G n)⟫_ℝ) atTop (𝓝 ⟪u,v⟫_ℝ):=h1.inner h2
  simp_rw [plate_L2_inner_integral] at H
  rw [←plate_L2_self_toLp u,←plate_L2_self_toLp v,plate_L2_inner_integral] at H
  exact H

lemma plate_weak_energy_integral_expand {d:ℕ}{σ τ:ℝ}
    {F:(Fin d→ℝ)→ℝ}{G:Fin d→(Fin d→ℝ)→ℝ}{H:Fin d→Fin d→(Fin d→ℝ)→ℝ}
    (hH:PlateWeakH2 (actualOriginBall d) F G H):
    (∫x in actualOriginBall d,plateWeakEnergy σ τ G H x)=
    (1-σ)*(∑j,∑k,∫x in actualOriginBall d,(H j k x)^2)+
    σ*(∑j,∑k,∫x in actualOriginBall d,H j j x*H k k x)+
    τ*(∑j,∫x in actualOriginBall d,(G j x)^2):=by
  let μ:=volume.restrict (actualOriginBall d)
  have HA:Integrable (fun x=>∑j,∑k,H j k x^2) μ:=by
    convert integrable_finset_sum' Finset.univ (fun j _=>integrable_finset_sum' Finset.univ
      (fun k _=>(hH.2.2.1 j k).integrable_sq)) using 1
    funext x;simp only [Finset.sum_apply,Pi.mul_apply]
  have HB:Integrable (fun x=>∑j,∑k,H j j x*H k k x) μ:=by
    convert integrable_finset_sum' Finset.univ (fun j _=>integrable_finset_sum' Finset.univ
      (fun k _=>(hH.2.2.1 j j).integrable_mul (hH.2.2.1 k k))) using 1
    funext x;simp only [Finset.sum_apply,Pi.mul_apply]
  have HC:Integrable (fun x=>∑j,G j x^2) μ:=by
    convert integrable_finset_sum' Finset.univ (fun j _=>(hH.2.1 j).integrable_sq) using 1
    funext x;simp only [Finset.sum_apply,Pi.mul_apply]
  have E:(plateWeakEnergy σ τ G H)=(fun x=>
      (1-σ)*(∑j,∑k,H j k x^2)+σ*(∑j,∑k,H j j x*H k k x)+τ*(∑j,G j x^2)):=by
    funext x;unfold plateWeakEnergy
    rw [pow_two,Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  rw [E]
  change (∫x,((fun x:Fin d→ℝ=>(1-σ)*(∑j,∑k,H j k x^2))+
    (fun x=>σ*(∑j,∑k,H j j x*H k k x))) x+(fun x=>τ*(∑j,G j x^2)) x ∂μ)=_
  rw [integral_add ((HA.const_mul _).add (HB.const_mul _)) (HC.const_mul _)]
  simp only [Pi.add_apply]
  rw [integral_add (HA.const_mul _) (HB.const_mul _),integral_const_mul,integral_const_mul,integral_const_mul]
  have HA':(∫x,∑j,∑k,H j k x^2 ∂μ)=∑j,∑k,∫x,H j k x^2 ∂μ:=by
    rw [integral_finset_sum _ (fun j _=>integrable_finset_sum _ (fun k _=>(hH.2.2.1 j k).integrable_sq))]
    exact Finset.sum_congr rfl (fun j _=>integral_finset_sum _ (fun k _=>(hH.2.2.1 j k).integrable_sq))
  have HB':(∫x,∑j,∑k,H j j x*H k k x ∂μ)=∑j,∑k,∫x,H j j x*H k k x ∂μ:=by
    change (∫x,∑j,∑k,(H j j*H k k) x ∂μ)=∑j,∑k,∫x,(H j j*H k k) x ∂μ
    rw [integral_finset_sum _ (fun j _=>integrable_finset_sum _ (fun k _=>(hH.2.2.1 j j).integrable_mul (hH.2.2.1 k k)))]
    exact Finset.sum_congr rfl (fun j _=>integral_finset_sum _ (fun k _=>(hH.2.2.1 j j).integrable_mul (hH.2.2.1 k k)))
  rw [HA',HB',integral_finset_sum _ (fun j _=>(hH.2.1 j).integrable_sq)]

theorem plate_ball_energy_tendsto {d:ℕ}(σ τ:ℝ)(T:ℕ→PlateBallNormalizedTrial d)
    (U:PlateBallNormalizedTrial d)
    (u:Fin d→Lp ℝ 2 (volume.restrict (actualOriginBall d)))
    (v:Fin d→Fin d→Lp ℝ 2 (volume.restrict (actualOriginBall d)))
    (hU:∀j,U.G j=⇑(u j))(hV:∀j k,U.H j k=⇑(v j k))
    (hG:∀j,Tendsto (fun n=>((T n).weak.2.1 j).toLp ((T n).G j)) atTop (𝓝 (u j)))
    (hH:∀j k,Tendsto (fun n=>((T n).weak.2.2.1 j k).toLp ((T n).H j k)) atTop (𝓝 (v j k))):
    Tendsto (fun n=>(T n).energy σ τ) atTop (𝓝 (U.energy σ τ)):=by
  have HG(j:Fin d):Tendsto (fun n=>∫x in actualOriginBall d,(T n).G j x^2) atTop
      (𝓝 (∫x in actualOriginBall d,U.G j x^2)):=by
    rw [hU j]
    exact plate_L2_mass_tendsto _ (fun n=>(T n).weak.2.1 j) (u j) (hG j)
  have HH(j k:Fin d):Tendsto (fun n=>∫x in actualOriginBall d,(T n).H j k x^2) atTop
      (𝓝 (∫x in actualOriginBall d,U.H j k x^2)):=by
    rw [hV j k]
    exact plate_L2_mass_tendsto _ (fun n=>(T n).weak.2.2.1 j k) (v j k) (hH j k)
  have HT(j k:Fin d):Tendsto (fun n=>∫x in actualOriginBall d,(T n).H j j x*(T n).H k k x) atTop
      (𝓝 (∫x in actualOriginBall d,U.H j j x*U.H k k x)):=by
    rw [hV j j,hV k k]
    exact plate_L2_pair_tendsto _ _ (fun n=>(T n).weak.2.2.1 j j) (fun n=>(T n).weak.2.2.1 k k)
      (v j j) (v k k) (hH j j) (hH k k)
  have HE:=((tendsto_const_nhds (x:=1-σ)).mul
      (tendsto_finset_sum (Finset.univ:Finset (Fin d)) (fun j _=>tendsto_finset_sum (Finset.univ:Finset (Fin d)) (fun k _=>HH j k)))).add
      ((tendsto_const_nhds (x:=σ)).mul (tendsto_finset_sum (Finset.univ:Finset (Fin d)) (fun j _=>tendsto_finset_sum (Finset.univ:Finset (Fin d)) (fun k _=>HT j k))))
  have E:=HE.add ((tendsto_const_nhds (x:=τ)).mul (tendsto_finset_sum (Finset.univ:Finset (Fin d)) (fun j _=>HG j)))
  unfold PlateBallNormalizedTrial.energy
  simp_rw [plate_weak_energy_integral_expand (T _).weak,plate_weak_energy_integral_expand U.weak]
  exact E

#print axioms plate_L2_pair_tendsto
#print axioms plate_ball_energy_tendsto
end
end ChasmanFreePlate
