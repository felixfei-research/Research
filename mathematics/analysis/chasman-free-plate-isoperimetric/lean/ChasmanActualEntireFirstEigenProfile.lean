import ChasmanActualAllDiagonalRegularModes

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 1200000

theorem plate_measurable_normalized_trial_with_ae {d:ℕ}(T:PlateBallNormalizedTrial d):
    ∃U:PlateBallNormalizedTrial d,U.F=ᵐ[volume.restrict (actualOriginBall d)] T.F∧Measurable U.F∧(∀j,Measurable (U.G j))∧
      (∀j k,Measurable (U.H j k))∧(∀σ τ,U.energy σ τ=T.energy σ τ):=by
  let μ:=volume.restrict (actualOriginBall d)
  let F:=T.weak.1.toLp T.F
  let G(j:Fin d):Lp ℝ 2 μ:=(T.weak.2.1 j).toLp (T.G j)
  let H(j k:Fin d):Lp ℝ 2 μ:=(T.weak.2.2.1 j k).toLp (T.H j k)
  have hFA:(⇑F)=ᵐ[μ] T.F:=T.weak.1.coeFn_toLp
  have hGA(j:Fin d):(⇑(G j))=ᵐ[μ] T.G j:=(T.weak.2.1 j).coeFn_toLp
  have hHA(j k:Fin d):(⇑(H j k))=ᵐ[μ] T.H j k:=(T.weak.2.2.1 j k).coeFn_toLp
  have hW:PlateWeakH2 (actualOriginBall d) (⇑F) (fun j=>⇑(G j)) (fun j k=>⇑(H j k)):=by
    exact ⟨Lp.memLp F,fun j=>Lp.memLp (G j),fun j k=>Lp.memLp (H j k),
      fun j=>plate_weak_partial_ae_congr j (T.weak.2.2.2.1 j) hFA.symm (hGA j).symm,
      fun j k=>plate_weak_partial_ae_congr k (T.weak.2.2.2.2 j k) (hGA j).symm (hHA j k).symm⟩
  have hm:(∫x in actualOriginBall d,F x)=0:=(integral_congr_ae hFA).trans T.mean
  have hmass:(∫x in actualOriginBall d,(F x)^2)=1:=(integral_congr_ae (hFA.mono (fun _ hx=>by rw [hx]))).trans T.mass
  refine ⟨⟨⇑F,fun j=>⇑(G j),fun j k=>⇑(H j k),hW,hm,hmass⟩,hFA,
    (Lp.stronglyMeasurable F).measurable,fun j=>(Lp.stronglyMeasurable (G j)).measurable,
    fun j k=>(Lp.stronglyMeasurable (H j k)).measurable,?_⟩
  intro σ τ
  change (∫x in actualOriginBall d,plateWeakEnergy σ τ (fun j=>⇑(G j)) (fun j k=>⇑(H j k)) x)=
    ∫x in actualOriginBall d,plateWeakEnergy σ τ T.G T.H x
  rw [plate_weak_energy_integral_expand hW,plate_weak_energy_integral_expand T.weak]
  have EG(j:Fin d):(∫x in actualOriginBall d,(G j x)^2)=∫x in actualOriginBall d,(T.G j x)^2:=
    integral_congr_ae ((hGA j).mono (fun x hx=>by change (G j x)^2=(T.G j x)^2;rw [hx]))
  have EH(j k:Fin d):(∫x in actualOriginBall d,(H j k x)^2)=∫x in actualOriginBall d,(T.H j k x)^2:=
    integral_congr_ae ((hHA j k).mono (fun x hx=>by change (H j k x)^2=(T.H j k x)^2;rw [hx]))
  have ET(j k:Fin d):(∫x in actualOriginBall d,H j j x*H k k x)=∫x in actualOriginBall d,T.H j j x*T.H k k x:=
    integral_congr_ae (((hHA j j).and (hHA k k)).mono (fun x ⟨hx,hy⟩=>by change H j j x*H k k x=T.H j j x*T.H k k x;rw [hx,hy]))
  simp_rw [EG,EH,ET]

/-- Every actual normalized first minimizer, even with merely AE
measurable representatives, has the common explicit radial profile. -/
theorem plate_actual_entire_normalized_first_common_profile {d:ℕ}(hd:2≤d){σ τ:ℝ}
    (hτ:0<τ)(hσlo:-1/((d:ℝ)-1)<σ)(hσhi:σ<1)
    (T:PlateBallNormalizedTrial d)(hMin:T.energy σ τ=plateFirstRayleigh (actualOriginBall d) σ τ):
    ∃c:Fin d→ℝ,T.F=ᵐ[volume.restrict (actualOriginBall d)]
      (fun x=>∑i,c i*actualRadialTrial (explicitBallRho d (actualBallFrequency d σ τ) τ σ) x i):=by
  obtain ⟨S,hST,hF,hG,hH,hE⟩:=plate_measurable_normalized_trial_with_ae T
  obtain ⟨c,hR⟩:=plate_actual_entire_measurable_first_common_profile hd hτ hσlo hσhi S
    ((hE σ τ).trans hMin) hF hG hH
  exact ⟨c,hST.symm.trans hR⟩

/-- Every nonzero first positive variational eigenfunction on the
actual weak H² graph is in the common degree-one sector; normalization
is removed exactly. -/
theorem plate_actual_entire_first_common_profile {d:ℕ}(hd:2≤d){σ τ:ℝ}
    (hτ:0<τ)(hσlo:-1/((d:ℝ)-1)<σ)(hσhi:σ<1)
    {F:(Fin d→ℝ)→ℝ}{G:Fin d→(Fin d→ℝ)→ℝ}{H:Fin d→Fin d→(Fin d→ℝ)→ℝ}
    (hW:PlateWeakH2 (actualOriginBall d) F G H)
    (hM:(∫x in actualOriginBall d,F x)=0)
    (hE:(∫x in actualOriginBall d,plateWeakEnergy σ τ G H x)=
      plateFirstRayleigh (actualOriginBall d) σ τ*(∫x in actualOriginBall d,F x^2)):
    ∃c:Fin d→ℝ,F=ᵐ[volume.restrict (actualOriginBall d)]
      (fun x=>∑i,c i*actualRadialTrial (explicitBallRho d (actualBallFrequency d σ τ) τ σ) x i):=by
  let μ:=volume.restrict (actualOriginBall d)
  let m:=∫x,F x^2 ∂μ
  have hm:0≤m:=integral_nonneg (fun _=>sq_nonneg _)
  by_cases hm0:m=0
  · refine ⟨fun _=>0,?_⟩
    have Z:=plate_ball_mass_zero_ae hW.1 hm0
    filter_upwards [Z] with x hx
    simp [show F x=0 from hx]
  have hmP:0<m:=lt_of_le_of_ne hm (Ne.symm hm0)
  let a:ℝ:=(Real.sqrt m)⁻¹
  have ha:a≠0:=inv_ne_zero (Real.sqrt_pos.2 hmP).ne'
  have hNorm:a^2*m=1:=by unfold a;rw [inv_pow,Real.sq_sqrt hm,inv_mul_cancel₀ hm0]
  have hMass:(∫x,(a*F x)^2 ∂μ)=1:=by simp only [mul_pow,integral_const_mul];exact hNorm
  let T:PlateBallNormalizedTrial d:=⟨fun x=>a*F x,fun j x=>a*G j x,fun j k x=>a*H j k x,
    plate_weakH2_const_mul a hW,by rw [integral_const_mul,hM,mul_zero],hMass⟩
  have hMin:T.energy σ τ=plateFirstRayleigh (actualOriginBall d) σ τ:=by
    unfold PlateBallNormalizedTrial.energy T
    rw [plate_weakEnergy_scale,integral_const_mul,hE]
    change a^2*(plateFirstRayleigh (actualOriginBall d) σ τ*m)=_
    rw [←mul_left_comm (plateFirstRayleigh (actualOriginBall d) σ τ),hNorm,mul_one]
  obtain ⟨c,hC⟩:=plate_actual_entire_normalized_first_common_profile hd hτ hσlo hσhi T hMin
  refine ⟨fun i=>c i/a,?_⟩
  filter_upwards [hC] with x hx
  change a*F x=∑i,c i*actualRadialTrial (explicitBallRho d (actualBallFrequency d σ τ) τ σ) x i at hx
  change F x=∑i,c i/a*actualRadialTrial (explicitBallRho d (actualBallFrequency d σ τ) τ σ) x i
  have H:(∑i,c i/a*actualRadialTrial (explicitBallRho d (actualBallFrequency d σ τ) τ σ) x i)=
      a⁻¹*(∑i,c i*actualRadialTrial (explicitBallRho d (actualBallFrequency d σ τ) τ σ) x i):=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [H,←hx,←mul_assoc,inv_mul_cancel₀ ha,one_mul]

#print axioms plate_measurable_normalized_trial_with_ae
#print axioms plate_actual_entire_normalized_first_common_profile
#print axioms plate_actual_entire_first_common_profile
end
end ChasmanFreePlate
