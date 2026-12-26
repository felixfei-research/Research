import ChasmanActualBallRadialMeasure

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory Metric
open scoped BigOperators Topology
set_option maxHeartbeats 2500000

def actualCoordinatePerm {d:ℕ} (e:Equiv.Perm (Fin d)) :
    (Fin d→ℝ) ≃ᵐ (Fin d→ℝ):=MeasurableEquiv.piCongrLeft (fun _=>ℝ) e

theorem actual_perm_apply {d:ℕ} (e:Equiv.Perm (Fin d)) (x:Fin d→ℝ) (i:Fin d):
    actualCoordinatePerm e x (e i)=x i:=by
  exact MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ : Fin d=>ℝ) e x i

theorem actual_radius_perm {d:ℕ} (e:Equiv.Perm (Fin d)) (x:Fin d→ℝ):
    actualRadius (actualCoordinatePerm e x)=actualRadius x:=by
  unfold actualRadius
  apply congrArg Real.sqrt
  rw [← Equiv.sum_comp e (fun i=>(actualCoordinatePerm e x i)^2)]
  simp_rw [actual_perm_apply]

theorem actual_ball_integral_perm {d:ℕ} (e:Equiv.Perm (Fin d)) (f:(Fin d→ℝ)→ℝ):
    (∫ x in actualOriginBall d,f (actualCoordinatePerm e x))=(∫ x in actualOriginBall d,f x):=by
  have hp:=volume_measurePreserving_piCongrLeft (fun _ : Fin d=>ℝ) e
  have E:(actualCoordinatePerm e) ⁻¹' actualOriginBall d=actualOriginBall d:=by
    ext x
    simp [actualOriginBall,actualCenteredUnitBall,actual_radius_perm]
  have H:=hp.setIntegral_preimage_emb (actualCoordinatePerm e).measurableEmbedding f (actualOriginBall d)
  change (∫ x in (actualCoordinatePerm e) ⁻¹' actualOriginBall d,f (actualCoordinatePerm e x))=_ at H
  rwa [E] at H

theorem actual_ball_integral_neg {d:ℕ} (f:(Fin d→ℝ)→ℝ):
    (∫ x in actualOriginBall d,f (-x))=(∫ x in actualOriginBall d,f x):=by
  have hp:=Measure.measurePreserving_neg (volume:Measure (Fin d→ℝ))
  have E:(fun x:Fin d→ℝ=> -x) ⁻¹' actualOriginBall d=actualOriginBall d:=by
    ext x
    simp [actualOriginBall,actualCenteredUnitBall,actual_radius_neg]
  have H:=hp.setIntegral_preimage_emb (MeasurableEquiv.neg (Fin d→ℝ)).measurableEmbedding f (actualOriginBall d)
  rwa [E] at H

theorem actual_ball_coordinate_mean {d:ℕ} (i:Fin d):
    (∫ x in actualOriginBall d,x i)=0:=by
  have H:=actual_ball_integral_neg (fun x:Fin d→ℝ=>x i)
  simp only [Pi.neg_apply,integral_neg] at H
  linarith only [H]

theorem actual_ball_radius_sq_integral {d:ℕ} (hd:0<d):
    (∫ x in actualOriginBall d,(actualRadius x)^2)=(d:ℝ)*actualBallVolume d/((d:ℝ)+2):=by
  rw [actual_radial_ball_integral hd (fun r:ℝ=>r^2) (by fun_prop)]
  unfold actualRadialDensity
  have E:(fun r:ℝ=>(d:ℝ)*actualBallVolume d*r^(d-1)*r^2)=
      (fun r:ℝ=>(d:ℝ)*actualBallVolume d*r^(d+1)):=by
    funext r
    rw [mul_assoc,←pow_add,show d-1+2=d+1 by omega]
  rw [E,← intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_const_mul,integral_pow]
  simp [Nat.cast_add,add_assoc]
  ring

private lemma actual_coord_sq_integrable {d:ℕ} (i:Fin d):
    IntegrableOn (fun x:Fin d→ℝ=>(x i)^2) (actualOriginBall d) volume:=
  ((continuous_apply i).pow 2).continuousOn.integrableOn_compact
    (actual_originBall_bounded d).isCompact_closure |>.mono_set subset_closure

theorem actual_ball_coordinate_sq_integral {d:ℕ} (hd:0<d) (i:Fin d):
    (∫ x in actualOriginBall d,(x i)^2)=actualBallVolume d/((d:ℝ)+2):=by
  have hEq(j:Fin d):(∫ x in actualOriginBall d,(x j)^2)=(∫ x in actualOriginBall d,(x i)^2):=by
    let e:=Equiv.swap i j
    have H:=actual_ball_integral_perm e (fun x:Fin d→ℝ=>(x j)^2)
    have E:∀ x:Fin d→ℝ,actualCoordinatePerm e x j=x i:=by
      intro x
      have hh:=actual_perm_apply e x i
      simpa [e] using hh
    simp only [E] at H
    exact H.symm
  have Hsum:
      (∫ x in actualOriginBall d,(actualRadius x)^2)=
      ∑ j:Fin d,(∫ x in actualOriginBall d,(x j)^2):=by
    simp_rw [actual_radius_sq]
    exact integral_finset_sum _ (fun j _=>actual_coord_sq_integrable j)
  rw [actual_ball_radius_sq_integral hd] at Hsum
  simp_rw [hEq] at Hsum
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at Hsum
  have hdp:(0:ℝ)<d:=by exact_mod_cast hd
  apply (mul_left_cancel₀ hdp.ne' : (d:ℝ)*_=(d:ℝ)*_→_)
  rw [← Hsum]
  ring

private theorem continuous_plateBounded_on_compact {d:ℕ} (F:(Fin d→ℝ)→ℝ) (hF:Continuous F)
    (K:Set (Fin d→ℝ)) (hK:IsCompact K):
    PlateBounded (volume.restrict K) F:=by
  obtain ⟨C,hC⟩:=hK.exists_bound_of_continuousOn hF.continuousOn
  refine ⟨hF.measurable.aestronglyMeasurable,max 0 C,le_max_left _ _,?_⟩
  filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with x hx
  exact (hC x hx).trans (le_max_right _ _)

/-- Actual affine coordinate member of the weak H² domain, with its
literal constant gradient and zero Hessian. -/
theorem actual_ball_affine_weak_H2 {d:ℕ} (hd:2≤d) (i:Fin d):
    PlateWeakH2 (actualOriginBall d) (fun x=>x i) (fun j _=>actualDelta i j)
      (fun _ _ _=>0):=by
  let μ:Measure (Fin d→ℝ):=volume.restrict (actualOriginBall d)
  letI:IsFiniteMeasure μ:=⟨by
    dsimp [μ];rw [Measure.restrict_apply_univ];exact (actual_ball_measure_finite d).lt_top⟩
  have hLp:MemLp (fun x:Fin d→ℝ=>x i) 2 μ:=
    (memLp_two_iff_integrable_sq ((continuous_apply i).measurable.aestronglyMeasurable : AEStronglyMeasurable (fun x:Fin d→ℝ=>x i) μ)).2
      (actual_coord_sq_integrable i)
  refine ⟨hLp,?_,?_,?_,?_⟩
  · intro j
    exact memLp_const _
  · intro j k
    exact memLp_const _
  · intro j
    apply PlateWeakPartial.on_domain
    apply actual_weak_of_coordinate_fields hd j _ _ (0:Fin d→ℝ)
    · exact continuous_plateBounded_on_compact _ (continuous_apply i)
    · exact continuous_plateBounded_on_compact _ continuous_const
    · intro x _
      exact actual_coordinate_deriv x i j
  · intro j k
    apply PlateWeakPartial.on_domain
    apply actual_weak_of_coordinate_fields hd k _ _ (0:Fin d→ℝ)
    · exact continuous_plateBounded_on_compact _ continuous_const
    · exact continuous_plateBounded_on_compact _ continuous_const
    · intro x _; exact hasDerivAt_const 0 _

/-- Genuine affine coordinate Rayleigh bound on the actual Lebesgue
unit ball, not a supplied polar volume/second moment identity. -/
theorem actual_ball_variational_affine_bound {d:ℕ} (hd:2≤d) {σ τ:ℝ}
    (hτ:0≤τ) (hσ:σ<1) (hσ':0<1+((d:ℝ)-1)*σ):
    plateFirstRayleigh (actualOriginBall d) σ τ≤τ*((d:ℝ)+2):=by
  let i:Fin d:=⟨0,by omega⟩
  have hH:=actual_ball_affine_weak_H2 hd i
  have hmass:=actual_ball_coordinate_sq_integral (by omega : 0<d) i
  have hmasspos:0<(∫ x in actualOriginBall d,(x i)^2):=by
    rw [hmass]
    exact div_pos (actual_ball_volume_positive d) (by positivity)
  have hE:(fun x:Fin d→ℝ=>plateWeakEnergy σ τ (fun j _=>actualDelta i j) (fun _ _ _=>0) x)=
      fun _=>τ:=by
    funext x
    simp [plateWeakEnergy,actual_delta_sum_sq]
  have H:=plate_first_rayleigh_lower (actualOriginBall d) hτ hσ hσ'
    (fun x=>x i) (fun j _=>actualDelta i j) (fun _ _ _=>0) hH (actual_ball_coordinate_mean i)
  rw [hE,setIntegral_const,smul_eq_mul] at H
  have H' := (le_div_iff₀ hmasspos).2 H
  rw [hmass] at H'
  change plateFirstRayleigh (actualOriginBall d) σ τ≤
    actualBallVolume d*τ/(actualBallVolume d/((d:ℝ)+2)) at H'
  convert H' using 1
  field_simp [(actual_ball_volume_positive d).ne',show (d:ℝ)+2≠0 by positivity]
  <;> ring

#print axioms actual_ball_coordinate_sq_integral
#print axioms actual_ball_affine_weak_H2
#print axioms actual_ball_variational_affine_bound
end
end ChasmanFreePlate
