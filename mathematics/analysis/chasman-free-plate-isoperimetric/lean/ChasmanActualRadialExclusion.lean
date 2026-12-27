import ChasmanRadialMeanZeroDensity

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 3500000

/-- A true L² weakly differentiable, mean-zero radial function on the
literal ball has gradient energy at least 2(d+2) times its mass. This
does not assume a radial weak derivative, smooth radial profile, any
angular decomposition or any classical Neumann eigenvalue. -/
theorem plate_actual_ball_radial_gradient_gap {d:ℕ}(hd:2≤d)
    (F:(Fin d→ℝ)→ℝ)(G:Fin d→(Fin d→ℝ)→ℝ)
    (hF:MemLp F 2 (volume.restrict (actualOriginBall d)))
    (hG:∀j,MemLp (G j) 2 (volume.restrict (actualOriginBall d)))
    (hW:∀j,PlateWeakPartialOn (actualOriginBall d) j F (G j))
    (hMean:(∫x in actualOriginBall d,F x)=0)
    (f:ℝ→ℝ)(hf:Measurable f)
    (hRad:F=ᵐ[volume.restrict (actualOriginBall d)] (fun x=>f (actualRadius x))):
    2*((d:ℝ)+2)*(∫x in actualOriginBall d,F x^2)≤
      ∑j,∫x in actualOriginBall d,(G j x)^2:=by
  let μ:=volume.restrict (actualOriginBall d)
  let ν:=actualRadialBallMeasure d
  let E:=∫x,F x^2 ∂μ
  let D:=∑j,∫x,(G j x)^2 ∂μ
  have hMap:Measure.map actualRadius μ=ν:=actual_radial_measure_pushforward (by omega)
  have hp:MeasurePreserving actualRadius μ ν:=⟨actual_radius_continuous.measurable,hMap⟩
  have hfL:MemLp f 2 ν:=by
    rw [←hMap,memLp_map_measure_iff hf.aestronglyMeasurable actual_radius_continuous.measurable.aemeasurable]
    exact (memLp_congr_ae hRad).mp hF
  have hfmean:(∫r,f r ∂ν)=0:=by
    rw [←hMap,integral_map actual_radius_continuous.measurable.aemeasurable hf.aestronglyMeasurable]
    exact (integral_congr_ae hRad.symm).trans hMean
  choose g hgC hgL hgS hgM hgErr using fun n:ℕ=>plate_radial_meanzero_probe_approx (by omega:0<d)
    f hfL hfmean (ε:=1/((n:ℝ)+1)) (by positivity)
  let H(n:ℕ)(x:Fin d→ℝ):ℝ:=g n (actualRadius x)
  have hHL(n:ℕ):MemLp (H n) 2 μ:=(hgL n).comp_measurePreserving hp
  have hErr(n:ℕ):(∫x,(F x-H n x)^2 ∂μ)≤1/((n:ℝ)+1):=by
    have H1:(∫x,(F x-H n x)^2 ∂μ)=(∫x,(f (actualRadius x)-g n (actualRadius x))^2 ∂μ):=
      integral_congr_ae (hRad.mono (fun x hx=>by change (F x-H n x)^2=(f (actualRadius x)-g n (actualRadius x))^2;rw [hx]))
    rw [H1,←integral_map actual_radius_continuous.measurable.aemeasurable ((hf.sub (hgC n).measurable).pow_const 2).aestronglyMeasurable,hMap]
    exact hgErr n
  have hDlim:Tendsto (fun n=>dist ((hHL n).toLp (H n)) (hF.toLp F)) atTop (𝓝 (0:ℝ)):=by
    have H1:Tendsto (fun n=>dist ((hHL n).toLp (H n)) (hF.toLp F)^2) atTop (𝓝 0):=by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat
      · exact fun n=>sq_nonneg _
      · intro n
        change dist ((hHL n).toLp (H n)) (hF.toLp F)^2≤1/((n:ℝ)+1)
        rw [dist_comm,plate_memLp_dist_sq hF (hHL n)];exact hErr n
    have HH:=Real.continuous_sqrt.continuousAt.tendsto.comp H1
    change Tendsto (fun n=>Real.sqrt (dist ((hHL n).toLp (H n)) (hF.toLp F)^2)) atTop (𝓝 (Real.sqrt 0)) at HH
    have Heq:(fun n=>Real.sqrt (dist ((hHL n).toLp (H n)) (hF.toLp F)^2))=(fun n=>dist ((hHL n).toLp (H n)) (hF.toLp F)):=funext (fun n=>Real.sqrt_sq dist_nonneg)
    rwa [Heq,Real.sqrt_zero] at HH
  have hHLim:Tendsto (fun n=>(hHL n).toLp (H n)) atTop (𝓝 (hF.toLp F)):=
    tendsto_iff_dist_tendsto_zero.mpr hDlim
  have hPL:=plate_L2_test_tendsto H hHL (hF.toLp F) hHLim F hF
  have hPL':Tendsto (fun n=>∫x,F x*H n x ∂μ) atTop (𝓝 E):=by
    have H1:(∫x,hF.toLp F x*F x ∂μ)=E:=by
      apply integral_congr_ae
      filter_upwards [hF.coeFn_toLp] with x hx
      change hF.toLp F x*F x=F x^2
      rw [hx,pow_two]
    rw [H1] at hPL
    simpa only [mul_comm] using hPL
  have hML:=plate_L2_mass_tendsto H hHL (hF.toLp F) hHLim
  have hML':Tendsto (fun n=>∫x,H n x^2 ∂μ) atTop (𝓝 E):=by
    have H1:(∫x,(hF.toLp F x)^2 ∂μ)=E:=by
      exact integral_congr_ae (hF.coeFn_toLp.mono (fun x hx=>by change (hF.toLp F x)^2=F x^2;rw [hx]))
    rwa [H1] at hML
  have hProbe(n:ℕ):(∫x,F x*H n x ∂μ)^2≤D*((∫x,H n x^2 ∂μ)/(2*((d:ℝ)+2))):=by
    obtain ⟨a,b,ha,hb,hBelow,hAbove⟩:=hgS n
    have HMean:(∫r in Ioc (0:ℝ) 1,plateRadialWeight d r*g n r)=0:=by
      have H1:(∫x,H n x ∂μ)=0:=by
        unfold H
        rw [←integral_map actual_radius_continuous.measurable.aemeasurable (hgC n).aestronglyMeasurable,hMap]
        exact hgM n
      show _=0
      change (∫x in actualOriginBall d,g n (actualRadius x))=0 at H1
      rw [actual_radial_ball_integral (by omega:0<d) (g n) (hgC n).measurable] at H1
      unfold actualRadialDensity at H1
      have E1:(fun r:ℝ=>(d:ℝ)*actualBallVolume d*r^(d-1)*g n r)=
        (fun r=>((d:ℝ)*actualBallVolume d)*(plateRadialWeight d r*g n r)):=by funext r;unfold plateRadialWeight;ring
      rw [E1,integral_const_mul] at H1
      exact (mul_eq_zero.mp H1).resolve_left (mul_pos (by positivity) (actual_ball_volume_positive d)).ne'
    exact plate_weak_ball_radial_probe_dual hd F G hF hG hW (g n) (hgC n) ha hb hBelow hAbove HMean
  have HT:=le_of_tendsto_of_tendsto (hPL'.pow 2)
    ((tendsto_const_nhds (x:=D)).mul (hML'.div_const (2*((d:ℝ)+2))))
    (Eventually.of_forall hProbe)
  change E^2≤D*(E/(2*((d:ℝ)+2))) at HT
  have hE:0≤E:=integral_nonneg (fun _=>sq_nonneg _)
  have hD:0≤D:=Finset.sum_nonneg (fun j _=>integral_nonneg (fun _=>sq_nonneg _))
  change 2*((d:ℝ)+2)*E≤D
  rcases eq_or_lt_of_le hE with h0|hp
  · rw [←h0,mul_zero];exact hD
  · have H:= (le_div_iff₀ (show 0<2*((d:ℝ)+2) by positivity)).mp
        (show E^2≤(D*E)/(2*((d:ℝ)+2)) by rwa [mul_div_assoc])
    apply le_of_mul_le_mul_right _ hp
    nlinarith only [H]

/-- No actual normalized first Rayleigh minimizer can be radial, even
up to almost-everywhere equality with an arbitrary measurable profile. -/
theorem plate_actual_first_minimizer_not_radial {d:ℕ}(hd:2≤d){σ τ:ℝ}
    (hτ:0<τ)(hσ:σ<1)(hσ':0<1+((d:ℝ)-1)*σ)
    (T:PlateBallNormalizedTrial d)
    (hE:T.energy σ τ=plateFirstRayleigh (actualOriginBall d) σ τ):
    ¬∃(f:ℝ→ℝ),Measurable f∧T.F=ᵐ[volume.restrict (actualOriginBall d)] (fun x=>f (actualRadius x)):=by
  rintro ⟨f,hf,hRad⟩
  have H:=plate_actual_ball_radial_gradient_gap hd T.F T.G T.weak.1 T.weak.2.1 T.weak.2.2.2.1 T.mean f hf hRad
  rw [T.mass,mul_one] at H
  have HC:=plate_ball_integrated_coercive hτ.le hσ hσ' T.weak
  have hC:0≤min (1-σ) (1+((d:ℝ)-1)*σ):=(lt_min (sub_pos.mpr hσ) hσ').le
  have hH:0≤min (1-σ) (1+((d:ℝ)-1)*σ)*(∑j,∑k,∫x in actualOriginBall d,(T.H j k x)^2):=
    mul_nonneg hC (Finset.sum_nonneg (fun j _=>Finset.sum_nonneg (fun k _=>integral_nonneg (fun _=>sq_nonneg _))))
  have hAff:=actual_ball_variational_affine_bound hd hτ.le hσ hσ'
  change _≤T.energy σ τ at HC
  rw [hE] at HC
  have HH:=mul_le_mul_of_nonneg_left H hτ.le
  nlinarith only [HC,hH,hAff,HH,mul_pos hτ (show 0<(d:ℝ)+2 by positivity)]

#print axioms plate_actual_ball_radial_gradient_gap
#print axioms plate_actual_first_minimizer_not_radial
end
end ChasmanFreePlate
