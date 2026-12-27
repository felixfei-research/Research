import ChasmanActualEntireAngularSector

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 1500000

/-- Every individual diagonal Haar component of every actual first
normalized minimizer has the regular Bessel representation, including
the zero component. The earlier existence proof is not used as a
substitute for this universal statement. -/
theorem plate_actual_diagonal_projection_regular {d:ℕ}(hd:2≤d){σ τ:ℝ}
    (hτ:0<τ)(hσ:σ<1)(hσ':0<1+((d:ℝ)-1)*σ)
    (T:PlateBallNormalizedTrial d)(hMin:T.energy σ τ=plateFirstRayleigh (actualOriginBall d) σ τ)
    (hF:Measurable T.F)(hG:∀j,Measurable (T.G j))(hH:∀j k,Measurable (T.H j k))(i:Fin d):
    ∃u v:ℝ,plateHaarAvgF (plateEntryWeight i i) T.F=ᵐ[volume.restrict (actualOriginBall d)]
      (fun x=>actualRadialTrial (explicitUnnormalizedRho d (actualBallFrequency d σ τ) τ u v) x i):=by
  let s:=actualBallFrequency d σ τ
  let b:=s+τ
  let w:=plateEntryWeight i i
  let F:=plateHaarAvgF w T.F
  let G:=plateHaarAvgG w T.G
  let H:=plateHaarAvgH w T.H
  have hpos:=plate_actual_ball_rayleigh_positive hd hτ hσ hσ'
  obtain ⟨hs,hω⟩:=actual_ball_frequency_positive hτ hpos
  change 0<s at hs
  change s*b=plateFirstRayleigh (actualOriginBall d) σ τ at hω
  have hsD:s<(d:ℝ)+2:=(actual_ball_parameter_budget hd hτ hs hω.symm
    (actual_ball_variational_affine_bound hd hτ.le hσ hσ')).1
  have hb:0<b:=by dsimp [b];linarith
  have HP:∀r:ℝ,0 < r → r ≤ 1 → 0 < plateActualGroundMode d (-s) r:=
    fun r hr hr'=>plate_actual_helmholtz_mode_positive hs hsD hr hr'
  have HQ:∀r:ℝ,0 < r → r ≤ 1 → 0 < plateActualGroundMode d b r:=
    fun r hr _=>plate_actual_modified_mode_positive hb.le hr
  have hw:Measurable w:=plate_entry_meas i i
  have hwb:∀R,|w R|≤(1:ℝ):=fun R=>plate_ortho_entry_abs_le R i i
  have hW:PlateWeakH2 (actualOriginBall d) F G H:=plate_haar_average_weakH2 w hw zero_le_one hwb T.weak hF hG hH
  have hM:=plate_haar_average_mean_zero w hw zero_le_one hwb T.weak hF hG hH T.mean
  have hEig:=plate_haar_average_first_eigen hτ.le hσ hσ' T hMin w hw zero_le_one hwb hF hG hH
  have hTr:=plate_haar_trace_commutes w hw zero_le_one hwb T.weak hF hG hH
  obtain ⟨ρ,hρ,hEq⟩:=plate_diagonal_entry_profile (by omega:0<d) hF T.weak.1 i
  obtain ⟨ζ,hζ,hζEq⟩:=plate_diagonal_entry_profile (by omega:0<d)
    (plate_trace_measurable hH) (plate_trace_hessian_memLp T.weak) i
  have J:plateTraceH H=ᵐ[volume.restrict (actualOriginBall d)]
    (fun x=>ζ (actualRadius x)*(x i/actualRadius x)):=hTr.trans hζEq
  have K:=plate_actual_first_factor_distributions hd hτ hpos hW hM hEig
  dsimp only [] at K
  let ρU(r:ℝ):ℝ:=(b/(s+b))*ρ r+(-1/(s+b))*ζ r
  let ρV(r:ℝ):ℝ:=(s/(s+b))*ρ r+(1/(s+b))*ζ r
  have hρU:Measurable ρU:=(measurable_const.mul hρ).add (measurable_const.mul hζ)
  have hρV:Measurable ρV:=(measurable_const.mul hρ).add (measurable_const.mul hζ)
  let U:=plateHelmholtzFactor s b F H
  let V:=plateModifiedFactor s b F H
  have hUP:U=ᵐ[volume.restrict (actualOriginBall d)] (fun x=>ρU (actualRadius x)*(x i/actualRadius x)):=by
    filter_upwards [hEq,J] with x hx hJ
    change plateHelmholtzFactor s b F H x=_
    unfold plateHelmholtzFactor ρU
    rw [show F x=ρ (actualRadius x)*(x i/actualRadius x) from hx,
      show plateTraceH H x=ζ (actualRadius x)*(x i/actualRadius x) from hJ]
    ring
  have hVP:V=ᵐ[volume.restrict (actualOriginBall d)] (fun x=>ρV (actualRadius x)*(x i/actualRadius x)):=by
    filter_upwards [hEq,J] with x hx hJ
    change plateModifiedFactor s b F H x=_
    unfold plateModifiedFactor ρV
    rw [show F x=ρ (actualRadius x)*(x i/actualRadius x) from hx,
      show plateTraceH H x=ζ (actualRadius x)*(x i/actualRadius x) from hJ]
    ring
  obtain ⟨u,hU⟩:=plate_actual_single_factor_regular_physical (z:=-s) hd i K.1 hρU hUP K.2.2.2.1 HP
  obtain ⟨v,hV⟩:=plate_actual_single_factor_regular_physical (z:=b) hd i K.2.1 hρV hVP K.2.2.2.2 HQ
  refine ⟨u,v,?_⟩
  filter_upwards [hU,hV] with x hx hy
  change U x=u*actualRadialTrial (plateActualGroundMode d (-s)) x i at hx
  change V x=v*actualRadialTrial (plateActualGroundMode d b) x i at hy
  change F x=_
  rw [←K.2.2.1 x]
  change U x+V x=_
  rw [hx,hy]
  unfold actualRadialTrial explicitUnnormalizedRho plateActualGroundMode b
  ring

/-- Each individual regular projection satisfies the same normal
moment and therefore the same radial normalization. The zero
projection is represented by zero coefficient. -/
theorem plate_actual_diagonal_projection_common {d:ℕ}(hd:2≤d){σ τ:ℝ}
    (hτ:0<τ)(hσlo:-1/((d:ℝ)-1)<σ)(hσhi:σ<1)
    (T:PlateBallNormalizedTrial d)(hMin:T.energy σ τ=plateFirstRayleigh (actualOriginBall d) σ τ)
    (hF:Measurable T.F)(hG:∀j,Measurable (T.G j))(hH:∀j k,Measurable (T.H j k))(i:Fin d):
    ∃u:ℝ,plateHaarAvgF (plateEntryWeight i i) T.F=ᵐ[volume.restrict (actualOriginBall d)]
      (fun x=>u*actualRadialTrial (explicitBallRho d (actualBallFrequency d σ τ) τ σ) x i):=by
  have hd':(2:ℝ)≤(d:ℝ):=by exact_mod_cast hd
  have hm:0<(d:ℝ)-1:=by linarith
  have hσ':0<1+((d:ℝ)-1)*σ:=by
    have E:= (div_lt_iff₀ hm).mp hσlo
    linarith [mul_comm σ ((d:ℝ)-1)]
  obtain ⟨u,v,hR⟩:=plate_actual_diagonal_projection_regular hd hτ hσhi hσ' T hMin hF hG hH i
  by_cases hn:u≠0∨v≠0
  swap
  · push_neg at hn
    refine ⟨0,?_⟩
    filter_upwards [hR] with x hx
    rw [hx]
    simp [explicitUnnormalizedRho,actualRadialTrial,hn.1,hn.2]
  let w:=plateEntryWeight i i
  let F:=plateHaarAvgF w T.F
  let G:=plateHaarAvgG w T.G
  let H:=plateHaarAvgH w T.H
  have hw:Measurable w:=plate_entry_meas i i
  have hb:∀R,|w R|≤(1:ℝ):=fun R=>plate_ortho_entry_abs_le R i i
  have hW:PlateWeakH2 (actualOriginBall d) F G H:=plate_haar_average_weakH2 w hw zero_le_one hb T.weak hF hG hH
  have hM:=plate_haar_average_mean_zero w hw zero_le_one hb T.weak hF hG hH T.mean
  have hEig:=plate_haar_average_first_eigen hτ.le hσhi hσ' T hMin w hw zero_le_one hb hF hG hH
  have hEnergy:=plate_weak_first_eigen_energy hW hM hEig
  have hMom:=plate_actual_normal_moment_from_regular_degree_one_minimizer d hd hτ hσlo hσhi F G H hW hEnergy i u v hR
  obtain ⟨_,_,hv,_⟩:=plate_actual_shear_from_regular_degree_one_minimizer d hd hτ hσlo hσhi F G H hW hEnergy i u v hn hR hMom
  refine ⟨u,?_⟩
  filter_upwards [hR] with x hx
  rw [hx]
  unfold actualRadialTrial explicitUnnormalizedRho explicitBallRho
  rw [hv]
  ring

/-- Every measurable normalized first variational member on the
physical ball is an actual linear combination of the d coordinates
of a single common explicit degree-one regular Bessel profile. -/
theorem plate_actual_entire_measurable_first_common_profile {d:ℕ}(hd:2≤d){σ τ:ℝ}
    (hτ:0<τ)(hσlo:-1/((d:ℝ)-1)<σ)(hσhi:σ<1)
    (T:PlateBallNormalizedTrial d)(hMin:T.energy σ τ=plateFirstRayleigh (actualOriginBall d) σ τ)
    (hF:Measurable T.F)(hG:∀j,Measurable (T.G j))(hH:∀j k,Measurable (T.H j k)):
    ∃c:Fin d→ℝ,T.F=ᵐ[volume.restrict (actualOriginBall d)]
      (fun x=>∑i,c i*actualRadialTrial (explicitBallRho d (actualBallFrequency d σ τ) τ σ) x i):=by
  have hd':(2:ℝ)≤(d:ℝ):=by exact_mod_cast hd
  have hm:0<(d:ℝ)-1:=by linarith
  have hσ':0<1+((d:ℝ)-1)*σ:=by
    have E:=(div_lt_iff₀ hm).mp hσlo
    linarith [mul_comm σ ((d:ℝ)-1)]
  have hP:=plate_actual_entire_first_trace_projection hd hτ hσhi hσ' T hMin hF hG hH
  choose c hc using fun i:Fin d=>plate_actual_diagonal_projection_common hd hτ hσlo hσhi T hMin hF hG hH i
  have hI:=plate_ball_sphere_slice_integrable_ae hF T.weak.1
  have hAll:∀ᵐx∂volume.restrict (actualOriginBall d),∀i:Fin d,
    plateHaarAvgF (plateEntryWeight i i) T.F x=c i*actualRadialTrial (explicitBallRho d (actualBallFrequency d σ τ) τ σ) x i:=by
    rw [ae_all_iff];exact hc
  refine ⟨fun i=>(d:ℝ)*c i,?_⟩
  filter_upwards [hP,hI,hAll] with x hx hi hC
  rw [hx,plate_haar_trace_entry_sum T.F x hi]
  have E:(∑i,plateEntryAvg T.F i x i)=∑i,c i*actualRadialTrial (explicitBallRho d (actualBallFrequency d σ τ) τ σ) x i:=by
    apply Finset.sum_congr rfl
    intro i _
    exact hC i
  rw [E,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

#print axioms plate_actual_diagonal_projection_regular
#print axioms plate_actual_diagonal_projection_common
#print axioms plate_actual_entire_measurable_first_common_profile
end
end ChasmanFreePlate
