import LondonActualNeutralFullLocalGap
import LondonActualCoordinateGroundProjection
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 30000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*}[Fintype S][DecidableEq S]
variable {I:Type*}[Fintype I][DecidableEq I]

/-- Actual local neutral excitation gap for any one localized coordinate
in an arbitrary compact C¹ many-electron spatial wave with all spectator
coordinates present. The projected ground mass is the actual measured
coordinate contraction; the shifted shell+atomic energy is its genuine
physical site energy. This is the excitation estimate required in the
neutral/defect coupling ledger. -/
theorem actual_london_neutral_spectator_site_gap (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)
    (W:E→ℝ)(hW:Measurable W){d:ℝ}(hd:0≤d)(hB:∀x:E,0≤W x ∧ W x≤d)
    (ℓ:ℝ)(u:LondonAtomicH1Graph μ)(hu:u∈londonAtomicDirichlet μ ℓ)(hMu:‖u.1‖=1)
    (hE:londonNeutralShellEnergy μ W u=londonNeutralDirichletInf μ W ℓ)
    (γ:ℝ)(hGap:∀v:LondonAtomicH1Graph μ,v∈londonAtomicDirichlet μ ℓ→⟪v.1,u.1⟫_ℝ=0→
      γ*‖v.1‖^2≤londonNeutralShellEnergy μ W v-londonNeutralDirichletInf μ W ℓ*‖v.1‖^2)
    (F:(S→E)→ℝ)(hF:ContDiff ℝ 1 F)(hFS:HasCompactSupport F)(i:S){R:ℝ}(hR:R<ℓ)
    (hSupp:∀x:S→E,R≤‖x i‖→F x=0):
    let P:=londonCoordinateGroundProj μ (u.1:E→ℝ) F i
    γ*((∫x:S→E,(F x)^2 ∂londonManyMeasure μ S)-(∫x:S→E,(P x)^2 ∂londonManyMeasure μ S))≤
      (∫x:S→E,londonOneBodySiteDensity b F x i ∂londonManyMeasure μ S)-
      (∫x:S→E,W (x i)*(F x)^2 ∂londonManyMeasure μ S)-
      londonNeutralDirichletInf μ W ℓ*(∫x:S→E,(F x)^2 ∂londonManyMeasure μ S):=by
  intro P
  let ν:=londonManyMeasure μ S
  let ρ:=Measure.pi (fun _:LondonExceptOne i=>μ)
  let sp:=londonSingleCoordinateSplit (X:=E) i
  let G:=F ∘ sp.symm
  let g: E→ℝ:=u.1
  let Q:=londonFiberGroundProj μ g G
  let c:=londonFiberGroundCoeff μ g G
  let e:=londonNeutralDirichletInf μ W ℓ
  have hsp:MeasurePreserving sp ν (μ.prod ρ):=london_single_coordinate_split_preserving μ i
  have hgM:Measurable g:=(Lp.stronglyMeasurable (u.1:Lp ℝ 2 μ)).measurable
  have hg:MemLp g 2 μ:=Lp.memLp u.1
  have hgN:(∫x:E,(g x)^2 ∂μ)=1:=by
    simp only [pow_two,g]
    rw [london_l2_mass_pairing μ,real_inner_self_eq_norm_sq,hMu,one_pow]
  have hFL:MemLp F 2 ν:=hF.continuous.memLp_of_hasCompactSupport hFS
  have hG:MemLp G 2 (μ.prod ρ):=hFL.comp_measurePreserving (MeasurePreserving.symm sp hsp)
  have hGM:Measurable G:=hF.continuous.measurable.comp sp.symm.measurable
  have Hproj:=actual_london_ground_fiber_projection μ ρ g hgM hg hgN G hGM hG
  have hcI:Integrable (fun z:LondonExceptOne i→E=>(c z)^2) ρ:=Hproj.2.1.integrable_sq
  have hPEq:P=Q ∘ sp:=by
    funext x
    unfold P londonCoordinateGroundProj Q londonFiberGroundProj londonFiberGroundCoeff G
    rw [Function.comp_apply]
    have h1:(sp x).1=x i:=rfl
    rw [h1]
    congr 1
    apply integral_congr_ae
    filter_upwards [] with t
    rw [Function.comp_apply,london_single_coordinate_split_symm_update (X:=E) i x t]
  have hPRead:(∫x:S→E,(P x)^2 ∂ν)=(∫z:LondonExceptOne i→E,(c z)^2 ∂ρ):=by
    rw [hPEq]
    exact (hsp.integral_comp' (fun p=>(Q p)^2)).trans Hproj.2.2.2.1
  have hMRead:(∫x:S→E,(F x)^2 ∂ν)=(∫p:E×(LondonExceptOne i→E),(G p)^2 ∂μ.prod ρ):=
    (MeasurePreserving.symm sp hsp).integral_comp' (fun x=>(F x)^2) |>.symm
  obtain ⟨T,hT,hTsite⟩:=london_many_compact_radius F hFS
  have hAd:=actual_london_ionic_compact_core_admissible μ hDim b F hF hT.le hTsite
  let A:=fun x:S→E=>londonOneBodySiteDensity b F x i
  let B:=fun x:S→E=>W (x i)*(F x)^2
  let D:=A ∘ sp.symm
  let V:=B ∘ sp.symm
  have hAi:Integrable A ν:=by
    have hK:Integrable (fun x:S→E=>∑j:I,(londonSiteSlope F x i (b j))^2) ν:=
      integrable_finset_sum Finset.univ (fun j _=>(hAd.2.1 i j).integrable_sq)
    have hVi:Integrable (fun x:S→E=>(1-2*‖x i‖⁻¹)*(F x)^2) ν:=by
      apply (hAd.2.2 i).mono' ((show Measurable (fun x:S→E=>1-2*‖x i‖⁻¹) by measurability).aestronglyMeasurable.mul hFL.integrable_sq.1)
      filter_upwards [] with x
      change |(1-2*‖x i‖⁻¹)*(F x)^2|≤_
      rw [abs_mul,abs_of_nonneg (sq_nonneg (F x))]
    exact (hK.add hVi).const_mul _
  have hBi:Integrable B ν:=by
    apply (hFL.integrable_sq.const_mul d).mono' ((hW.comp (measurable_pi_apply i)).aestronglyMeasurable.mul hFL.integrable_sq.1)
    filter_upwards [] with x
    change |W (x i)*(F x)^2|≤d*(F x)^2
    rw [abs_mul,abs_of_nonneg (hB _).1,abs_of_nonneg (sq_nonneg (F x))]
    exact mul_le_mul_of_nonneg_right (hB _).2 (sq_nonneg _)
  have hDi:Integrable D (μ.prod ρ):=(MeasurePreserving.symm sp hsp).integrable_comp_of_integrable hAi
  have hVi:Integrable V (μ.prod ρ):=(MeasurePreserving.symm sp hsp).integrable_comp_of_integrable hBi
  have hLocal(z:LondonExceptOne i→E):γ*((∫t:E,(G (t,z))^2 ∂μ)-(c z)^2)≤
      (∫t:E,D (t,z) ∂μ)-(∫t:E,V (t,z) ∂μ)-e*(∫t:E,(G (t,z))^2 ∂μ):=by
    let f:=fun t:E=>G (t,z)
    have hf:ContDiff ℝ 1 f:=london_many_slice_smooth F hF i z
    have hCoord(t:E):(sp.symm (t,z)) i=t:=congrArg Prod.fst (sp.apply_symm_apply (t,z))
    have hS(t:E)(ht:R≤‖t‖):f t=0:=hSupp _ (by rwa [hCoord])
    have H:=actual_london_neutral_literal_local_gap μ hDim b W hW hd hB ℓ u hu hMu hE γ hGap f hf hR hS
    have hDRead:londonAtomicFormDensity b f=(fun t:E=>D (t,z)):=by
      funext t
      rw [london_atomic_density_gradient b f hf]
      change _=londonOneBodySiteDensity b F (sp.symm (t,z)) i
      unfold londonOneBodySiteDensity
      have hGrad:=london_many_slice_gradient F hF i z t
      change londonAtomicGradient f t=londonManyPartialGrad F i (sp.symm (t,z)) at hGrad
      have hSl(j:I):londonSiteSlope F (sp.symm (t,z)) i (b j)=⟪londonManyPartialGrad F i (sp.symm (t,z)),b j⟫_ℝ:=by
        rw [london_site_slope_actual_fderiv F hF]
        unfold londonManyPartialGrad
        rw [InnerProductSpace.toDual_symm_apply]
        rfl
      simp_rw [hSl,hCoord t]
      rw [←hGrad,b.sum_sq_inner_left]
      rfl
    have hVRead:(fun t:E=>W t*(f t)^2)=(fun t:E=>V (t,z)):=by
      funext t
      change _=W ((sp.symm (t,z)) i)*(F (sp.symm (t,z)))^2
      rw [hCoord t]
      rfl
    unfold londonAtomicForm at H
    rw [hDRead,hVRead] at H
    exact H
  have hInt:=integral_mono ((hG.integrable_sq.integral_prod_right.sub hcI).const_mul γ)
    ((hDi.integral_prod_right.sub hVi.integral_prod_right).sub (hG.integrable_sq.integral_prod_right.const_mul e)) hLocal
  change (∫z:LondonExceptOne i→E,γ*((∫t:E,(G (t,z))^2 ∂μ)-(c z)^2) ∂ρ)≤
    ∫z:LondonExceptOne i→E,(∫t:E,D (t,z) ∂μ)-(∫t:E,V (t,z) ∂μ)-e*(∫t:E,(G (t,z))^2 ∂μ) ∂ρ at hInt
  have hL:=integral_sub hG.integrable_sq.integral_prod_right hcI
  change (∫z:LondonExceptOne i→E,(∫t:E,(G (t,z))^2 ∂μ)-(c z)^2 ∂ρ)=
    (∫z:LondonExceptOne i→E,∫t:E,(G (t,z))^2 ∂μ ∂ρ)-∫z:LondonExceptOne i→E,(c z)^2 ∂ρ at hL
  have hR':=integral_sub (hDi.integral_prod_right.sub hVi.integral_prod_right) (hG.integrable_sq.integral_prod_right.const_mul e)
  change (∫z:LondonExceptOne i→E,(∫t:E,D (t,z) ∂μ)-(∫t:E,V (t,z) ∂μ)-e*(∫t:E,(G (t,z))^2 ∂μ) ∂ρ)=
    (∫z:LondonExceptOne i→E,(∫t:E,D (t,z) ∂μ)-(∫t:E,V (t,z) ∂μ) ∂ρ)-∫z:LondonExceptOne i→E,e*(∫t:E,(G (t,z))^2 ∂μ) ∂ρ at hR'
  have hAB:=integral_sub hDi.integral_prod_right hVi.integral_prod_right
  change (∫z:LondonExceptOne i→E,(∫t:E,D (t,z) ∂μ)-(∫t:E,V (t,z) ∂μ) ∂ρ)=
    (∫z:LondonExceptOne i→E,∫t:E,D (t,z) ∂μ ∂ρ)-∫z:LondonExceptOne i→E,∫t:E,V (t,z) ∂μ ∂ρ at hAB
  rw [integral_const_mul,hL,hR',hAB,integral_const_mul,←integral_prod_symm _ hG.integrable_sq,←integral_prod_symm _ hDi,←integral_prod_symm _ hVi] at hInt
  have hDRead:(∫p:E×(LondonExceptOne i→E),D p ∂μ.prod ρ)=∫x:S→E,A x ∂ν:=(MeasurePreserving.symm sp hsp).integral_comp' A
  have hVRead:(∫p:E×(LondonExceptOne i→E),V p ∂μ.prod ρ)=∫x:S→E,B x ∂ν:=(MeasurePreserving.symm sp hsp).integral_comp' B
  rw [←hMRead,←hPRead,hDRead,hVRead] at hInt
  exact hInt

#print axioms actual_london_neutral_spectator_site_gap
end
end LondonLower
