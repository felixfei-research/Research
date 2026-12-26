import LondonActualCompactCoordinateCoulomb
import LondonActualHalfCoulombPairIntegrable
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 30000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {I:Type*}[Fintype I][DecidableEq I]

/-- Uniform two-electron ionic gap within any larger compact spatial
wave. The reserved half of Coulomb repulsion and true shifted one-body
energy are integrated over the exact two-coordinate physical fibers.
Spectator dependence is arbitrary. -/
theorem actual_london_pair_spectator_core_gap (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E):
    ∃ε:ℝ,0<ε ∧ ∀(S:Type v)[Fintype S][DecidableEq S],
    ∀F:(S→E)→ℝ,ContDiff ℝ 1 F→HasCompactSupport F→∀i j:S,i≠j→
    ε*(∫q:S→E,(F q)^2 ∂londonManyMeasure μ S)≤
      (∫q:S→E,londonOneBodySiteDensity b F q i ∂londonManyMeasure μ S)+
      (∫q:S→E,londonOneBodySiteDensity b F q j ∂londonManyMeasure μ S)+
      (∫q:S→E,(1/2:ℝ)*‖q i-q j‖⁻¹*(F q)^2 ∂londonManyMeasure μ S):=by
  obtain ⟨ε,hε,hG⟩:=actual_london_two_electron_ionic_coulomb_gap_unconditional_core μ hDim b
  refine ⟨ε,hε,?_⟩
  intro S _ _ F hF hFS i j hij
  obtain ⟨R,hR,hRS⟩:=london_many_compact_radius F hFS
  have hAd:=actual_london_ionic_compact_core_admissible μ hDim b F hF hR.le hRS
  let ν:=londonManyMeasure μ S
  let ρ:=londonManyMeasure μ (LondonExceptPair i j)
  let sp:=londonPairCoordinateSplit (X:=E) i j hij
  have hsp:MeasurePreserving sp ν ((μ.prod μ).prod ρ):=london_pair_coordinate_split_preserving μ i j hij
  let G:=F ∘ sp.symm
  have hGm:MemLp G 2 ((μ.prod μ).prod ρ):=hAd.1.comp_measurePreserving (MeasurePreserving.symm sp hsp)
  let A:=fun q:S→E=>londonOneBodySiteDensity b F q i
  let B:=fun q:S→E=>londonOneBodySiteDensity b F q j
  let C:=fun q:S→E=>(1/2:ℝ)*‖q i-q j‖⁻¹*(F q)^2
  have hSite(k:S):Integrable (fun q=>londonOneBodySiteDensity b F q k) ν:=by
    have hK:Integrable (fun q:S→E=>∑l:I,(londonSiteSlope F q k (b l))^2) ν:=
      integrable_finset_sum _ (fun l _=>(hAd.2.1 k l).integrable_sq)
    have hV:Integrable (fun q:S→E=>(1-2*‖q k‖⁻¹)*(F q)^2) ν:=by
      apply (hAd.2.2 k).mono' ((show Measurable (fun q:S→E=>1-2*‖q k‖⁻¹) by measurability).aestronglyMeasurable.mul hAd.1.integrable_sq.1)
      filter_upwards [] with q
      change |(1-2*‖q k‖⁻¹)*(F q)^2|≤_
      rw [abs_mul,abs_of_nonneg (sq_nonneg (F q))]
    exact (hK.add hV).const_mul _
  have hAi:Integrable A ν:=hSite i
  have hBi:Integrable B ν:=hSite j
  have hCi:Integrable C ν:=by
    have H:=(actual_london_compact_pair_coulomb μ hDim F hF.continuous hFS i j hij 0 0).1.const_mul (1/2:ℝ)
    simpa [C,londonCoulombKernel,mul_assoc] using H
  let A':=A ∘ sp.symm
  let B':=B ∘ sp.symm
  let C':=C ∘ sp.symm
  have hA':Integrable A' ((μ.prod μ).prod ρ):=(MeasurePreserving.symm sp hsp).integrable_comp_of_integrable hAi
  have hB':Integrable B' ((μ.prod μ).prod ρ):=(MeasurePreserving.symm sp hsp).integrable_comp_of_integrable hBi
  have hC':Integrable C' ((μ.prod μ).prod ρ):=(MeasurePreserving.symm sp hsp).integrable_comp_of_integrable hCi
  have hLocal(z:LondonExceptPair i j→E):ε*(∫p:E×E,(G (p,z))^2 ∂μ.prod μ)≤
      (∫p:E×E,A' (p,z) ∂μ.prod μ)+(∫p:E×E,B' (p,z) ∂μ.prod μ)+(∫p:E×E,C' (p,z) ∂μ.prod μ):=by
    let f:=fun x y:E=>G ((x,y),z)
    have hReadI(p:E×E):(sp.symm (p,z)) i=p.1:=by
      have H:=congrArg (fun q=>q.1.1) (sp.apply_symm_apply (p,z))
      rw [london_pair_coordinate_split_apply] at H
      exact H
    have hReadJ(p:E×E):(sp.symm (p,z)) j=p.2:=by
      have H:=congrArg (fun q=>q.1.2) (sp.apply_symm_apply (p,z))
      rw [london_pair_coordinate_split_apply] at H
      exact H
    have hReadRest(p:E×E)(k:LondonExceptPair i j):(sp.symm (p,z)) k.1=z k:=by
      have H:=congrFun (congrArg Prod.snd (sp.apply_symm_apply (p,z))) k
      rw [london_pair_coordinate_split_apply] at H
      exact H
    have hf:ContDiff ℝ 1 (fun p:E×E=>f p.1 p.2):=by
      apply hF.comp
      apply contDiff_pi.2
      intro k
      by_cases hi:k=i
      · subst k
        simp_rw [hReadI]
        exact contDiff_fst
      · by_cases hj:k=j
        · subst k
          simp_rw [hReadJ]
          exact contDiff_snd
        · simp_rw [hReadRest _ ⟨k,by rintro (h|h);exact hi h;exact hj h⟩]
          exact contDiff_const
    have hL(x y:E)(hx:R≤‖x‖):f x y=0:=hRS _ i (by rw [hReadI];exact hx)
    have hRt(x y:E)(hy:R≤‖y‖):f x y=0:=hRS _ j (by rw [hReadJ];exact hy)
    have hSlL(x y v:E):londonPairSlopeL f x y v=londonSiteSlope F (sp.symm ((x,y),z)) i v:=by
      unfold londonPairSlopeL londonSiteSlope londonSiteLine f G
      congr 1;funext t
      rw [Function.comp_apply,hReadI]
      have H:=london_pair_coordinate_split_update_left (X:=E) i j hij (sp.symm ((x,y),z)) (x+t•v)
      change sp (Function.update (sp.symm ((x,y),z)) i (x+t•v))=((x+t•v,(sp.symm ((x,y),z)) j),(sp (sp.symm ((x,y),z))).2) at H
      rw [hReadJ,sp.apply_symm_apply] at H
      rw [←H,sp.symm_apply_apply]
    have hSlR(x y v:E):londonPairSlopeR f x y v=londonSiteSlope F (sp.symm ((x,y),z)) j v:=by
      unfold londonPairSlopeR londonSiteSlope londonSiteLine f G
      congr 1;funext t
      rw [Function.comp_apply,hReadJ]
      have H:=london_pair_coordinate_split_update_right (X:=E) i j hij (sp.symm ((x,y),z)) (y+t•v)
      change sp (Function.update (sp.symm ((x,y),z)) j (y+t•v))=(((sp.symm ((x,y),z)) i,y+t•v),(sp (sp.symm ((x,y),z))).2) at H
      rw [hReadI,sp.apply_symm_apply] at H
      rw [←H,sp.symm_apply_apply]
    have hAtomicL:(fun p:E×E=>londonPairLeftDensity b f p.1 p.2)=(fun p:E×E=>A' (p,z)):=by
      funext p;unfold londonPairLeftDensity A' A londonOneBodySiteDensity
      simp only [Function.comp_apply,hSlL,hReadI]
      try rfl
    have hAtomicR:(fun p:E×E=>londonPairRightDensity b f p.1 p.2)=(fun p:E×E=>B' (p,z)):=by
      funext p;unfold londonPairRightDensity B' B londonOneBodySiteDensity
      simp only [Function.comp_apply,hSlR,hReadJ]
      try rfl
    have hPair:(fun p:E×E=>(1/2:ℝ)*‖p.1-p.2‖⁻¹*(f p.1 p.2)^2)=(fun p:E×E=>C' (p,z)):=by
      funext p;unfold C' C
      simp only [Function.comp_apply,hReadI,hReadJ]
      try rfl
    have H:=hG f hf R hR hL hRt
    have hPf:=actual_london_smooth_compact_pair_form_domain μ hDim f hf hR.le hL hRt b
    unfold londonPairAtomicForm at H
    rw [integral_add hPf.2.2.2.2.1 hPf.2.2.2.2.2,hAtomicL,hAtomicR,hPair] at H
    exact H
  have H:=integral_mono (hGm.integrable_sq.integral_prod_right.const_mul ε)
    ((hA'.integral_prod_right.add hB'.integral_prod_right).add hC'.integral_prod_right) hLocal
  change (∫z:LondonExceptPair i j→E,ε*(∫p:E×E,(G (p,z))^2 ∂μ.prod μ) ∂ρ)≤_ at H
  change _≤(∫z:LondonExceptPair i j→E,(∫p:E×E,A' (p,z) ∂μ.prod μ)+(∫p:E×E,B' (p,z) ∂μ.prod μ)+(∫p:E×E,C' (p,z) ∂μ.prod μ) ∂ρ) at H
  have HA:=integral_add hA'.integral_prod_right hB'.integral_prod_right
  have HC:=integral_add (hA'.integral_prod_right.add hB'.integral_prod_right) hC'.integral_prod_right
  simp only [Pi.add_apply] at HA HC
  rw [integral_const_mul,HC,HA,←integral_prod_symm _ hGm.integrable_sq,←integral_prod_symm _ hA',
    ←integral_prod_symm _ hB',←integral_prod_symm _ hC'] at H
  have hRead:(∫p:(E×E)×(LondonExceptPair i j→E),(G p)^2 ∂(μ.prod μ).prod ρ)=(∫q:S→E,(F q)^2 ∂ν):=
    (MeasurePreserving.symm sp hsp).integral_comp' (fun q=>(F q)^2)
  have hReadA:(∫p:(E×E)×(LondonExceptPair i j→E),A' p ∂(μ.prod μ).prod ρ)=(∫q:S→E,A q ∂ν):=(MeasurePreserving.symm sp hsp).integral_comp' A
  have hReadB:(∫p:(E×E)×(LondonExceptPair i j→E),B' p ∂(μ.prod μ).prod ρ)=(∫q:S→E,B q ∂ν):=(MeasurePreserving.symm sp hsp).integral_comp' B
  have hReadC:(∫p:(E×E)×(LondonExceptPair i j→E),C' p ∂(μ.prod μ).prod ρ)=(∫q:S→E,C q ∂ν):=(MeasurePreserving.symm sp hsp).integral_comp' C
  rw [hRead,hReadA,hReadB,hReadC] at H
  exact H
#print axioms actual_london_pair_spectator_core_gap
end
end LondonLower
