import LondonActualUniformNeutralSpectatorC6
import LondonActualSpinfulIonicOneBody
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 30000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S T:Type*}[Fintype S][DecidableEq S][Fintype T][DecidableEq T]
variable {I:Type*}[Fintype I][DecidableEq I]

def londonComplexNeutralSiteDensity (b:I→E)(F:((S⊕T)→E)→ℂ)(q:(S⊕T)→E)(i:S):ℝ:=
  (1/2:ℝ)*((∑j:I,‖londonComplexSiteSlope F q (Sum.inl i) (b j)‖^2)+
    (1-2*‖q (Sum.inl i)‖⁻¹)*‖F q‖^2)

def londonComplexAssignedNeutralShiftedForm (b:I→E)(W:S→E→ℝ)(e:S→ℝ)(F:((S⊕T)→E)→ℂ):ℝ:=
  ∑i:S,((∫q:(S⊕T)→E,londonComplexNeutralSiteDensity b F q i ∂londonManyMeasure μ (S⊕T))-
    (∫q:(S⊕T)→E,W i (q (Sum.inl i))*‖F q‖^2 ∂londonManyMeasure μ (S⊕T))-
    e i*(∫q:(S⊕T)→E,‖F q‖^2 ∂londonManyMeasure μ (S⊕T)))

def londonComplexAssignedNeutralCoulomb (y:S→E)(F:((S⊕T)→E)→ℂ):ℝ:=
  (1/2:ℝ)*(∑i:S,∑j:S,if i=j then 0 else
    ∫q:(S⊕T)→E,londonNeutralPairPotential (y j-y i) (q (Sum.inl i)) (q (Sum.inl j))*‖F q‖^2 ∂londonManyMeasure μ (S⊕T))

lemma london_complex_neutral_site_density_split (b:I→E)(F:((S⊕T)→E)→ℂ)(hF:ContDiff ℝ 1 F)(q:(S⊕T)→E)(i:S):
    londonComplexNeutralSiteDensity b F q i=
      londonOneBodySiteDensity b (fun x=>(F x).re) q (Sum.inl i)+
      londonOneBodySiteDensity b (fun x=>(F x).im) q (Sum.inl i):=by
  unfold londonComplexNeutralSiteDensity londonOneBodySiteDensity
  simp_rw [london_complex_norm_sq_real_imag,
    ←(london_complex_site_slope_split F hF q (Sum.inl i) _).1,
    ←(london_complex_site_slope_split F hF q (Sum.inl i) _).2,Finset.sum_add_distrib]
  ring

/-- Genuine complex spatial readout. Exact equality of all integrated
kinetic, shell, local shift and physical neutral Coulomb terms with the
sum of their real and imaginary parts, justified by compact core
absolute integrability of every term. -/
theorem actual_london_complex_neutral_readout (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)
    (y:S→E)(ℓ:S→ℝ)(W:S→E→ℝ)(e:S→ℝ)(d:S→ℝ)
    (hW:∀i,Measurable (W i))(hd:∀i,0≤d i)(hB:∀i x,0≤W i x ∧ W i x≤d i)
    (hSep:∀i j,i≠j→0<dist (y i) (y j))(hSmall:∀i j,i≠j→ℓ i≤dist (y i) (y j)/10)
    (F:((S⊕T)→E)→ℂ)(hF:ContDiff ℝ 1 F)(hFS:HasCompactSupport F)
    (r:S→ℝ)(hr:∀i,r i<ℓ i)(hR:∀q i,r i≤‖q (Sum.inl i)‖→F q=0):
    let f:=fun q=>(F q).re
    let g:=fun q=>(F q).im
    let ν:=londonManyMeasure μ (S⊕T)
    (∫q:(S⊕T)→E,‖F q‖^2 ∂ν)=(∫q:(S⊕T)→E,(f q)^2 ∂ν)+(∫q:(S⊕T)→E,(g q)^2 ∂ν) ∧
    londonComplexAssignedNeutralShiftedForm μ b W e F=
      londonAssignedNeutralShiftedForm μ b W e f+londonAssignedNeutralShiftedForm μ b W e g ∧
    londonComplexAssignedNeutralCoulomb μ y F=londonAssignedNeutralCoulomb μ y f+londonAssignedNeutralCoulomb μ y g:=by
  intro f g ν
  have hf:ContDiff ℝ 1 f:=Complex.reCLM.contDiff.comp hF
  have hg:ContDiff ℝ 1 g:=Complex.imCLM.contDiff.comp hF
  have hfS:HasCompactSupport f:=hFS.comp_left (g:=Complex.re) (by simp)
  have hgS:HasCompactSupport g:=hFS.comp_left (g:=Complex.im) (by simp)
  have hfR(q:(S⊕T)→E)(i:S)(h:r i≤‖q (Sum.inl i)‖):f q=0:=by simp [f,hR q i h]
  have hgR(q:(S⊕T)→E)(i:S)(h:r i≤‖q (Sum.inl i)‖):g q=0:=by simp [g,hR q i h]
  have hfL:MemLp f 2 ν:=hf.continuous.memLp_of_hasCompactSupport hfS
  have hgL:MemLp g 2 ν:=hg.continuous.memLp_of_hasCompactSupport hgS
  have hMass:(∫q:(S⊕T)→E,‖F q‖^2 ∂ν)=(∫q:(S⊕T)→E,(f q)^2 ∂ν)+(∫q:(S⊕T)→E,(g q)^2 ∂ν):=by
    simp_rw [london_complex_norm_sq_real_imag]
    exact integral_add hfL.integrable_sq hgL.integrable_sq
  have hInt(H:((S⊕T)→E)→ℝ)(hH:ContDiff ℝ 1 H)(hHS:HasCompactSupport H)
      (hHR:∀q i,r i≤‖q (Sum.inl i)‖→H q=0):
      (∀i:S,Integrable (fun q=>londonOneBodySiteDensity b H q (Sum.inl i)) ν) ∧
      (∀i:S,Integrable (fun q=>W i (q (Sum.inl i))*(H q)^2) ν) ∧
      (∀i j:S,i≠j→Integrable (fun q=>londonNeutralPairPotential (y j-y i) (q (Sum.inl i)) (q (Sum.inl j))*(H q)^2) ν):=by
    have hHL:MemLp H 2 ν:=hH.continuous.memLp_of_hasCompactSupport hHS
    obtain ⟨R,hRR,hRRS⟩:=london_many_compact_radius H hHS
    have hAd:=actual_london_ionic_compact_core_admissible μ hDim b H hH hRR.le hRRS
    refine ⟨?_,?_,?_⟩
    · intro i
      have hK:Integrable (fun q:(S⊕T)→E=>∑j:I,(londonSiteSlope H q (Sum.inl i) (b j))^2) ν:=
        integrable_finset_sum Finset.univ (fun j _=>(hAd.2.1 (Sum.inl i) j).integrable_sq)
      have hV:Integrable (fun q:(S⊕T)→E=>(1-2*‖q (Sum.inl i)‖⁻¹)*(H q)^2) ν:=by
        apply (hAd.2.2 (Sum.inl i)).mono' ((show Measurable (fun q:(S⊕T)→E=>1-2*‖q (Sum.inl i)‖⁻¹) by measurability).aestronglyMeasurable.mul hHL.integrable_sq.1)
        filter_upwards [] with q
        change |(1-2*‖q (Sum.inl i)‖⁻¹)*(H q)^2|≤_
        rw [abs_mul,abs_of_nonneg (sq_nonneg (H q))]
      exact (hK.add hV).const_mul _
    · intro i
      apply (hHL.integrable_sq.const_mul (d i)).mono' (((hW i).comp (measurable_pi_apply (Sum.inl i))).aestronglyMeasurable.mul hHL.integrable_sq.1)
      filter_upwards [] with q
      change |W i (q (Sum.inl i))*(H q)^2|≤d i*(H q)^2
      rw [abs_mul,abs_of_nonneg (hB i _).1,abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right (hB i _).2 (sq_nonneg _)
    · intro i j hij
      let Y:=fun i:S=>-y i
      have hDist(i j:S):dist (Y i) (Y j)=dist (y i) (y j):=dist_neg_neg _ _
      have hSepY(i j:S)(h:i≠j):0<dist (Y i) (Y j):=by rw [hDist];exact hSep i j h
      have hSmallY(i j:S)(h:i≠j):ℓ i≤dist (Y i) (Y j)/10:=by rw [hDist];exact hSmall i j h
      let V:=fun q:(S⊕T)→E=>londonManyPairCutoff Y ℓ i j (fun k=>q (Sum.inl k))
      have hVm:Measurable V:=(london_many_pair_cutoff_measurable Y ℓ i j).comp
        (measurable_pi_lambda _ (fun k=>measurable_pi_apply (Sum.inl k)))
      have hVb(q:((S⊕T)→E)):|V q|≤8*(dist (Y i) (Y j))⁻¹:=london_many_pair_cutoff_bound Y ℓ hSepY hSmallY i j _
      have hVE:(fun q:(S⊕T)→E=>londonNeutralPairPotential (y j-y i) (q (Sum.inl i)) (q (Sum.inl j))*(H q)^2)=(fun q=>V q*(H q)^2):=by
        funext q
        unfold V londonManyPairCutoff
        rw [if_neg hij]
        by_cases hq:‖q (Sum.inl i)‖≤ℓ i ∧ ‖q (Sum.inl j)‖≤ℓ j
        · rw [if_pos hq]
          rw [show Y i-Y j=y j-y i by unfold Y;abel]
        · rw [if_neg hq]
          push_neg at hq
          by_cases hi:ℓ i≤‖q (Sum.inl i)‖
          · simp [hHR q i ((hr i).le.trans hi)]
          · have hj:ℓ j≤‖q (Sum.inl j)‖:=(hq (le_of_not_ge hi)).le
            simp [hHR q j ((hr j).le.trans hj)]
      rw [hVE]
      apply (hHL.integrable_sq.const_mul (8*(dist (Y i) (Y j))⁻¹)).mono' (hVm.aestronglyMeasurable.mul hHL.integrable_sq.1)
      filter_upwards [] with q
      change |V q*(H q)^2|≤(8*(dist (Y i) (Y j))⁻¹)*(H q)^2
      rw [abs_mul,abs_of_nonneg (sq_nonneg (H q))]
      exact mul_le_mul_of_nonneg_right (hVb q) (sq_nonneg _)
  obtain ⟨hfA,hfB,hfC⟩:=hInt f hf hfS hfR
  obtain ⟨hgA,hgB,hgC⟩:=hInt g hg hgS hgR
  refine ⟨hMass,?_,?_⟩
  · unfold londonComplexAssignedNeutralShiftedForm londonAssignedNeutralShiftedForm
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _
    have HA:(∫q:(S⊕T)→E,londonComplexNeutralSiteDensity b F q i ∂ν)=
        (∫q:(S⊕T)→E,londonOneBodySiteDensity b f q (Sum.inl i) ∂ν)+
        (∫q:(S⊕T)→E,londonOneBodySiteDensity b g q (Sum.inl i) ∂ν):=by
      simp_rw [london_complex_neutral_site_density_split b F hF]
      exact integral_add (hfA i) (hgA i)
    have HB:(∫q:(S⊕T)→E,W i (q (Sum.inl i))*‖F q‖^2 ∂ν)=
        (∫q:(S⊕T)→E,W i (q (Sum.inl i))*(f q)^2 ∂ν)+
        (∫q:(S⊕T)→E,W i (q (Sum.inl i))*(g q)^2 ∂ν):=by
      simp_rw [london_complex_norm_sq_real_imag,mul_add]
      exact integral_add (hfB i) (hgB i)
    change (∫q:(S⊕T)→E,londonComplexNeutralSiteDensity b F q i ∂ν)-_-
      e i*(∫q:(S⊕T)→E,‖F q‖^2 ∂ν)=_
    rw [HA,HB,hMass]
    ring
  · unfold londonComplexAssignedNeutralCoulomb londonAssignedNeutralCoulomb
    rw [←mul_add,←Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl;intro i _
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro j _
    by_cases hij:i=j
    · simp [hij]
    · simp only [if_neg hij,london_complex_norm_sq_real_imag,mul_add]
      exact integral_add (hfC i j hij) (hgC i j hij)

#print axioms london_complex_neutral_site_density_split
#print axioms actual_london_complex_neutral_readout
end
end LondonLower
