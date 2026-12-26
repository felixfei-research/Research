import LondonActualIonicSpectatorChemical
import LondonActualComplexNeutralSpectator
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 30000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S T:Type*}[Fintype S][DecidableEq S][Fintype T][DecidableEq T]
variable {I:Type*}[Fintype I][DecidableEq I]

def londonComplexAssignedIonicOneBody (b:I→E)(F:((S⊕T)→E)→ℂ):ℝ:=
  ∑i:S,∫q:(S⊕T)→E,londonComplexNeutralSiteDensity b F q i ∂londonManyMeasure μ (S⊕T)

def londonComplexAssignedIonicHalfRepulsion (F:((S⊕T)→E)→ℂ):ℝ:=
  (1/4:ℝ)*(∑i:S,∑j:S,∫q:(S⊕T)→E,‖q (Sum.inl i)-q (Sum.inl j)‖⁻¹*‖F q‖^2 ∂londonManyMeasure μ (S⊕T))

def londonSpinfulAssignedIonicOneBody (b:I→E)(Ψ:((S⊕T)→E)→((S⊕T)→Fin 2)→ℂ):ℝ:=
  ∑σ:(S⊕T)→Fin 2,londonComplexAssignedIonicOneBody μ b (fun q=>Ψ q σ)

def londonSpinfulAssignedIonicHalfRepulsion (Ψ:((S⊕T)→E)→((S⊕T)→Fin 2)→ℂ):ℝ:=
  ∑σ:(S⊕T)→Fin 2,londonComplexAssignedIonicHalfRepulsion μ (fun q=>Ψ q σ)

/-- Exact physical real/imaginary splitting for all non-neutral local
ionic terms. Integrability of actual singular repulsion is established
on the full entangled wave. -/
lemma actual_london_complex_ionic_readout (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)
    (F:((S⊕T)→E)→ℂ)(hF:ContDiff ℝ 1 F)(hFS:HasCompactSupport F):
    let f:=fun q=>(F q).re
    let g:=fun q=>(F q).im
    let ν:=londonManyMeasure μ (S⊕T)
    (∫q:(S⊕T)→E,‖F q‖^2 ∂ν)=(∫q:(S⊕T)→E,(f q)^2 ∂ν)+(∫q:(S⊕T)→E,(g q)^2 ∂ν) ∧
    londonComplexAssignedIonicOneBody μ b F=londonAssignedIonicOneBody μ b f+londonAssignedIonicOneBody μ b g ∧
    londonComplexAssignedIonicHalfRepulsion μ F=londonAssignedIonicHalfRepulsion μ f+londonAssignedIonicHalfRepulsion μ g:=by
  intro f g ν
  have hf:ContDiff ℝ 1 f:=Complex.reCLM.contDiff.comp hF
  have hg:ContDiff ℝ 1 g:=Complex.imCLM.contDiff.comp hF
  have hfS:HasCompactSupport f:=hFS.comp_left (g:=Complex.re) (by simp)
  have hgS:HasCompactSupport g:=hFS.comp_left (g:=Complex.im) (by simp)
  have hfL:MemLp f 2 ν:=hf.continuous.memLp_of_hasCompactSupport hfS
  have hgL:MemLp g 2 ν:=hg.continuous.memLp_of_hasCompactSupport hgS
  refine ⟨?_,?_,?_⟩
  · simp_rw [london_complex_norm_sq_real_imag]
    exact integral_add hfL.integrable_sq hgL.integrable_sq
  · unfold londonComplexAssignedIonicOneBody londonAssignedIonicOneBody
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _
    simp_rw [london_complex_neutral_site_density_split b F hF]
    exact integral_add (actual_london_compact_site_density_integrable μ hDim b f hf hfS (Sum.inl i))
      (actual_london_compact_site_density_integrable μ hDim b g hg hgS (Sum.inl i))
  · have hI(H:((S⊕T)→E)→ℝ)(hH:Continuous H)(hHS:HasCompactSupport H)(i j:S):
      Integrable (fun q=>‖q (Sum.inl i)-q (Sum.inl j)‖⁻¹*(H q)^2) ν:=by
      by_cases h:i=j
      · subst j;simp
      · have H':=(actual_london_compact_pair_coulomb μ hDim H hH hHS (Sum.inl i) (Sum.inl j) (fun he=>h (Sum.inl.inj he)) 0 0).1
        simpa [londonCoulombKernel] using H'
    unfold londonComplexAssignedIonicHalfRepulsion londonAssignedIonicHalfRepulsion
    rw [←mul_add,←Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl;intro i _
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro j _
    simp_rw [london_complex_norm_sq_real_imag,mul_add]
    exact integral_add (hI f hf.continuous hfS i j) (hI g hg.continuous hgS i j)

/-- Uniform local ionic chemical penalty on a true complex spinful
wave, with any number of spectator electrons. Only simultaneous
position-spin exchange antisymmetry within the ionic block is used.
Thus arbitrary fully antisymmetric spin sectors satisfy the bound. -/
theorem actual_london_spinful_ionic_spectator_chemical (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E):
    ∃θ c:ℝ,0<θ ∧ θ<1/2 ∧ 0<c ∧
    ∀(U V:Type v)[Fintype U][DecidableEq U][Fintype V][DecidableEq V],
    Fintype.card U≠1→∀Ψ:((U⊕V)→E)→((U⊕V)→Fin 2)→ℂ,
    (∀σ,ContDiff ℝ 1 (fun q=>Ψ q σ))→(∀σ,HasCompactSupport (fun q=>Ψ q σ))→
    (∀i j:U,i≠j→∀q σ,Ψ (fun k=>q (Equiv.swap (Sum.inl i) (Sum.inl j) k))
        (fun k=>σ (Equiv.swap (Sum.inl i) (Sum.inl j) k))= -Ψ q σ)→
    (θ*((Fintype.card U:ℝ)-1)+c*|((Fintype.card U:ℝ)-1)|)*londonSpinfulMass μ Ψ≤
      londonSpinfulAssignedIonicOneBody μ b Ψ+londonSpinfulAssignedIonicHalfRepulsion μ Ψ:=by
  obtain ⟨θ,c,hθ,hθ1,hc,hG⟩:=actual_london_ionic_spectator_chemical μ hDim b
  refine ⟨θ,c,hθ,hθ1,hc,?_⟩
  intro U V _ _ _ _ hn Ψ hΨ hΨS hAnti
  let ν:=londonManyMeasure μ (U⊕V)
  let k:=θ*((Fintype.card U:ℝ)-1)+c*|((Fintype.card U:ℝ)-1)|
  have hOne(σ:(U⊕V)→Fin 2):k*(∫q:(U⊕V)→E,‖Ψ q σ‖^2 ∂ν)≤
      londonComplexAssignedIonicOneBody μ b (fun q=>Ψ q σ)+
      londonComplexAssignedIonicHalfRepulsion μ (fun q=>Ψ q σ):=by
    let F:=fun q=>Ψ q σ
    let f:=fun q=>(F q).re
    let g:=fun q=>(F q).im
    let τ:=fun i:U=>σ (Sum.inl i)
    have hf:ContDiff ℝ 1 f:=Complex.reCLM.contDiff.comp (hΨ σ)
    have hg:ContDiff ℝ 1 g:=Complex.imCLM.contDiff.comp (hΨ σ)
    have hfS:HasCompactSupport f:=(hΨS σ).comp_left (g:=Complex.re) (by simp)
    have hgS:HasCompactSupport g:=(hΨS σ).comp_left (g:=Complex.im) (by simp)
    have hSame(i j:U)(hij:i≠j)(hσ:τ i=τ j)(q:(U⊕V)→E):
        Ψ (fun k=>q (Equiv.swap (Sum.inl i) (Sum.inl j) k)) σ= -Ψ q σ:=by
      have HE:(fun k=>σ (Equiv.swap (Sum.inl i) (Sum.inl j) k))=σ:=by
        funext k
        by_cases hi:k=Sum.inl i
        · subst k;simpa using hσ.symm
        · by_cases hj:k=Sum.inl j
          · subst k;simpa using hσ
          · rw [Equiv.swap_apply_of_ne_of_ne hi hj]
      have H:=hAnti i j hij q σ
      rw [HE] at H;exact H
    have hfA(i j:U)(hij:i≠j)(hσ:τ i=τ j)(q:(U⊕V)→E):
        f (fun k=>q (Equiv.swap (Sum.inl i) (Sum.inl j) k))= -f q:=by
      unfold f F;rw [hSame i j hij hσ q,Complex.neg_re]
    have hgA(i j:U)(hij:i≠j)(hσ:τ i=τ j)(q:(U⊕V)→E):
        g (fun k=>q (Equiv.swap (Sum.inl i) (Sum.inl j) k))= -g q:=by
      unfold g F;rw [hSame i j hij hσ q,Complex.neg_im]
    have HF:=hG U V hn f hf hfS τ hfA
    have HG:=hG U V hn g hg hgS τ hgA
    obtain ⟨hMass,hA,hB⟩:=actual_london_complex_ionic_readout μ hDim b F (hΨ σ) (hΨS σ)
    rw [hMass,hA,hB]
    change k*(∫q:(U⊕V)→E,(f q)^2 ∂ν)≤_ at HF
    change k*(∫q:(U⊕V)→E,(g q)^2 ∂ν)≤_ at HG
    linarith only [HF,HG]
  have H:=Finset.sum_le_sum (s:=(Finset.univ:Finset ((U⊕V)→Fin 2))) (fun σ _=>hOne σ)
  rw [←Finset.mul_sum,Finset.sum_add_distrib] at H
  exact H
#print axioms actual_london_complex_ionic_readout
#print axioms actual_london_spinful_ionic_spectator_chemical
end
end LondonLower
