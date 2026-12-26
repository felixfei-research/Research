import LondonActualRebasedSubforms
import LondonActualSpinfulIonicSpectatorChemical
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 40000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S T I A:Type*}[Fintype S][DecidableEq S][Fintype T][DecidableEq T][Fintype I][DecidableEq I][Fintype A][DecidableEq A]

lemma london_spin_weighted_continuous_integrable (Ψ:(A→E)→(A→Fin 2)→ℂ)(W:(A→E)→ℝ)
    (hΨ:∀σ,Continuous (fun q=>Ψ q σ))(hΨS:∀σ,HasCompactSupport (fun q=>Ψ q σ))(hW:Continuous W):
    londonSpinWeightIntegrable μ Ψ W:=by
  intro σ
  have H:HasCompactSupport (fun q:A→E=>‖Ψ q σ‖^2):=(hΨS σ).comp_left (g:=fun z:ℂ=>‖z‖^2) (by simp)
  exact (hW.mul ((hΨ σ).norm.pow 2)).integrable_of_hasCompactSupport H.mul_left

lemma london_spin_weighted_nuclear_integrable (hDim:Module.finrank ℝ E=3)(Ψ:(A→E)→(A→Fin 2)→ℂ)
    (hΨ:∀σ,Continuous (fun q=>Ψ q σ))(hΨS:∀σ,HasCompactSupport (fun q=>Ψ q σ))(i:A)(a c:E):
    londonSpinWeightIntegrable μ Ψ (fun q=>londonCoulombKernel c (a+q i)):=by
  intro σ
  have H:=actual_london_complex_coulomb_integrable μ hDim (fun q=>Ψ q σ) (hΨ σ) (hΨS σ) (fun _:Unit=>c) (fun _=>a)
  exact H.1 () i
lemma london_spin_weighted_pair_integrable (hDim:Module.finrank ℝ E=3)(Ψ:(A→E)→(A→Fin 2)→ℂ)
    (hΨ:∀σ,Continuous (fun q=>Ψ q σ))(hΨS:∀σ,HasCompactSupport (fun q=>Ψ q σ))(i j:A)(a c:E)(hn:i≠j):
    londonSpinWeightIntegrable μ Ψ (fun q=>londonCoulombKernel (a+q i) (c+q j)):=by
  intro σ
  let origin:=fun k:A=>if k=i then a else c
  have H:=actual_london_complex_coulomb_integrable μ hDim (fun q=>Ψ q σ) (hΨ σ) (hΨS σ) (fun _:Unit=>(0:E)) origin
  simpa [origin,hn.symm] using H.2.1 i j

/-- Exact local ionic (or neutral) physical one-body energy:
actual selected kinetic, half-reference per electron, local nucleus. -/
theorem actual_london_local_onebody_readout (hDim:Module.finrank ℝ E=3)(b:I→E)
    (Ψ:((S⊕T)→E)→((S⊕T)→Fin 2)→ℂ)
    (hΨ:∀σ,ContDiff ℝ 1 (fun q=>Ψ q σ))(hΨS:∀σ,HasCompactSupport (fun q=>Ψ q σ)):
    londonSpinfulAssignedIonicOneBody μ b Ψ=
      londonSpinKineticSub μ b Ψ (Sum.inl:S→S⊕T)+((Fintype.card S:ℝ)/2)*londonSpinfulMass μ Ψ-
        londonSpinWeighted μ Ψ (fun q=>∑i:S,‖q (Sum.inl i)‖⁻¹):=by
  let ν:=londonManyMeasure μ (S⊕T)
  let Q:=fun σ:((S⊕T)→Fin 2)=>fun q:((S⊕T)→E)=>‖Ψ q σ‖^2
  have hM(σ:(S⊕T)→Fin 2):Integrable (Q σ) ν:=(((hΨ σ).continuous.memLp_of_hasCompactSupport (hΨS σ) : MemLp (fun q=>Ψ q σ) 2 ν).norm).integrable_sq
  have hN(σ:(S⊕T)→Fin 2)(i:S):Integrable (fun q=>‖q (Sum.inl i)‖⁻¹*Q σ q) ν:=by
    have H:=london_spin_weighted_nuclear_integrable μ hDim Ψ (fun σ=>(hΨ σ).continuous) hΨS (Sum.inl i) (0:E) 0 σ
    simpa [Q,londonCoulombKernel,norm_neg] using H
  have hK(σ:(S⊕T)→Fin 2)(i:S)(j:I):Integrable (fun q=>‖londonComplexSiteSlope (fun q=>Ψ q σ) q (Sum.inl i) (b j)‖^2) ν:=
    actual_london_complex_kinetic_integrable μ _ (hΨ σ) (hΨS σ) _ _
  have hRead(σ:(S⊕T)→Fin 2)(i:S):
      (∫q:(S⊕T)→E,londonComplexNeutralSiteDensity b (fun x=>Ψ x σ) q i ∂ν)=
        (1/2:ℝ)*(∑j:I,∫q:(S⊕T)→E,‖londonComplexSiteSlope (fun x=>Ψ x σ) q (Sum.inl i) (b j)‖^2 ∂ν)+
        (1/2:ℝ)*(∫q,Q σ q ∂ν)-(∫q,‖q (Sum.inl i)‖⁻¹*Q σ q ∂ν):=by
    have hEq:(fun q:(S⊕T)→E=>londonComplexNeutralSiteDensity b (fun x=>Ψ x σ) q i)=
       fun q=>(1/2:ℝ)*(∑j:I,‖londonComplexSiteSlope (fun x=>Ψ x σ) q (Sum.inl i) (b j)‖^2)+
         (1/2:ℝ)*Q σ q-‖q (Sum.inl i)‖⁻¹*Q σ q:=by
      funext q;unfold londonComplexNeutralSiteDensity Q;ring
    rw [hEq]
    let f:=fun q:(S⊕T)→E=>(1/2:ℝ)*∑j:I,‖londonComplexSiteSlope (fun x=>Ψ x σ) q (Sum.inl i) (b j)‖^2
    let g:=fun q:(S⊕T)→E=>(1/2:ℝ)*Q σ q
    let h:=fun q:(S⊕T)→E=>‖q (Sum.inl i)‖⁻¹*Q σ q
    change (∫q,(f+g-h) q ∂ν)=_
    have hFi:Integrable f ν:=(integrable_finset_sum Finset.univ (fun j _=>hK σ i j)).const_mul (1/2:ℝ)
    have hGi:Integrable g ν:=(hM σ).const_mul (1/2:ℝ)
    have hHi:Integrable h ν:=hN σ i
    calc
      _=(∫q,(f+g) q ∂ν)-(∫q,h q ∂ν):=integral_sub (hFi.add hGi) hHi
      _=(∫q,f q ∂ν)+(∫q,g q ∂ν)-(∫q,h q ∂ν):=by rw [show (∫q,(f+g) q ∂ν)=(∫q,f q ∂ν)+(∫q,g q ∂ν) from integral_add hFi hGi]
      _=_:=by
        unfold f g h
        rw [integral_const_mul,integral_const_mul,integral_finset_sum Finset.univ (fun j _=>hK σ i j)]
  unfold londonSpinfulAssignedIonicOneBody londonComplexAssignedIonicOneBody londonSpinKineticSub londonSpinfulMass londonSpinWeighted
  change (∑σ:(S⊕T)→Fin 2,∑i:S,∫q:(S⊕T)→E,londonComplexNeutralSiteDensity b (fun x=>Ψ x σ) q i ∂ν)=_
  simp_rw [hRead,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have HX(σ:(S⊕T)→Fin 2):(∫q:(S⊕T)→E,(∑i:S,‖q (Sum.inl i)‖⁻¹)*‖Ψ q σ‖^2 ∂ν)=
    ∑i:S,∫q:(S⊕T)→E,‖q (Sum.inl i)‖⁻¹*Q σ q ∂ν:=by
    simp_rw [Finset.sum_mul];exact integral_finset_sum _ (fun i _=>hN σ i)
  unfold ν at HX
  simp only [HX,Q,ν,londonManyMeasure,←Finset.mul_sum]
  ring

/-- R57 ionic half-repulsion and R58 reserve use the exact same
quarter ordered pair expectation. -/
theorem actual_london_local_half_repulsion_readout (hDim:Module.finrank ℝ E=3)
    (Ψ:((S⊕T)→E)→((S⊕T)→Fin 2)→ℂ)
    (hΨ:∀σ,Continuous (fun q=>Ψ q σ))(hΨS:∀σ,HasCompactSupport (fun q=>Ψ q σ)):
    londonSpinfulAssignedIonicHalfRepulsion μ Ψ=
      londonSpinWeighted μ Ψ (fun q=>(1/4:ℝ)*∑i:S,∑j:S,‖q (Sum.inl i)-q (Sum.inl j)‖⁻¹):=by
  have hI(i j:S):londonSpinWeightIntegrable μ Ψ (fun q=>‖q (Sum.inl i)-q (Sum.inl j)‖⁻¹):=by
    intro σ;by_cases h:i=j
    · subst j;simp
    · have H:=london_spin_weighted_pair_integrable μ hDim Ψ hΨ hΨS (Sum.inl i) (Sum.inl j) (0:E) 0 (fun H=>h (Sum.inl.inj H)) σ
      simpa [londonCoulombKernel] using H
  unfold londonSpinfulAssignedIonicHalfRepulsion londonComplexAssignedIonicHalfRepulsion londonSpinWeighted
  apply Finset.sum_congr rfl;intro σ _
  simp_rw [mul_assoc,Finset.sum_mul]
  rw [integral_const_mul,integral_finset_sum Finset.univ (fun i _=>integrable_finset_sum Finset.univ (fun j _=>hI i j σ))]
  simp_rw [integral_finset_sum Finset.univ (fun j _=>hI _ j σ)]

lemma london_local_shell_readout (Ψ:((S⊕T)→E)→((S⊕T)→Fin 2)→ℂ)(W:S→E→ℝ)
    (hΨ:∀σ,Continuous (fun q=>Ψ q σ))(hΨS:∀σ,HasCompactSupport (fun q=>Ψ q σ))(hW:∀i,Continuous (W i)):
    londonSpinWeighted μ Ψ (fun q=>∑i:S,W i (q (Sum.inl i)))=
      ∑σ:(S⊕T)→Fin 2,∑i:S,∫q:(S⊕T)→E,W i (q (Sum.inl i))*‖Ψ q σ‖^2 ∂londonManyMeasure μ (S⊕T):=by
  unfold londonSpinWeighted
  apply Finset.sum_congr rfl;intro σ _
  simp_rw [Finset.sum_mul]
  exact integral_finset_sum _ (fun i _=>london_spin_weighted_continuous_integrable μ Ψ _ hΨ hΨS ((hW i).comp (continuous_apply (Sum.inl i))) σ)

theorem actual_london_local_neutral_shifted_readout (b:I→E)(Ψ:((S⊕T)→E)→((S⊕T)→Fin 2)→ℂ)(W:S→E→ℝ)(e:S→ℝ)
    (hΨ:∀σ,Continuous (fun q=>Ψ q σ))(hΨS:∀σ,HasCompactSupport (fun q=>Ψ q σ))(hW:∀i,Continuous (W i)):
    londonSpinfulAssignedNeutralShiftedForm μ b W e Ψ=
      londonSpinfulAssignedIonicOneBody μ b Ψ-londonSpinWeighted μ Ψ (fun q=>∑i:S,W i (q (Sum.inl i)))-
      (∑i:S,e i)*londonSpinfulMass μ Ψ:=by
  rw [london_local_shell_readout μ Ψ W hΨ hΨS hW]
  unfold londonSpinfulAssignedNeutralShiftedForm londonComplexAssignedNeutralShiftedForm londonSpinfulAssignedIonicOneBody londonComplexAssignedIonicOneBody londonSpinfulMass
  simp_rw [Finset.sum_sub_distrib,←Finset.sum_mul,←Finset.mul_sum]

#print axioms actual_london_local_onebody_readout
#print axioms actual_london_local_half_repulsion_readout
#print axioms actual_london_local_neutral_shifted_readout
end
end LondonLower
