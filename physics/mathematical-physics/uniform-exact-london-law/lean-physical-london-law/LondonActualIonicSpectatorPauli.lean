import LondonActualNeutralSpectatorCore
import LondonActualIonicCoreAdmissible
import LondonActualIonicManyBodyGap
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

lemma actual_london_compact_site_density_integrable (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)
    (F:((S⊕T)→E)→ℝ)(hF:ContDiff ℝ 1 F)(hFS:HasCompactSupport F)(i:S⊕T):
    Integrable (fun q=>londonOneBodySiteDensity b F q i) (londonManyMeasure μ (S⊕T)):=by
  obtain ⟨R,hR,hRS⟩:=london_many_compact_radius F hFS
  have hAd:=actual_london_ionic_compact_core_admissible μ hDim b F hF hR.le hRS
  have hK:Integrable (fun q:(S⊕T)→E=>∑j:I,(londonSiteSlope F q i (b j))^2) (londonManyMeasure μ (S⊕T)):=
    integrable_finset_sum _ (fun j _=>(hAd.2.1 i j).integrable_sq)
  have hV:Integrable (fun q:(S⊕T)→E=>(1-2*‖q i‖⁻¹)*(F q)^2) (londonManyMeasure μ (S⊕T)):=by
    apply (hAd.2.2 i).mono' ((show Measurable (fun q:(S⊕T)→E=>1-2*‖q i‖⁻¹) by measurability).aestronglyMeasurable.mul hAd.1.integrable_sq.1)
    filter_upwards [] with q
    change |(1-2*‖q i‖⁻¹)*(F q)^2|≤_
    rw [abs_mul,abs_of_nonneg (sq_nonneg (F q))]
  exact (hK.add hV).const_mul _

/-- Uniform Pauli ionic one-body gap for an entangled spatial component,
with arbitrary spectator coordinates and same-spin antisymmetry within
the selected ionic block. This is not a product-state reduction. -/
theorem actual_london_ionic_spectator_pauli_gap (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E):
    ∃γ:ℝ,0<γ ∧ ∀(U V:Type v)[Fintype U][DecidableEq U][Fintype V][DecidableEq V],
    ∀F:((U⊕V)→E)→ℝ,ContDiff ℝ 1 F→HasCompactSupport F→∀σ:U→Fin 2,
    (∀i j:U,i≠j→σ i=σ j→∀q:(U⊕V)→E,F (fun k=>q (Equiv.swap (Sum.inl i) (Sum.inl j) k))= -F q)→
    γ*((Fintype.card U:ℝ)-2)*(∫q:(U⊕V)→E,(F q)^2 ∂londonManyMeasure μ (U⊕V))≤
      ∑i:U,∫q:(U⊕V)→E,londonOneBodySiteDensity b F q (Sum.inl i) ∂londonManyMeasure μ (U⊕V):=by
  obtain ⟨γ,hγ,hA⟩:=actual_london_normalized_core_full_gap μ hDim b
  refine ⟨γ,hγ,?_⟩
  intro U V _ _ _ _ F hF hFS σ hAnti
  let ν:=londonManyMeasure μ (U⊕V)
  let νU:=londonManyMeasure μ U
  let νV:=londonManyMeasure μ V
  let sp:=londonNeutralSpectatorSplit (E:=E) U V
  obtain ⟨R,hR,hRS⟩:=london_many_compact_radius F hFS
  have hFL:MemLp F 2 ν:=hF.continuous.memLp_of_hasCompactSupport hFS
  let m:=fun z:V→E=>∫x:U→E,(londonNeutralSpectatorSlice F z x)^2 ∂νU
  let A:=fun i:U=>fun q:(U⊕V)→E=>londonOneBodySiteDensity b F q (Sum.inl i)
  let a:=fun i:U=>fun z:V→E=>∫x:U→E,A i (sp.symm (x,z)) ∂νU
  have hAi(i:U):Integrable (A i) ν:=actual_london_compact_site_density_integrable μ hDim b F hF hFS _
  have hMF:=london_neutral_spectator_fubini μ (fun q=>(F q)^2) hFL.integrable_sq
  have hAF(i:U):=london_neutral_spectator_fubini μ (A i) (hAi i)
  have hMI:Integrable m νV:=hMF.2.1
  have haI(i:U):Integrable (a i) νV:=(hAF i).2.1
  have hmRead:(∫z:V→E,m z ∂νV)=(∫q:(U⊕V)→E,(F q)^2 ∂ν):=hMF.2.2
  have haRead(i:U):(∫z:V→E,a i z ∂νV)=(∫q:(U⊕V)→E,A i q ∂ν):=(hAF i).2.2
  have hLocal(z:V→E):γ*((Fintype.card U:ℝ)-2)*m z≤∑i:U,a i z:=by
    let f:=londonNeutralSpectatorSlice F z
    have hf:=london_neutral_spectator_slice_smooth F hF z
    have hs(x:U→E)(i:U)(hi:R≤‖x i‖):f x=0:=hRS _ (Sum.inl i) hi
    have hAd:=actual_london_ionic_compact_core_admissible μ hDim b f hf hR.le hs
    have hfAnti(i j:U)(hij:i≠j)(hσ:σ i=σ j)(x:U→E):f (fun k=>x (Equiv.swap i j k))= -f x:=by
      unfold f londonNeutralSpectatorSlice
      have H:(londonNeutralSpectatorSplit (E:=E) U V).symm ((fun k=>x (Equiv.swap i j k)),z)=
        fun k=>(sp.symm (x,z)) (Equiv.swap (Sum.inl i) (Sum.inl j) k):=by
        funext k
        cases k with
        | inl l=>
          change x (Equiv.swap i j l)=(sp.symm (x,z)) (Equiv.swap (Sum.inl i) (Sum.inl j) (Sum.inl l))
          by_cases hi:l=i
          · subst l;simp; rfl
          · by_cases hj:l=j
            · subst l;simp; rfl
            · rw [Equiv.swap_apply_of_ne_of_ne hi hj,Equiv.swap_apply_of_ne_of_ne
                (fun h=>hi (Sum.inl.inj h)) (fun h=>hj (Sum.inl.inj h))]
              rfl
        | inr l=>
          rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
          rfl
      rw [H]
      exact hAnti i j hij hσ _
    have H:=actual_london_manybody_pauli_atomic_gap_from_atomic μ hDim b γ hγ hA f hf hAd R hR hs σ hfAnti
    have hRead:londonOneBodyForm μ b f=∑i:U,a i z:=by
      unfold londonOneBodyForm
      simp_rw [london_form_density_site_sum]
      have hI(i:U):Integrable (fun x:U→E=>londonOneBodySiteDensity b f x i) νU:=by
        have hK:Integrable (fun x:U→E=>∑j:I,(londonSiteSlope f x i (b j))^2) νU:=
          integrable_finset_sum _ (fun j _=>(hAd.2.1 i j).integrable_sq)
        have hV:Integrable (fun x:U→E=>(1-2*‖x i‖⁻¹)*(f x)^2) νU:=by
          apply (hAd.2.2 i).mono' ((show Measurable (fun x:U→E=>1-2*‖x i‖⁻¹) by measurability).aestronglyMeasurable.mul hAd.1.integrable_sq.1)
          filter_upwards [] with x
          change |(1-2*‖x i‖⁻¹)*(f x)^2|≤_
          rw [abs_mul,abs_of_nonneg (sq_nonneg (f x))]
        exact (hK.add hV).const_mul _
      rw [integral_finset_sum _ (fun i _=>hI i)]
      apply Finset.sum_congr rfl;intro i _
      apply integral_congr_ae
      filter_upwards [] with x
      exact london_neutral_spectator_site_density b F z x i
    rw [hRead] at H
    exact H
  have H:=integral_mono (hMI.const_mul (γ*((Fintype.card U:ℝ)-2))) (integrable_finset_sum _ (fun i _=>haI i)) hLocal
  change (∫z:V→E,γ*((Fintype.card U:ℝ)-2)*m z ∂νV)≤_ at H
  rw [integral_const_mul,hmRead,integral_finset_sum _ (fun i _=>haI i)] at H
  simp_rw [haRead] at H
  exact H
#print axioms actual_london_compact_site_density_integrable
#print axioms actual_london_ionic_spectator_pauli_gap
end
end LondonLower
