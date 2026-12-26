import LondonActualManyLiteralNeutralForm
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 25000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S T:Type*}[Fintype S][DecidableEq S][Fintype T][DecidableEq T]
variable {I:Type*}[Fintype I][DecidableEq I]

abbrev londonNeutralSpectatorSplit (S T:Type*):((S⊕T)→E)≃ᵐ((S→E)×(T→E)):=
  MeasurableEquiv.sumPiEquivProdPi (fun _:S⊕T=>E)

def londonNeutralSpectatorSlice (F:((S⊕T)→E)→ℝ)(z:T→E)(x:S→E):ℝ:=
  F ((londonNeutralSpectatorSplit (E:=E) S T).symm (x,z))

lemma london_neutral_spectator_slice_smooth (F:((S⊕T)→E)→ℝ)(hF:ContDiff ℝ 1 F)(z:T→E):
    ContDiff ℝ 1 (londonNeutralSpectatorSlice F z):=by
  apply hF.comp
  apply contDiff_pi.2
  intro k
  cases k with
  | inl i=>exact (ContinuousLinearMap.proj i : (S→E)→L[ℝ] E).contDiff
  | inr j=>exact contDiff_const

lemma london_neutral_spectator_slice_support (F:((S⊕T)→E)→ℝ)(r:S→ℝ)
    (hR:∀q i,r i≤‖q (Sum.inl i)‖→F q=0)(z:T→E)(x:S→E)(i:S)(h:r i≤‖x i‖):
    londonNeutralSpectatorSlice F z x=0:=hR _ i h

/-- The literal neutral fiber derivatives are exactly the corresponding
full-coordinate derivatives, with all spectator electrons held fixed. -/
lemma london_neutral_spectator_slope (F:((S⊕T)→E)→ℝ)(z:T→E)(x:S→E)(i:S)(v:E):
    londonSiteSlope (londonNeutralSpectatorSlice F z) x i v=
      londonSiteSlope F ((londonNeutralSpectatorSplit (E:=E) S T).symm (x,z)) (Sum.inl i) v:=by
  unfold londonSiteSlope londonSiteLine londonNeutralSpectatorSlice
  congr 1
  funext a
  congr 1
  funext k
  cases k with
  | inl j=>
    change Function.update x i (x i+a•v) j=
      Function.update ((londonNeutralSpectatorSplit (E:=E) S T).symm (x,z)) (Sum.inl i) (x i+a•v) (Sum.inl j)
    by_cases h:j=i
    · subst j;rw [Function.update_self,Function.update_self]
    · rw [Function.update_of_ne h,Function.update_of_ne (fun hz=>h (Sum.inl.inj hz))]
      rfl
  | inr j=>
    change z j=Function.update ((londonNeutralSpectatorSplit (E:=E) S T).symm (x,z)) (Sum.inl i) (x i+a•v) (Sum.inr j)
    rw [Function.update_of_ne (by simp)]
    rfl

lemma london_neutral_spectator_site_density (b:I→E)(F:((S⊕T)→E)→ℝ)(z:T→E)(x:S→E)(i:S):
    londonOneBodySiteDensity b (londonNeutralSpectatorSlice F z) x i=
      londonOneBodySiteDensity b F ((londonNeutralSpectatorSplit (E:=E) S T).symm (x,z)) (Sum.inl i):=by
  unfold londonOneBodySiteDensity
  simp_rw [london_neutral_spectator_slope]
  rfl

/-- Actual product Haar Fubini across the neutral coordinates and all
spectator electrons, using the measurable sum-coordinate splitting. -/
lemma london_neutral_spectator_fubini (h:((S⊕T)→E)→ℝ)(hI:Integrable h (londonManyMeasure μ (S⊕T))):
    let e:=londonNeutralSpectatorSplit (E:=E) S T
    let ν:=londonManyMeasure μ S
    let ρ:=londonManyMeasure μ T
    (∀ᵐz ∂ρ,Integrable (fun x:S→E=>h (e.symm (x,z))) ν) ∧
      Integrable (fun z:T→E=>∫x:S→E,h (e.symm (x,z)) ∂ν) ρ ∧
      (∫z:T→E,∫x:S→E,h (e.symm (x,z)) ∂ν ∂ρ)=∫q:(S⊕T)→E,h q ∂londonManyMeasure μ (S⊕T):=by
  intro e ν ρ
  have hE:MeasurePreserving e.symm (ν.prod ρ) (londonManyMeasure μ (S⊕T)):=
    measurePreserving_sumPiEquivProdPi_symm (fun _:S⊕T=>μ)
  have H:Integrable (h ∘ e.symm) (ν.prod ρ):=hE.integrable_comp_of_integrable hI
  refine ⟨H.prod_left_ae,H.integral_prod_right,?_⟩
  change (∫z:T→E,∫x:S→E,(h ∘ e.symm) (x,z) ∂ν ∂ρ)=_
  rw [←integral_prod_symm _ H]
  exact hE.integral_comp' h

#print axioms london_neutral_spectator_slope
#print axioms london_neutral_spectator_fubini
end
end LondonLower
