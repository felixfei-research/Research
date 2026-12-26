import LondonActualSpinfulIonicShellPaid
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 30000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S T:Type*}[Fintype S][DecidableEq S][Fintype T][DecidableEq T]
variable {I:Type*}[Fintype I][DecidableEq I]

def londonSpinfulAssignedExteriorFree (b:I→E)(Ψ:((S⊕T)→E)→((S⊕T)→Fin 2)→ℂ):ℝ:=
  (1/2:ℝ)*(∑σ:(S⊕T)→Fin 2,∑i:S,∫q:(S⊕T)→E,
      ∑j:I,‖londonComplexSiteSlope (fun x=>Ψ x σ) q (Sum.inl i) (b j)‖^2 ∂londonManyMeasure μ (S⊕T))+
    ((Fintype.card S:ℝ)/2)*londonSpinfulMass μ Ψ

/-- The real exterior kinetic contribution has a nonnegative
integrable physical kinetic density in each spin component. Its +1/2
atomic reference per exterior electron, after the actual IMS shell
subtraction, is available to pay the charge deficit and exterior
Coulomb loss. No presumed kinetic gap is used. -/
theorem actual_london_spinful_exterior_free_paid (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)
    (Ψ:((S⊕T)→E)→((S⊕T)→Fin 2)→ℂ)
    (hΨ:∀σ,ContDiff ℝ 1 (fun q=>Ψ q σ))(hΨS:∀σ,HasCompactSupport (fun q=>Ψ q σ))
    (W:E→ℝ)(hW:Measurable W){d:ℝ}(hd:0≤d)(hB:∀x,0≤W x ∧ W x≤d):
    (∀σ:(S⊕T)→Fin 2,∀i:S,Integrable (fun q:(S⊕T)→E=>
      ∑j:I,‖londonComplexSiteSlope (fun x=>Ψ x σ) q (Sum.inl i) (b j)‖^2) (londonManyMeasure μ (S⊕T))) ∧
    ((1/2:ℝ)-d)*(Fintype.card S:ℝ)*londonSpinfulMass μ Ψ≤
      londonSpinfulAssignedExteriorFree μ b Ψ-londonSpinfulAssignedIonicShell μ W Ψ:=by
  let ν:=londonManyMeasure μ (S⊕T)
  let A:=fun σ i=>∫q:(S⊕T)→E,∑j:I,‖londonComplexSiteSlope (fun x=>Ψ x σ) q (Sum.inl i) (b j)‖^2 ∂ν
  have hAi(σ:(S⊕T)→Fin 2)(i:S):Integrable (fun q:(S⊕T)→E=>
      ∑j:I,‖londonComplexSiteSlope (fun x=>Ψ x σ) q (Sum.inl i) (b j)‖^2) ν:=by
    let F:=fun q=>Ψ q σ
    let f:=fun q=>(F q).re
    let g:=fun q=>(F q).im
    have hf:ContDiff ℝ 1 f:=Complex.reCLM.contDiff.comp (hΨ σ)
    have hg:ContDiff ℝ 1 g:=Complex.imCLM.contDiff.comp (hΨ σ)
    have hfS:HasCompactSupport f:=(hΨS σ).comp_left (g:=Complex.re) (by simp)
    have hgS:HasCompactSupport g:=(hΨS σ).comp_left (g:=Complex.im) (by simp)
    obtain ⟨R,hR,hRS⟩:=london_many_compact_radius f hfS
    obtain ⟨T0,hT0,hT0S⟩:=london_many_compact_radius g hgS
    have hfAd:=actual_london_ionic_compact_core_admissible μ hDim b f hf hR.le hRS
    have hgAd:=actual_london_ionic_compact_core_admissible μ hDim b g hg hT0.le hT0S
    apply integrable_finset_sum
    intro j _
    have hE:(fun q:(S⊕T)→E=>‖londonComplexSiteSlope F q (Sum.inl i) (b j)‖^2)=
        fun q=>(londonSiteSlope f q (Sum.inl i) (b j))^2+(londonSiteSlope g q (Sum.inl i) (b j))^2:=by
      funext q
      rw [london_complex_norm_sq_real_imag]
      rw [←(london_complex_site_slope_split F (hΨ σ) q (Sum.inl i) (b j)).1,
        ←(london_complex_site_slope_split F (hΨ σ) q (Sum.inl i) (b j)).2]
    change Integrable (fun q=>‖londonComplexSiteSlope F q (Sum.inl i) (b j)‖^2) ν
    rw [hE]
    exact ((hfAd.2.1 (Sum.inl i) j).integrable_sq).add ((hgAd.2.1 (Sum.inl i) j).integrable_sq)
  refine ⟨hAi,?_⟩
  have H:=(actual_london_spinful_ionic_shell_bound μ W hW hd hB Ψ (fun σ=>(hΨ σ).continuous) hΨS).2
  have hK:0≤(1/2:ℝ)*(∑σ:(S⊕T)→Fin 2,∑i:S,A σ i):=mul_nonneg (by norm_num)
    (Finset.sum_nonneg (fun σ _=>Finset.sum_nonneg (fun i _=>integral_nonneg (fun q=>Finset.sum_nonneg (fun j _=>sq_nonneg _)))))
  unfold londonSpinfulAssignedExteriorFree
  change _≤(1/2:ℝ)*(∑σ:(S⊕T)→Fin 2,∑i:S,A σ i)+((Fintype.card S:ℝ)/2)*londonSpinfulMass μ Ψ-londonSpinfulAssignedIonicShell μ W Ψ
  linarith only [H,hK]
#print axioms actual_london_spinful_exterior_free_paid
end
end LondonLower
