import LondonActualComplexNeutralSpectator
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 30000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

def londonSpinfulAssignedNeutralShiftedForm {S T I:Type*}[Fintype S][DecidableEq S][Fintype T][DecidableEq T]
    [Fintype I][DecidableEq I](b:I→E)(W:S→E→ℝ)(e:S→ℝ)(Ψ:((S⊕T)→E)→((S⊕T)→Fin 2)→ℂ):ℝ:=
  ∑σ:(S⊕T)→Fin 2,londonComplexAssignedNeutralShiftedForm μ b W e (fun q=>Ψ q σ)

def londonSpinfulAssignedNeutralCoulomb {S T:Type*}[Fintype S][DecidableEq S][Fintype T][DecidableEq T]
    (y:S→E)(Ψ:((S⊕T)→E)→((S⊕T)→Fin 2)→ℂ):ℝ:=
  ∑σ:(S⊕T)→Fin 2,londonComplexAssignedNeutralCoulomb μ y (fun q=>Ψ q σ)

/-- Uniform C6 lower bound for actual complex spinful wavefunctions on
a localized neutral block entangled with arbitrarily many spectator
electrons. Every spin component obeys the physical estimate, so no
factorization, fixed total-spin representation or exchange assumption
is needed for this neutral block. This is not the ionic/exterior
defect or full many-body lower bound. -/
theorem actual_london_uniform_spinful_neutral_spectator_C6 (hDim:Module.finrank ℝ E=3)
    (hVolume:μ.real (ball (0:E) 1)=4*Real.pi/3)
    (b:OrthonormalBasis (Fin 3) ℝ E)(e₀:E)(he₀:‖e₀‖=1){δ:ℝ}(hδ:0<δ):
    ∃θ:ℝ,0<θ ∧ θ<1 ∧ ∀C₀:ℝ,0≤C₀→∃R₀:ℝ,1<R₀ ∧
      ∀(S T:Type v)[Fintype S][DecidableEq S][Fintype T][DecidableEq T],
      ∀(y:S→E)(s:S→ℝ),(∀i,R₀≤s i)→
      (∀i j,i≠j→s i≤dist (y i) (y j))→
      let ℓ:=fun i=>24*Real.log (s i)
      let d:=fun i=>C₀/(ℓ i)^2
      let C6:=londonActualCanonicalC6 μ hDim b e₀ he₀
      let W6:=londonWeight (fun i j=>dist (y i) (y j))
      ∀(W:S→E→ℝ),∀hW:∀i,Measurable (W i),
      ∀hB:∀i x,0≤W i x ∧ W i x≤d i,
      (∀i x,‖x‖≤(ℓ i)/2→W i x=0)→
      (∀i (A:E≃ₗᵢ[ℝ] E) x,W i (A x)=W i x)→
      let e:=fun i=>londonNeutralDirichletInf μ (W i) (ℓ i)
      (∀i,|e i|≤δ*(s i^6)⁻¹) ∧
      ∀Ψ:((S⊕T)→E)→((S⊕T)→Fin 2)→ℂ,
      (∀σ,ContDiff ℝ 1 (fun q=>Ψ q σ))→(∀σ,HasCompactSupport (fun q=>Ψ q σ))→
      (∃r:S→ℝ,(∀i,r i<ℓ i) ∧ ∀q i σ,r i≤‖q (Sum.inl i)‖→Ψ q σ=0)→
      -(londonSpinfulMass μ Ψ)*W6*(C6+δ)≤
        (1-θ)*londonSpinfulAssignedNeutralShiftedForm μ b W e Ψ+
        londonSpinfulAssignedNeutralCoulomb μ y Ψ:=by
  obtain ⟨θ,hθ,hθ1,hL⟩:=actual_london_uniform_neutral_spectator_C6 μ hDim hVolume b e₀ he₀ hδ
  refine ⟨θ,hθ,hθ1,?_⟩
  intro C₀ hC₀
  obtain ⟨R₁,hR₁,hR⟩:=hL C₀ hC₀
  let R₀:=max R₁ (230400:ℝ)
  have hR₀:1<R₀:=hR₁.trans_le (le_max_left _ _)
  refine ⟨R₀,hR₀,?_⟩
  intro S T _ _ _ _ y s hs hSep ℓ d C6 W6 W hW hB hSupp hRot e
  have hs₁(i:S):R₁≤s i:=(le_max_left _ _).trans (hs i)
  obtain ⟨hBase,hLocal⟩:=hR S T y s hs₁ hSep W hW hB hSupp hRot
  refine ⟨hBase,?_⟩
  intro Ψ hΨ hΨS hSupport
  obtain ⟨r,hr,hRS⟩:=hSupport
  have hd(i:S):0≤d i:=(hB i 0).1.trans (hB i 0).2
  have hPos(i j:S)(h:i≠j):0<dist (y i) (y j):=(zero_lt_one.trans hR₀).trans_le ((hs i).trans (hSep i j h))
  have hSmall(i j:S)(h:i≠j):ℓ i≤dist (y i) (y j)/10:=
    (london_logcell_radius_small ((le_max_right _ _).trans (hs i))).trans (div_le_div_of_nonneg_right (hSep i j h) (by norm_num))
  let ν:=londonManyMeasure μ (S⊕T)
  have hOne(σ:(S⊕T)→Fin 2):-(∫q:(S⊕T)→E,‖Ψ q σ‖^2 ∂ν)*(W6*(C6+δ))≤
      (1-θ)*londonComplexAssignedNeutralShiftedForm μ b W e (fun q=>Ψ q σ)+
      londonComplexAssignedNeutralCoulomb μ y (fun q=>Ψ q σ):=by
    let F:=fun q=>Ψ q σ
    let f:=fun q=>(F q).re
    let g:=fun q=>(F q).im
    have hf:ContDiff ℝ 1 f:=Complex.reCLM.contDiff.comp (hΨ σ)
    have hg:ContDiff ℝ 1 g:=Complex.imCLM.contDiff.comp (hΨ σ)
    have hfS:HasCompactSupport f:=(hΨS σ).comp_left (g:=Complex.re) (by simp)
    have hgS:HasCompactSupport g:=(hΨS σ).comp_left (g:=Complex.im) (by simp)
    have hfR(q:(S⊕T)→E)(i:S)(h:r i≤‖q (Sum.inl i)‖):f q=0:=by simp [f,F,hRS q i σ h]
    have hgR(q:(S⊕T)→E)(i:S)(h:r i≤‖q (Sum.inl i)‖):g q=0:=by simp [g,F,hRS q i σ h]
    obtain ⟨hM,hD,hC⟩:=actual_london_complex_neutral_readout μ hDim b y ℓ W e d hW hd hB hPos hSmall F (hΨ σ) (hΨS σ) r hr (fun q i h=>hRS q i σ h)
    rw [hM,hD,hC]
    have Hf:=hLocal f hf hfS ⟨r,hr,hfR⟩
    have Hg:=hLocal g hg hgS ⟨r,hr,hgR⟩
    linarith only [Hf,Hg]
  have H:=Finset.sum_le_sum (s:=(Finset.univ:Finset ((S⊕T)→Fin 2))) (fun σ _=>hOne σ)
  simp_rw [neg_mul] at H
  rw [Finset.sum_neg_distrib,←Finset.sum_mul,Finset.sum_add_distrib,←Finset.mul_sum] at H
  simpa only [londonSpinfulMass,londonSpinfulAssignedNeutralShiftedForm,londonSpinfulAssignedNeutralCoulomb,mul_assoc,neg_mul] using H

#print axioms actual_london_uniform_spinful_neutral_spectator_C6
end
end LondonLower
