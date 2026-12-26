import LondonActualNeutralSpectatorLower
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 30000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

/-- The automatic sharp uniform localized neutral C6 estimate on a
general spatial wave entangled with arbitrarily many spectator
electrons. No conditional neutral estimate is supplied: the actual
R53 logcell theorem is applied and integrated on the literal fibers. -/
theorem actual_london_uniform_neutral_spectator_C6 (hDim:Module.finrank ℝ E=3)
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
      ∀F:((S⊕T)→E)→ℝ,ContDiff ℝ 1 F→HasCompactSupport F→
      (∃r:S→ℝ,(∀i,r i<ℓ i) ∧ ∀q i,r i≤‖q (Sum.inl i)‖→F q=0)→
      -(∫q:(S⊕T)→E,(F q)^2 ∂londonManyMeasure μ (S⊕T))*W6*(C6+δ)≤
        (1-θ)*londonAssignedNeutralShiftedForm μ b W e F+londonAssignedNeutralCoulomb μ y F:=by
  obtain ⟨θ,hθ,hθ1,hL⟩:=actual_london_uniform_logcell_literal_neutral_C6_lower μ hDim hVolume b e₀ he₀ hδ
  refine ⟨θ,hθ,hθ1,?_⟩
  intro C₀ hC₀
  obtain ⟨R₁,hR₁,hR⟩:=hL C₀ hC₀
  let R₀:=max R₁ (230400:ℝ)
  have hR₀:1<R₀:=hR₁.trans_le (le_max_left _ _)
  refine ⟨R₀,hR₀,?_⟩
  intro S T _ _ _ _ y s hs hSep ℓ d C6 W6 W hW hB hSupp hRot e
  have hs₁(i:S):R₁≤s i:=(le_max_left _ _).trans (hs i)
  obtain ⟨hBase,hLocal⟩:=hR S y s hs₁ hSep W hW hB hSupp hRot
  refine ⟨hBase,?_⟩
  intro F hF hFS hSupport
  obtain ⟨r,hr,hRS⟩:=hSupport
  have hd(i:S):0≤d i:=(hB i 0).1.trans (hB i 0).2
  have hPos(i j:S)(h:i≠j):0<dist (y i) (y j):=(zero_lt_one.trans hR₀).trans_le ((hs i).trans (hSep i j h))
  have hSmall(i j:S)(h:i≠j):ℓ i≤dist (y i) (y j)/10:=
    (london_logcell_radius_small ((le_max_right _ _).trans (hs i))).trans (div_le_div_of_nonneg_right (hSep i j h) (by norm_num))
  have H:=actual_london_neutral_spectator_lower μ hDim b y ℓ W e d hW hd hB hPos hSmall θ (W6*(C6+δ))
    (fun f hf hS=>by simpa only [mul_assoc] using hLocal f hf hS) F hF hFS r hr hRS
  simpa only [mul_assoc] using H

#print axioms actual_london_uniform_neutral_spectator_C6
end
end LondonLower
