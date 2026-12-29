import ASEPFiniteRangeCylinderMeanAndNearest
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem asepScaledPerturbationNormBound {H E Y:Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (R:Y→L[ℂ] (H×E)) (B:E→L[ℂ] Y) (δ:ℂ) (C:ℝ) (hC:0≤C) (hR:‖R‖≤C):
    ‖δ • R.comp (B.comp (ContinuousLinearMap.snd ℂ H E))‖≤‖δ‖*C*‖B‖:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  change ‖δ • R (B x.2)‖≤_
  rw [norm_smul]
  have hB:(‖B x.2‖≤‖B‖*‖x‖):=by
    apply (B.le_opNorm x.2).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg B)
    rw [Prod.norm_def];exact le_max_right _ _
  calc
    _≤‖δ‖*(‖R‖*‖B x.2‖):=mul_le_mul_of_nonneg_left (R.le_opNorm _) (norm_nonneg _)
    _≤‖δ‖*(C*(‖B‖*‖x‖)):=mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hR (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left hB hC)) (norm_nonneg _)
    _=_:=by ring

theorem asepScaledFiniteSubdivisionStrong {I H E Y:Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (l:Filter I) [NeBot l] (R:ℕ→I→Y→L[ℂ] (H×E)) (R₀:Y→L[ℂ] (H×E))
    (B:E→L[ℂ] Y) (δ:ℂ) (C:ℝ) (hC:0≤C)
    (hδ:‖δ‖*C*‖B‖<1)
    (hbound:∀n,∀ᶠi in l,‖R n i‖≤C)
    (hmodel:∀n y,∀ᶠi in l,R (n+1) i y=R n i y+δ • R n i (B ((R (n+1) i y).2)))
    (hbase:∀y,Tendsto (fun i=>R 0 i y) l (𝓝 (R₀ y)))
    (hbaseBound:‖R₀‖≤C) (hmass:∀y,(R₀ y).1=0):
    ∀n:ℕ,∃L:Y→L[ℂ] (H×E),‖L‖≤C∧(∀y,(L y).1=0)∧
      (∀y,Tendsto (fun i=>R n i y) l (𝓝 (L y))):=by
  intro n;induction n with
  | zero=>exact ⟨R₀,hbaseBound,hmass,hbase⟩
  | succ n ih=>
    obtain ⟨L,hL,hM,hT⟩:=ih
    have hA:∀ᶠi in l,‖δ • (R n i).comp (B.comp (ContinuousLinearMap.snd ℂ H E))‖≤‖δ‖*C*‖B‖:=
      (hbound n).mono (fun i hi=>asepScaledPerturbationNormBound (R n i) B δ C hC hi)
    have hA₀:‖δ • L.comp (B.comp (ContinuousLinearMap.snd ℂ H E))‖<1:=
      (asepScaledPerturbationNormBound L B δ C hC hL).trans_lt hδ
    obtain ⟨N,hN,hNmass,_,hNlim⟩:=asepScaledPerturbationStep l (R n) (R (n+1)) L B δ (‖δ‖*C*‖B‖) C hδ hC hA hA₀ (hbound (n+1)) (hmodel n) hT hM
    exact ⟨N,hN,hNmass,hNlim⟩

#print axioms asepScaledPerturbationNormBound
#print axioms asepScaledFiniteSubdivisionStrong
end
end ASEPTwoPin
