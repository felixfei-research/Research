import ASEPActualPalmFourierGapSubspace
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualPalmFiniteFourierGapResolvent (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (m:ℕ) (δ lam:ℝ) (hlam:0<lam) (f:GlobalCloudL2):
    ∃ a:GlobalCloudL2×GlobalCloudL2,a∈(actualPalmDegreeGraph ρ p m).topologicalClosure∧
      a.1∈actualPalmFiniteFourierGapSubmodule m δ∧
      (∀g∈actualPalmFiniteFourierGapSubmodule m δ,
        (lam:ℂ)*inner ℂ g a.1-inner ℂ g a.2=inner ℂ g f)∧
      lam*‖a.1‖^2+actualPalmGraphEnergy a=(inner ℂ a.1 f).re∧
      lam*‖a.1‖≤‖f‖:=by
  let K:=actualPalmFiniteFourierGapSubmodule m δ
  haveI:CompleteSpace K:=(actualPalmFiniteFourierGapSubmoduleClosed m δ).completeSpace_coe
  let hK:∀g:K,actualDegreeAtMost m g.1:=fun g=>(actualPalmFiniteFourierGapSubmoduleMem m δ g.1).mp g.2 |>.1
  obtain ⟨u,hu,hEq⟩:=actualPalmCompressedResolventExists ρ hρ hρ1 p hp hpos m K hK lam hlam f
  let a:GlobalCloudL2×GlobalCloudL2:=(u.1,actualPalmFiniteDegreeGeneratorCLM ρ hρ hρ1 p hp hpos m K hK u)
  have ha:a∈(actualPalmDegreeGraph ρ p m).topologicalClosure:=actualPalmFiniteDegreeGeneratorCLMGraph ρ hρ hρ1 p hp hpos m K hK u
  have he:∀g∈K,(lam:ℂ)*inner ℂ g a.1-inner ℂ g a.2=inner ℂ g f:=fun g hg=>hEq ⟨g,hg⟩
  have hE:=congrArg Complex.re (he a.1 u.2)
  rw [inner_self_eq_norm_sq_to_K] at hE
  change ((lam:ℂ)*((‖a.1‖:ℝ):ℂ)^2-inner ℂ a.1 a.2).re=(inner ℂ a.1 f).re at hE
  rw [←Complex.ofReal_pow] at hE
  simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hE
  have heq:lam*‖a.1‖^2+actualPalmGraphEnergy a=(inner ℂ a.1 f).re:=by unfold actualPalmGraphEnergy;linarith
  have hnon:=actualPalmGraphEnergyNonneg ρ hρ hρ1 p hp hpos a (actualPalmDegreeGraphClosedSubset ρ p m ha)
  have H:lam*‖a.1‖^2≤‖a.1‖*‖f‖:=calc
    _≤lam*‖a.1‖^2+actualPalmGraphEnergy a:=le_add_of_nonneg_right hnon
    _=(inner ℂ a.1 f).re:=heq
    _≤_:= (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  refine ⟨a,ha,u.2,he,heq,?_⟩
  by_cases hz:‖a.1‖=0
  · simp [hz]
  · apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
    calc
      _=lam*‖a.1‖^2:=by ring
      _≤_:=H.trans_eq (mul_comm _ _)

#print axioms actualPalmFiniteFourierGapResolvent
end
end ASEPTwoPin
