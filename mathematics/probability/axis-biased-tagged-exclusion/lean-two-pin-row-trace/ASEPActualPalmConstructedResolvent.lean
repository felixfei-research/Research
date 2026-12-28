import ASEPActualPalmHilbertFixedSpace
open Filter Topology Set Finset BigOperators
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmConstructedResolventPair (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (lam:ℝ) (hlam:0<lam) (f:GlobalCloudL2):
    ∃u v:GlobalCloudL2,
      HasDerivWithinAt (fun t=>(actualPalmConstructedHilbertSemigroup ρ hρ hρ1 p hp hpos).P t u) v (Ici 0) 0 ∧
      (lam:ℂ) • u-v=f ∧
      lam*‖u‖^2-(inner ℂ u v).re=(inner ℂ u f).re ∧
      lam*‖u‖≤‖f‖ :=by
  let S:=actualPalmConstructedHilbertSemigroup ρ hρ hρ1 p hp hpos
  obtain ⟨z,hz,he⟩:=actualPalmSuppliedSemigroupResolventOnto ρ hρ.le hρ1.le p S lam hlam f
  rw [actualPalmSuppliedSemigroupCore ρ hρ.le hρ1.le p S] at hz
  have hD:HasDerivWithinAt (fun t=>S.P t z.1) z.2 (Ici 0) 0 :=
    (actualPalmIntegralGeneratorGraphDerivative S.P S.contract S.identity S.semigroup S.strongContinuous z).mp hz
  have hd:=actualPalmContractionGeneratorDissipative (fun t=>(S.P t).restrictScalars ℝ) S.contract S.identity z.1 z.2 hD
  rw [actualPalmGraphResolventMap_apply] at he
  refine ⟨z.1,z.2,hD,he,?_,?_⟩
  · rw [←he,inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K]
    simp [Complex.mul_re, ←Complex.ofReal_pow]
  · rw [←he]
    exact actualPalmDissipativePairCoercivity lam hlam z.1 z.2 hd

#print axioms actualPalmConstructedResolventPair
end
end ASEPTwoPin
