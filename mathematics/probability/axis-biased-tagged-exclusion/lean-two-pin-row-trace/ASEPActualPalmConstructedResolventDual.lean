import ASEPActualPalmConstructedResolvent
open Filter Topology Set Finset BigOperators
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmClosedGraphDualBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (f:GlobalCloudL2) (C:ℝ)
    (hC:∀(V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0),
      ‖inner ℂ (actualPalmCylinderLp V g hg) f‖^2≤
        C^2*(-(inner ℂ (actualPalmCylinderLp V g hg) (actualPalmCylinderGeneratorLp ρ p V g hg)).re))
    (a:GlobalCloudL2×GlobalCloudL2) (ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure):
    ‖inner ℂ a.1 f‖^2≤C^2*(-(inner ℂ a.1 a.2).re):=by
  let K:Set (GlobalCloudL2×GlobalCloudL2):={a|‖inner ℂ a.1 f‖^2≤C^2*(-(inner ℂ a.1 a.2).re)}
  have hclosed:IsClosed K:=by
    apply isClosed_le
    · exact (continuous_fst.inner continuous_const).norm.pow 2
    · exact continuous_const.mul (Complex.continuous_re.comp (continuous_fst.inner continuous_snd)).neg
  have hsub:(↑(actualPalmCylinderGraph ρ p):Set (GlobalCloudL2×GlobalCloudL2))⊆K:=by
    intro q hq
    obtain ⟨V,g,hg,rfl⟩:=actualPalmCylinderGraphExactPair ρ hρ hρ1 p hp hpos q hq
    exact hC V g hg
  exact closure_minimal hsub hclosed (by simpa only [←Submodule.topologicalClosure_coe] using ha)

theorem actualPalmConstructedResolventDualBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (f:GlobalCloudL2) (C:ℝ)
    (hC:∀(V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0),
      ‖inner ℂ (actualPalmCylinderLp V g hg) f‖^2≤
        C^2*(-(inner ℂ (actualPalmCylinderLp V g hg) (actualPalmCylinderGeneratorLp ρ p V g hg)).re))
    (lam:ℝ) (hlam:0<lam):
    ∃u v:GlobalCloudL2,
      HasDerivWithinAt (fun t=>(actualPalmConstructedHilbertSemigroup ρ hρ hρ1 p hp hpos).P t u) v (Ici 0) 0 ∧
      (lam:ℂ) • u-v=f ∧
      lam*‖u‖^2-(inner ℂ u v).re≤C^2 :=by
  let S:=actualPalmConstructedHilbertSemigroup ρ hρ hρ1 p hp hpos
  obtain ⟨u,v,hD,hEq,hEnergy,hNorm⟩:=actualPalmConstructedResolventPair ρ hρ hρ1 p hp hpos lam hlam f
  have hd:=actualPalmContractionGeneratorDissipative (fun t=>(S.P t).restrictScalars ℝ) S.contract S.identity u v hD
  have hG:(u,v)∈(actualPalmCylinderGraph ρ p).topologicalClosure:=by
    rw [actualPalmSuppliedSemigroupCore ρ hρ.le hρ1.le p S]
    exact (actualPalmIntegralGeneratorGraphDerivative S.P S.contract S.identity S.semigroup S.strongContinuous (u,v)).mpr hD
  have hdual:=actualPalmClosedGraphDualBound ρ hρ hρ1 p hp hpos f C hC (u,v) hG
  dsimp only at hdual
  let b:=lam*‖u‖^2-(inner ℂ u v).re
  have hb:0≤b:=by unfold b; exact sub_nonneg.mpr (hd.trans (mul_nonneg hlam.le (sq_nonneg _)))
  have hb' :b≤‖inner ℂ u f‖:=hEnergy.le.trans (Complex.re_le_norm _)
  have hE:-(inner ℂ u v).re≤b:=by unfold b;nlinarith
  have hb2:b^2≤C^2*b:=((sq_le_sq₀ hb (norm_nonneg _)).mpr hb').trans (hdual.trans (mul_le_mul_of_nonneg_left hE (sq_nonneg C)))
  refine ⟨u,v,hD,hEq,?_⟩
  change b≤C^2
  by_contra! hh
  have hposb:0<b:=lt_of_le_of_lt (sq_nonneg C) hh
  nlinarith [mul_pos hposb (sub_pos.mpr hh)]

#print axioms actualPalmClosedGraphDualBound
#print axioms actualPalmConstructedResolventDualBound
end
end ASEPTwoPin
