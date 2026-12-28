import ASEPActualPalmReferenceDualResolvent
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmConstructedReferenceResolventBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (f:GlobalCloudL2) (C:ℝ)
    (hC:∀(V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0),
      ‖inner ℂ (actualPalmCylinderLp V g hg) f‖^2≤C^2*(∑'n:ℕ,complexExchangeEnergy n (actualCloudDegreeRestriction g n)).toReal)
    (lam:ℝ) (hlam:0<lam):
    ∃u v:GlobalCloudL2,
      HasDerivWithinAt (fun t=>(actualPalmConstructedHilbertSemigroup ρ hρ hρ1 p hp hpos).P t u) v (Ici 0) 0 ∧
      (lam:ℂ) • u-v=f ∧
      lam*‖u‖^2-(inner ℂ u v).re≤
        C^2*(500/min ((p 0+p 1)/8) ((p 2+p 3)/8)) ∧
      let E:=∑'n:ℕ,complexExchangeEnergy n (actualCloudDegreeRestriction u n)
      E≠⊤ ∧ E.toReal≤C^2*(500/min ((p 0+p 1)/8) ((p 2+p 3)/8))^2:=by
  let r:=min ((p 0+p 1)/8) ((p 2+p 3)/8)
  have hr:0<r:=lt_min (div_pos hx (by norm_num)) (div_pos hy (by norm_num))
  let S:=actualPalmConstructedHilbertSemigroup ρ hρ hρ1 p hp hpos
  obtain ⟨u,v,hD,hEq,henergy⟩:=actualPalmConstructedResolventDualBound ρ hρ hρ1 p hp hpos f
    (C*Real.sqrt (500/r)) (actualPalmReferenceDualBoundToTrue ρ hρ hρ1 p hp hpos hx hy f C hC) lam hlam
  rw [mul_pow,Real.sq_sqrt (div_nonneg (by norm_num:0≤(500:ℝ)) hr.le)] at henergy
  have hG:(u,v)∈(actualPalmCylinderGraph ρ p).topologicalClosure:=by
    rw [actualPalmSuppliedSemigroupCore ρ hρ.le hρ1.le p S]
    exact (actualPalmIntegralGeneratorGraphDerivative S.P S.contract S.identity S.semigroup S.strongContinuous (u,v)).mpr hD
  have hR:=actualPalmClosedGraphReferenceEnergyReal ρ hρ hρ1 p hp hpos hx hy (u,v) hG
  refine ⟨u,v,hD,hEq,henergy,hR.1,?_⟩
  let E:ℝ:=(∑'n:ℕ,complexExchangeEnergy n (actualCloudDegreeRestriction u n)).toReal
  have h1:r*E≤500*(-(inner ℂ u v).re):=hR.2
  have h2:-(inner ℂ u v).re≤C^2*(500/r):=by nlinarith [mul_nonneg hlam.le (sq_nonneg ‖u‖)]
  have h3:E≤500*(-(inner ℂ u v).re)/r:=(le_div_iff₀ hr).mpr (by linarith only [h1])
  change E≤C^2*(500/r)^2
  calc
    _≤_:=h3
    _≤500*(C^2*(500/r))/r:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num)) hr.le
    _=_:=by ring

#print axioms actualPalmConstructedReferenceResolventBound
end
end ASEPTwoPin
