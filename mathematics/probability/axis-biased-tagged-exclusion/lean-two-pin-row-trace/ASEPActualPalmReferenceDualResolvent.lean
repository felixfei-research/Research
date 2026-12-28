import ASEPActualPalmPhysicalReferenceEnergy
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmClosedGraphNonpositive (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i)
    (a:GlobalCloudL2×GlobalCloudL2) (ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure):
    (inner ℂ a.1 a.2).re≤0:=by
  let S:=actualPalmConstructedHilbertSemigroup ρ hρ hρ1 p hp hpos
  rw [actualPalmSuppliedSemigroupCore ρ hρ.le hρ1.le p S] at ha
  exact actualPalmContractionGeneratorDissipative (fun t=>(S.P t).restrictScalars ℝ)
    S.contract S.identity a.1 a.2
    ((actualPalmIntegralGeneratorGraphDerivative S.P S.contract S.identity S.semigroup S.strongContinuous a).mp ha)

theorem actualPalmClosedGraphReferenceEnergyReal (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (a:GlobalCloudL2×GlobalCloudL2) (ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure):
    let E:=∑'n:ℕ,complexExchangeEnergy n (actualCloudDegreeRestriction a.1 n)
    E≠⊤ ∧ min ((p 0+p 1)/8) ((p 2+p 3)/8)*E.toReal≤500*(-(inner ℂ a.1 a.2).re):=by
  dsimp only
  let E:=∑'n:ℕ,complexExchangeEnergy n (actualCloudDegreeRestriction a.1 n)
  let r:=min ((p 0+p 1)/8) ((p 2+p 3)/8)
  have hr:0<r:=lt_min (div_pos hx (by norm_num)) (div_pos hy (by norm_num))
  have h:=actualPalmClosedGraphReferenceEnergyBound ρ hρ hρ1 p hp hpos a ha
  have heq:min (ENNReal.ofReal ((p 0+p 1)/8)) (ENNReal.ofReal ((p 2+p 3)/8))=ENNReal.ofReal r:=by
    unfold r
    by_cases h:((p 0+p 1)/8)≤((p 2+p 3)/8)
    · rw [min_eq_left h,min_eq_left (ENNReal.ofReal_le_ofReal h)]
    · rw [min_eq_right (le_of_not_ge h),min_eq_right (ENNReal.ofReal_le_ofReal (le_of_not_ge h))]
  rw [heq] at h
  change ENNReal.ofReal r*E≤_ at h
  have hfinite:E≠⊤:=by
    intro htop
    rw [htop,ENNReal.mul_top (by simp [hr])] at h
    exact (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) (top_unique h)
  have ht:=ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) h
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hr.le,
    ENNReal.toReal_ofReal (neg_nonneg.mpr (actualPalmClosedGraphNonpositive ρ hρ hρ1 p hp hpos a ha))] at ht
  norm_num at ht
  exact ⟨hfinite,by simpa only [neg_mul_eq_mul_neg] using ht⟩

theorem actualPalmReferenceDualBoundToTrue (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (f:GlobalCloudL2) (C:ℝ)
    (hC:∀(V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0),
      ‖inner ℂ (actualPalmCylinderLp V g hg) f‖^2≤C^2*(∑'n:ℕ,complexExchangeEnergy n (actualCloudDegreeRestriction g n)).toReal):
    ∀(V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0),
      ‖inner ℂ (actualPalmCylinderLp V g hg) f‖^2≤
        (C*Real.sqrt (500/min ((p 0+p 1)/8) ((p 2+p 3)/8)))^2*
        (-(inner ℂ (actualPalmCylinderLp V g hg) (actualPalmCylinderGeneratorLp ρ p V g hg)).re):=by
  intro V g hg
  let a:GlobalCloudL2×GlobalCloudL2:=(actualPalmCylinderLp V g hg,actualPalmCylinderGeneratorLp ρ p V g hg)
  have ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure:=
    (actualPalmCylinderGraph ρ p).le_topologicalClosure (Submodule.subset_span ⟨V,g,hg,rfl⟩)
  have h:= (actualPalmClosedGraphReferenceEnergyReal ρ hρ hρ1 p hp hpos hx hy a ha).2
  let r:=min ((p 0+p 1)/8) ((p 2+p 3)/8)
  have hr:0<r:=lt_min (div_pos hx (by norm_num)) (div_pos hy (by norm_num))
  let E:ℝ:=(∑'n:ℕ,complexExchangeEnergy n (actualCloudDegreeRestriction g n)).toReal
  let D:ℝ:=-(inner ℂ a.1 a.2).re
  change r*E≤500*D at h
  have hE:E≤(500/r)*D:=by
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hr).mpr (by linarith only [h])
  change ‖inner ℂ a.1 f‖^2≤(C*Real.sqrt (500/r))^2*D
  have hS:=Real.sq_sqrt (div_nonneg (by norm_num:0≤(500:ℝ)) hr.le)
  rw [mul_pow,hS, mul_assoc]
  exact (hC V g hg).trans (mul_le_mul_of_nonneg_left hE (sq_nonneg C))

#print axioms actualPalmClosedGraphNonpositive
#print axioms actualPalmClosedGraphReferenceEnergyReal
#print axioms actualPalmReferenceDualBoundToTrue
end
end ASEPTwoPin
