import ASEPFiniteRangeHilbertCylinderDerivative
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def asepFiniteRangeCylinderIterateLp (ρ:ℝ) (D:Finset Site) (p:Site→ℝ) (V:Finset Site)
    (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (k:ℕ):GlobalCloudL2:=
  actualPalmCylinderLp _ _ (asepFiniteRangeCylinderIterateSupport ρ D p V g hG k)

theorem asepFiniteRangeHilbertTaylor (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (p:Site→ℝ) (hp:∀i,0≤p i) (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0)
    (t:ℝ) (ht:0≤t) (hs:(8*(∑i∈D,p i))*t<1):
    asepFiniteRangeHilbertSemigroup ρ hρ hρ1 D hD p hp t ht (actualPalmCylinderLp V g hG)=
      ∑'k:ℕ,((t^k/(k.factorial:ℝ):ℝ):ℂ) • asepFiniteRangeCylinderIterateLp ρ D p V g hG k:=by
  let s:=Real.sqrt (ρ*(1-ρ))
  let F:=actualPalmSupCylinderClosedVector ρ s V g
  let J:=actualPalmSupClosureL2Map ρ hρ hρ1
  let M:=actualPalmCylinderUniformBound ρ s V g
  have hM:=actualPalmCylinderUniformBoundEval ρ s V g
  rw [←actualPalmSupCylinderClosedVectorL2 ρ hρ hρ1 V g hG,
    asepFiniteRangeHilbertSemigroupIntertwine]
  change J (asepFiniteRangeInfiniteSupStep ρ hρ hρ1 D p hp t ht F)=_
  rw [asepFiniteRangeInfiniteSupSemigroupTaylor ρ hρ hρ1 D p hp V V.card g hG (by omega) M hM t ht hs,
      J.map_tsum (asepFiniteRangeSupCylinderTaylorSummable ρ hρ hρ1 D p hp V V.card g hG (by omega) M hM t ht hs)]
  apply tsum_congr
  intro k
  rw [map_smul]
  congr 1
  exact actualPalmSupCylinderClosedVectorL2 ρ hρ hρ1 _ _ (asepFiniteRangeCylinderIterateSupport ρ D p V g hG k)

theorem asepFiniteRangeHilbertTaylorSummable (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site)
    (p:Site→ℝ) (hp:∀i,0≤p i) (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0)
    (t:ℝ) (ht:0≤t) (hs:(8*(∑i∈D,p i))*t<1):
    Summable (fun k:ℕ=>((t^k/(k.factorial:ℝ):ℝ):ℂ) • asepFiniteRangeCylinderIterateLp ρ D p V g hG k):=by
  let s:=Real.sqrt (ρ*(1-ρ))
  let M:=actualPalmCylinderUniformBound ρ s V g
  have hM:=actualPalmCylinderUniformBoundEval ρ s V g
  have H:=asepFiniteRangeSupCylinderTaylorSummable ρ hρ hρ1 D p hp V V.card g hG (by omega) M hM t ht hs
  let J:=actualPalmSupClosureL2Map ρ hρ hρ1
  have he:∀k:ℕ,J (((t^k/(k.factorial:ℝ):ℝ):ℂ) • asepFiniteRangeSupCylinderPower ρ D p V g k)=
    ((t^k/(k.factorial:ℝ):ℝ):ℂ) • asepFiniteRangeCylinderIterateLp ρ D p V g hG k:=by
    intro k
    rw [map_smul]
    congr 1
    exact actualPalmSupCylinderClosedVectorL2 ρ hρ hρ1 _ _ (asepFiniteRangeCylinderIterateSupport ρ D p V g hG k)
  simpa only [he] using J.summable H

#print axioms asepFiniteRangeHilbertTaylor
#print axioms asepFiniteRangeHilbertTaylorSummable
end
end ASEPTwoPin
