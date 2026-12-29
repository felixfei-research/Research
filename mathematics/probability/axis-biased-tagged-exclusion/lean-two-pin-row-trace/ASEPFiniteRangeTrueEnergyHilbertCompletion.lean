import ASEPFiniteRangeArrowGradientClosedGraphExact
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem asepFiniteRangeArrowGradientCoeffSmul (ρ:ℝ) (D:Finset Site) (p:Site→ℝ) (c:ℂ) (f:Finset Site→ℂ) (e:ASEPFiniteRangeArrowIndex D):
    asepFiniteRangeArrowGradientCoeff ρ D p (c • f) e=c*asepFiniteRangeArrowGradientCoeff ρ D p f e:=by
  rcases e with ⟨i,m,B⟩
  cases m with
  | inl x=>
    unfold asepFiniteRangeArrowGradientCoeff actualPalmBulkSiteOperator
    dsimp only

    split_ifs
    · simp
    · unfold actualBulkDirectedMarkOperator actualBulkDirectedRateBlock actualOccupiedBlock actualVacancyBlock
      simp only [actualPinCreation,pinSlice,actualCloudPermutation,Pi.smul_apply,smul_eq_mul]
      repeat' split_ifs <;> ring
  | inr x=>
    unfold asepFiniteRangeArrowGradientCoeff asepFiniteRangeTagMark actualVacancyBlock
    simp only [actualCylinderPermutationDifference,actualCloudPermutation,actualPinCreation,pinSlice,Pi.smul_apply,smul_eq_mul]
    repeat' split_ifs <;> ring

def asepFiniteRangeArrowGradientLinear (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i):
    (asepFiniteRangeCylinderGraph ρ D p).topologicalClosure→ₗ[ℂ] ASEPFiniteRangeArrowL2 D where
  toFun a:=asepFiniteRangeArrowGradientGraph ρ hρ hρ1 D hD p hp hpos a.1 a.2
  map_add' a b:=by
    have hs:=asepFiniteRangeArrowGradientGraphSub ρ hρ hρ1 D hD p hp hpos (a+b).1 b.1 (a+b).2 b.2
    have he:(a+b).1-b.1=a.1:=by change (a+b-b).1=a.1;rw [add_sub_cancel_right]
    have hA:asepFiniteRangeArrowGradientGraph ρ hρ hρ1 D hD p hp hpos ((a+b).1-b.1) (Submodule.sub_mem _ (a+b).2 b.2)=
        asepFiniteRangeArrowGradientGraph ρ hρ hρ1 D hD p hp hpos a.1 a.2:=by congr 1
    rw [hA] at hs
    exact sub_eq_iff_eq_add.mp hs.symm
  map_smul' c a:=by
    apply lp.ext;funext e
    rw [lp.coeFn_smul,Pi.smul_apply]
    change asepFiniteRangeArrowGradientCoeff ρ D p ((c • a.1).1:GlobalCloudL2) e=c*asepFiniteRangeArrowGradientCoeff ρ D p a.1.1 e
    rw [show (c • a.1).1=c • a.1.1 from rfl,lp.coeFn_smul]
    exact asepFiniteRangeArrowGradientCoeffSmul ρ D p c a.1.1 e

def asepFiniteRangeTrueEnergyHilbertSubmodule (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i):Submodule ℂ (ASEPFiniteRangeArrowL2 D):=
  (LinearMap.range (asepFiniteRangeArrowGradientLinear ρ hρ hρ1 D hD p hp hpos)).topologicalClosure

theorem asepFiniteRangeTrueEnergyHilbertMem (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (a:GlobalCloudL2×GlobalCloudL2)
    (ha:a∈(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure):
    asepFiniteRangeArrowGradientGraph ρ hρ hρ1 D hD p hp hpos a ha∈asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD p hp hpos:=by
  exact (LinearMap.range (asepFiniteRangeArrowGradientLinear ρ hρ hρ1 D hD p hp hpos)).le_topologicalClosure ⟨⟨a,ha⟩,rfl⟩

#print axioms asepFiniteRangeArrowGradientCoeffSmul
#print axioms asepFiniteRangeArrowGradientLinear
#print axioms asepFiniteRangeTrueEnergyHilbertMem
end
end ASEPTwoPin
