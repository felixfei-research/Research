import ASEPActualPalmHilbertWeakLpInner
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualPalmArrowGradientCoeffSmul (ρ:ℝ) (p:Fin 4→ℝ) (c:ℂ) (f:Finset Site→ℂ) (e:ActualPalmArrowIndex):
    actualPalmArrowGradientCoeff ρ p (c • f) e=c*actualPalmArrowGradientCoeff ρ p f e:=by
  rcases e with ⟨i,m,B⟩
  cases m with
  | inl x=>
    unfold actualPalmArrowGradientCoeff actualPalmBulkSiteOperator
    dsimp only

    split_ifs
    · simp
    · unfold actualBulkDirectedMarkOperator actualBulkDirectedRateBlock actualOccupiedBlock actualVacancyBlock
      simp only [actualPinCreation,pinSlice,actualCloudPermutation,Pi.smul_apply,smul_eq_mul]
      repeat' split_ifs <;> ring
  | inr x=>
    unfold actualPalmArrowGradientCoeff actualPalmTaggedMarkOperator actualVacancyBlock
    simp only [actualPalmTaggedDifferenceExact,actualCloudPermutation,actualPinCreation,pinSlice,Pi.smul_apply,smul_eq_mul]
    repeat' split_ifs <;> ring

def actualPalmArrowGradientLinear (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i):
    (actualPalmCylinderGraph ρ p).topologicalClosure→ₗ[ℂ] ActualPalmArrowL2 where
  toFun a:=actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos a.1 a.2
  map_add' a b:=by
    have hs:=actualPalmArrowGradientGraphSub ρ hρ hρ1 p hp hpos (a+b).1 b.1 (a+b).2 b.2
    have he:(a+b).1-b.1=a.1:=by change (a+b-b).1=a.1;rw [add_sub_cancel_right]
    have hA:actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos ((a+b).1-b.1) (Submodule.sub_mem _ (a+b).2 b.2)=
        actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos a.1 a.2:=by congr 1
    rw [hA] at hs
    exact sub_eq_iff_eq_add.mp hs.symm
  map_smul' c a:=by
    apply lp.ext;funext e
    rw [lp.coeFn_smul,Pi.smul_apply]
    change actualPalmArrowGradientCoeff ρ p ((c • a.1).1:GlobalCloudL2) e=c*actualPalmArrowGradientCoeff ρ p a.1.1 e
    rw [show (c • a.1).1=c • a.1.1 from rfl,lp.coeFn_smul]
    exact actualPalmArrowGradientCoeffSmul ρ p c a.1.1 e

def actualPalmTrueEnergyHilbertSubmodule (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i):Submodule ℂ ActualPalmArrowL2:=
  (LinearMap.range (actualPalmArrowGradientLinear ρ hρ hρ1 p hp hpos)).topologicalClosure

theorem actualPalmTrueEnergyHilbertMem (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (a:GlobalCloudL2×GlobalCloudL2)
    (ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure):
    actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos a ha∈actualPalmTrueEnergyHilbertSubmodule ρ hρ hρ1 p hp hpos:=by
  exact (LinearMap.range (actualPalmArrowGradientLinear ρ hρ hρ1 p hp hpos)).le_topologicalClosure ⟨⟨a,ha⟩,rfl⟩

#print axioms actualPalmArrowGradientCoeffSmul
#print axioms actualPalmArrowGradientLinear
#print axioms actualPalmTrueEnergyHilbertMem
end
end ASEPTwoPin
