import ASEPActualCutoffSquared
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualSquaredCutoffBound (χ:ℝ→ℝ) (hb:∀x,0≤χ x∧χ x≤1) (x:ℝ):0≤χ x^2∧χ x^2≤1:=
  ⟨sq_nonneg _,by nlinarith [(hb x).1,(hb x).2,mul_nonneg (hb x).1 (sub_nonneg.mpr (hb x).2)]⟩

theorem actualDoubleLogSquaredCutoff (χ1 χ2:ℝ→ℝ) (hm1:Measurable χ1) (hm2:Measurable χ2)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1) (γ c C R:ℝ) (n:ℕ)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    let p:=actualCutoffTorusSymbol χ1 χ2 γ c C R n
    let hp:=actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C R n
    let hb:=actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C R n
    actualDegreeBoundedCutoff n p hp hb (actualDegreeBoundedCutoff n p hp hb g hg) (actualDegreeBoundedCutoffL2 n p hp hb g hg)=
      actualDegreeBoundedCutoff n (actualCutoffTorusSymbol (fun x=>χ1 x^2) (fun x=>χ2 x^2) γ c C R n)
        (actualCutoffTorusSymbol_measurable _ _ (hm1.pow_const 2) (hm2.pow_const 2) γ c C R n)
        (actualCutoffTorusSymbol_bound _ _ (actualSquaredCutoffBound χ1 hb1) (actualSquaredCutoffBound χ2 hb2) γ c C R n) g hg:=by
  intro p hp hb
  rw [actualDegreeBoundedCutoff_sq]
  congr 1
  funext z
  exact (actualCutoffTorusSymbol_sq χ1 χ2 γ c C R n z).symm

#print axioms actualDoubleLogSquaredCutoff
end
end ASEPTwoPin
