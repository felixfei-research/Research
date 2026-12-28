import ASEPActualBulkCenteredCoefficient
import ASEPActualBulkWeightedDirection
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

theorem actualBulkWeightedSquaredCutoffBound (χ1 χ2:ℝ→ℝ) (hm1:Measurable χ1) (hm2:Measurable χ2)
    (M1 M2 γ c C R:ℝ) (hR:0<R) (hM1:0≤M1) (hM2:0≤M2) (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C)
    (hχ1:∀x,0≤χ1 x∧χ1 x≤1) (hχ2:∀x,0≤χ2 x∧χ2 x≤1)
    (hLip1:∀x y,|χ1 x-χ1 y|≤M1*|x-y|) (hLip2:∀x y,|χ2 x-χ2 y|≤M2*|x-y|)
    (u:ℕ→Finset Site→ℂ) (hu:∀n,Summable fun B=>‖u n B‖^2) (hE:(∑'n,complexExchangeEnergy n (u n))≠⊤)
    (S:Finset Site) (w:Site→ℂ) (hS:∀v∈S,v≠(0,0)∧neighbor (0,0) v):
    let p:=fun n=>actualCutoffTorusSymbol χ1 χ2 γ c C R n
    let hp:=fun n=>actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C R n
    let hb:=fun n=>actualCutoffTorusSymbol_bound χ1 χ2 hχ1 hχ2 γ c C R n
    let Fu:=fun n=>actualDegreeBoundedCutoff n (p n) (hp n) (hb n) (u n) (hu n)
    let F2u:=fun n=>actualDegreeBoundedCutoff n (p n) (hp n) (hb n) (Fu n) (actualDegreeBoundedCutoffL2 n (p n) (hp n) (hb n) (u n) (hu n))
    (∑'k:ℕ,ENNReal.ofReal (‖actualBulkWeightedPair S w (k+1) (u (k+1)) (F2u (k+2))-
      actualBulkWeightedPair S w (k+1) (F2u (k+1)) (u (k+2))‖))≤
      (∑v∈S,ENNReal.ofReal (‖w v‖)) *
        (ENNReal.ofReal (Real.sqrt (8800*(Real.log 3+1/γ+c+|Real.log C|+1))*((M1+2*M2)/R))*
        ∑'n,complexExchangeEnergy n (u n)):=by
  intro p hp hb Fu F2u
  apply actualBulkWeightedGlobalDifference S w u F2u
  intro v hv
  exact actualBulkSquaredGlobalCutoffBound χ1 χ2 hm1 hm2 M1 M2 γ c C R hR hM1 hM2 hγ hγ1 hc hC hχ1 hχ2 hLip1 hLip2 u hu hE v (hS v hv).1 (hS v hv).2

theorem actualBulkWeightedCutoffBound (χ1 χ2:ℝ→ℝ) (hm1:Measurable χ1) (hm2:Measurable χ2)
    (M1 M2 γ c C R:ℝ) (hR:0<R) (hM1:0≤M1) (hM2:0≤M2) (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C)
    (hχ1:∀x,0≤χ1 x∧χ1 x≤1) (hχ2:∀x,0≤χ2 x∧χ2 x≤1)
    (hLip1:∀x y,|χ1 x-χ1 y|≤M1*|x-y|) (hLip2:∀x y,|χ2 x-χ2 y|≤M2*|x-y|)
    (u:ℕ→Finset Site→ℂ) (hu:∀n,Summable fun B=>‖u n B‖^2) (hE:(∑'n,complexExchangeEnergy n (u n))≠⊤)
    (S:Finset Site) (w:Site→ℂ) (hS:∀v∈S,v≠(0,0)∧neighbor (0,0) v):
    let Fu:=fun n=>actualDegreeBoundedCutoff n (actualCutoffTorusSymbol χ1 χ2 γ c C R n)
      (actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C R n) (actualCutoffTorusSymbol_bound χ1 χ2 hχ1 hχ2 γ c C R n) (u n) (hu n)
    (∑'k:ℕ,ENNReal.ofReal (‖actualBulkWeightedPair S w (k+1) (u (k+1)) (Fu (k+2))-
      actualBulkWeightedPair S w (k+1) (Fu (k+1)) (u (k+2))‖))≤
      (∑v∈S,ENNReal.ofReal (‖w v‖)) *
        (ENNReal.ofReal (Real.sqrt (8800*(Real.log 3+1/γ+c+|Real.log C|+1))*((M1/2+M2)/R))*
        ∑'n,complexExchangeEnergy n (u n)):=by
  intro Fu
  apply actualBulkWeightedGlobalDifference S w u Fu
  intro v hv
  exact actualBulkGlobalCutoffBound χ1 χ2 hm1 hm2 M1 M2 γ c C R hR hM1 hM2 hγ hγ1 hc hC hχ1 hχ2 hLip1 hLip2 u hu hE v (hS v hv).1 (hS v hv).2

#print axioms actualBulkWeightedSquaredCutoffBound
#print axioms actualBulkWeightedCutoffBound
end
end ASEPTwoPin
