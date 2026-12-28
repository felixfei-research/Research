import ASEPActualBulkGlobalCutoffBound
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

theorem actualBulkSquaredGlobalCutoffBound (χ1 χ2:ℝ→ℝ) (hm1:Measurable χ1) (hm2:Measurable χ2)
    (M1 M2 γ c C R:ℝ) (hR:0<R) (hM1:0≤M1) (hM2:0≤M2) (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C)
    (hχ1:∀x,0≤χ1 x∧χ1 x≤1) (hχ2:∀x,0≤χ2 x∧χ2 x≤1)
    (hLip1:∀x y,|χ1 x-χ1 y|≤M1*|x-y|) (hLip2:∀x y,|χ2 x-χ2 y|≤M2*|x-y|)
    (u:ℕ→Finset Site→ℂ) (hu:∀n,Summable fun B=>‖u n B‖^2) (hE:(∑'n,complexExchangeEnergy n (u n))≠⊤)
    (v:Site) (hv:v≠(0,0)) (hvN:neighbor (0,0) v):
    let p:=fun n=>actualCutoffTorusSymbol χ1 χ2 γ c C R n
    let hp:=fun n=>actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C R n
    let hb:=fun n=>actualCutoffTorusSymbol_bound χ1 χ2 hχ1 hχ2 γ c C R n
    let Fu:=fun n=>actualDegreeBoundedCutoff n (p n) (hp n) (hb n) (u n) (hu n)
    let F2u:=fun n=>actualDegreeBoundedCutoff n (p n) (hp n) (hb n) (Fu n) (actualDegreeBoundedCutoffL2 n (p n) (hp n) (hb n) (u n) (hu n))
    (∑'k:ℕ,ENNReal.ofReal (‖actualBulkPhysicalPairing (k+1) v (u (k+1)) (F2u (k+2))-
      actualBulkPhysicalPairing (k+1) v (F2u (k+1)) (u (k+2))‖))≤
      ENNReal.ofReal (Real.sqrt (8800*(Real.log 3+1/γ+c+|Real.log C|+1))*((M1+2*M2)/R))*
        ∑'n,complexExchangeEnergy n (u n):=by
  intro p hp hb Fu F2u
  let χ1s:=fun x=>χ1 x^2
  let χ2s:=fun x=>χ2 x^2
  have h1m:Measurable χ1s:=hm1.pow_const 2
  have h2m:Measurable χ2s:=hm2.pow_const 2
  have h:=actualBulkGlobalCutoffBound χ1s χ2s h1m h2m (2*M1) (2*M2) γ c C R hR (by positivity) (by positivity) hγ hγ1 hc hC
    (actualSquaredCutoffBound χ1 hχ1) (actualSquaredCutoffBound χ2 hχ2)
    (actualCutoffSquaredLip χ1 hχ1 M1 hM1 hLip1) (actualCutoffSquaredLip χ2 hχ2 M2 hM2 hLip2) u hu hE v hv hvN
  have he:∀n,F2u n=
      actualDegreeBoundedCutoff n (actualCutoffTorusSymbol χ1s χ2s γ c C R n)
        (actualCutoffTorusSymbol_measurable χ1s χ2s h1m h2m γ c C R n)
        (actualCutoffTorusSymbol_bound χ1s χ2s (actualSquaredCutoffBound χ1 hχ1) (actualSquaredCutoffBound χ2 hχ2) γ c C R n) (u n) (hu n):=
    fun n=>actualDoubleLogSquaredCutoff χ1 χ2 hm1 hm2 hχ1 hχ2 γ c C R n (u n) (hu n)
  simp_rw [he]
  convert h using 1
  ring

#print axioms actualBulkSquaredGlobalCutoffBound
end
end ASEPTwoPin
