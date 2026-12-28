import ASEPActualBulkPhysicalCutoffBound
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

theorem actualBulkGlobalCutoffBound (χ1 χ2:ℝ→ℝ) (hm1:Measurable χ1) (hm2:Measurable χ2)
    (M1 M2 γ c C R:ℝ) (hR:0<R) (hM1:0≤M1) (hM2:0≤M2) (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C)
    (hχ1:∀x,0≤χ1 x∧χ1 x≤1) (hχ2:∀x,0≤χ2 x∧χ2 x≤1)
    (hLip1:∀x y,|χ1 x-χ1 y|≤M1*|x-y|) (hLip2:∀x y,|χ2 x-χ2 y|≤M2*|x-y|)
    (u:ℕ→Finset Site→ℂ) (hu:∀n,Summable fun B=>‖u n B‖^2) (hE:(∑'n,complexExchangeEnergy n (u n))≠⊤)
    (v:Site) (hv:v≠(0,0)) (hvN:neighbor (0,0) v):
    let Fu:=fun n=>actualDegreeBoundedCutoff n (actualCutoffTorusSymbol χ1 χ2 γ c C R n)
      (actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C R n) (actualCutoffTorusSymbol_bound χ1 χ2 hχ1 hχ2 γ c C R n) (u n) (hu n)
    (∑'k:ℕ,ENNReal.ofReal (‖actualBulkPhysicalPairing (k+1) v (u (k+1)) (Fu (k+2))-
      actualBulkPhysicalPairing (k+1) v (Fu (k+1)) (u (k+2))‖))≤
      ENNReal.ofReal (Real.sqrt (8800*(Real.log 3+1/γ+c+|Real.log C|+1))*((M1/2+M2)/R))*
        ∑'n,complexExchangeEnergy n (u n):=by
  intro Fu
  let E:=fun n=>complexExchangeEnergy n (u n)
  let K:=Real.sqrt (8800*(Real.log 3+1/γ+c+|Real.log C|+1))*((M1/2+M2)/R)
  have hK:0≤K:=by unfold K;positivity
  have hEn:∀n,E n≠⊤:=fun n=>ne_top_of_le_ne_top hE (ENNReal.le_tsum n)
  have hbound:∀k:ℕ,ENNReal.ofReal (‖actualBulkPhysicalPairing (k+1) v (u (k+1)) (Fu (k+2))-
      actualBulkPhysicalPairing (k+1) v (Fu (k+1)) (u (k+2))‖)≤ENNReal.ofReal (K/2)*(E (k+1)+E (k+2)):=by
    intro k
    have h:=actualBulkPhysicalCutoffBound χ1 χ2 hm1 hm2 M1 M2 γ c C R hR hM1 hM2 hγ hγ1 hc hC hχ1 hχ2 hLip1 hLip2 (k+1) (by omega)
      (u (k+1)) (u (k+2)) (hu (k+1)) (hu (k+2)) (hEn (k+1)) (hEn (k+2)) v hv hvN
    simpa [Fu,actualDegreeBoundedCutoff,Nat.add_assoc,E,K] using h
  apply (ENNReal.tsum_le_tsum hbound).trans
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_add]
  have h1:(∑'k:ℕ,E (k+1))≤∑'n,E n:=ENNReal.tsum_comp_le_tsum_of_injective (show Function.Injective (fun k:ℕ=>k+1) from fun _ _ h=>Nat.add_right_cancel h) E
  have h2:(∑'k:ℕ,E (k+2))≤∑'n,E n:=ENNReal.tsum_comp_le_tsum_of_injective (show Function.Injective (fun k:ℕ=>k+2) from fun _ _ h=>Nat.add_right_cancel h) E
  apply (mul_le_mul_left' (add_le_add h1 h2) _).trans_eq
  calc
    _=ENNReal.ofReal (K/2)*2*(∑'n,E n):=by ring
    _=ENNReal.ofReal K*(∑'n,E n):=by rw [←ENNReal.ofReal_ofNat (n:=2),←ENNReal.ofReal_mul (by positivity)];ring_nf

#print axioms actualBulkGlobalCutoffBound
end
end ASEPTwoPin
