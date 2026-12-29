import ASEPActualDegreeOnePhysicalResidualAllCloudCauchy
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical
set_option maxHeartbeats 2000000

theorem actualReferenceExchangeEnergySmul (n:ℕ) (g:GlobalCloudL2) (c:ℂ):
    complexExchangeEnergy n (c • g:GlobalCloudL2)=ENNReal.ofReal (‖c‖^2)*complexExchangeEnergy n g:=by
  unfold complexExchangeEnergy
  rw [←ENNReal.tsum_mul_left]
  apply tsum_congr
  intro e
  split_ifs with he
  · simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,←mul_sub,norm_mul,mul_pow,ENNReal.ofReal_mul (sq_nonneg _)]
  · simp

theorem actualPalmTaggedFullPhysicalResidualTrueUnitCauchy (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity p i≠0) (ε:ℝ) (hε:0<ε):
    ∀ᶠ lm:ℝ×ℝ in (nhdsWithin 0 (Ioi 0)) ×ˢ (nhdsWithin 0 (Ioi 0)),
      ∀a:GlobalCloudL2×GlobalCloudL2,a∈(actualPalmCylinderGraph ρ p).topologicalClosure→
        -(inner ℂ a.1 a.2).re≤1→
      ‖inner ℂ a.1 (actualPalmTaggedCorrectorResidual ρ hρ hρ1 p hp hpos lm.1 k-
        actualPalmTaggedCorrectorResidual ρ hρ hρ1 p hp hpos lm.2 k)‖<ε:=by
  let r:=min ((p 0+p 1)/8) ((p 2+p 3)/8)
  have hr:0<r:=lt_min (div_pos hx (by norm_num)) (div_pos hy (by norm_num))
  let c:=Real.sqrt (r/500)
  have hc:0<c:=Real.sqrt_pos.2 (div_pos hr (by norm_num))
  have hc2:c^2=r/500:=Real.sq_sqrt (div_nonneg hr.le (by norm_num))
  have H:=actualPalmTaggedFullPhysicalResidualUnitCauchy ρ hρ hρ1 p hp hpos k hv (c*ε) (mul_pos hc hε)
  filter_upwards [H] with lm H
  intro a ha hD
  let E:=∑'n:ℕ,complexExchangeEnergy n (actualCloudDegreeRestriction a.1 n)
  have hE:=actualPalmClosedGraphReferenceEnergyBound ρ hρ hρ1 p hp hpos a ha
  have heq:min (ENNReal.ofReal ((p 0+p 1)/8)) (ENNReal.ofReal ((p 2+p 3)/8))=ENNReal.ofReal r:=by
    unfold r
    by_cases h:((p 0+p 1)/8)≤((p 2+p 3)/8)
    · rw [min_eq_left h,min_eq_left (ENNReal.ofReal_le_ofReal h)]
    · rw [min_eq_right (le_of_not_ge h),min_eq_right (ENNReal.ofReal_le_ofReal (le_of_not_ge h))]
  rw [heq] at hE
  have hE':ENNReal.ofReal r*E≤500:=by
    apply hE.trans
    exact (mul_le_mul_left' (ENNReal.ofReal_le_ofReal hD) 500).trans_eq (by norm_num)
  have hs:∀n,complexExchangeEnergy n ((c:ℂ) • a.1:GlobalCloudL2)≤1:=by
    intro n
    have hsingle:complexExchangeEnergy n a.1≤E:=by
      rw [←actualPalmReferenceEnergyDegreeRestriction n a.1]
      exact ENNReal.le_tsum n
    have hbound:ENNReal.ofReal r*complexExchangeEnergy n a.1≤500:=(mul_le_mul_left' hsingle _).trans hE'
    rw [actualReferenceExchangeEnergySmul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc,hc2,
      ENNReal.ofReal_div_of_pos (by norm_num:0<(500:ℝ)),ENNReal.ofReal_ofNat]
    calc
      _=(ENNReal.ofReal r*complexExchangeEnergy n a.1)/500:=by rw [div_eq_mul_inv,div_eq_mul_inv];ac_rfl
      _≤500/500:=ENNReal.div_le_div_right hbound 500
      _=1:=ENNReal.div_self (by norm_num) (by norm_num)
  have h:=H ((c:ℂ) • a.1) (hs 1) (hs 2)
  rw [inner_smul_left,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc] at h
  exact (mul_lt_mul_iff_right₀ hc).mp h

#print axioms actualReferenceExchangeEnergySmul
#print axioms actualPalmTaggedFullPhysicalResidualTrueUnitCauchy
end
end ASEPTwoPin
