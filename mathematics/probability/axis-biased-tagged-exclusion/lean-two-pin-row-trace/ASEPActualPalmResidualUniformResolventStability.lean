import ASEPActualDegreeOnePhysicalResidualTrueEnergyCauchy
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical
set_option maxHeartbeats 1500000

theorem actualPalmGraphUnitDualResolventBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i)
    (f:GlobalCloudL2) (ε:ℝ) (hε:0<ε)
    (hdual:∀a:GlobalCloudL2×GlobalCloudL2,a∈(actualPalmCylinderGraph ρ p).topologicalClosure→
      -(inner ℂ a.1 a.2).re≤1→‖inner ℂ a.1 f‖<ε)
    (lam:ℝ) (hlam:0<lam) (u v:GlobalCloudL2)
    (hG:(u,v)∈(actualPalmCylinderGraph ρ p).topologicalClosure)
    (he:(lam:ℂ) • u-v=f):
    lam*‖u‖^2-(inner ℂ u v).re≤ε^2:=by
  let b:=lam*‖u‖^2-(inner ℂ u v).re
  have hEnergy:b=(inner ℂ u f).re:=by
    rw [←he,inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K]
    simp [b,Complex.mul_re, ←Complex.ofReal_pow]
  have hB:b≤‖inner ℂ u f‖:=hEnergy.le.trans (Complex.re_le_norm _)
  by_contra! h
  change ε^2<b at h
  have hb:0<b:=(sq_nonneg ε).trans_lt h
  let c:ℝ:=(Real.sqrt b)⁻¹
  have hcs:0<Real.sqrt b:=Real.sqrt_pos.2 hb
  have hc:0<c:=inv_pos.mpr hcs
  have hc2:c^2=b⁻¹:=by rw [show c=(Real.sqrt b)⁻¹ by rfl,inv_pow,Real.sq_sqrt hb.le]
  let a:GlobalCloudL2×GlobalCloudL2:=(c:ℂ) • (u,v)
  have ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure:=Submodule.smul_mem _ _ hG
  have hD:-(inner ℂ u v).re≤b:=by unfold b; nlinarith [mul_nonneg hlam.le (sq_nonneg ‖u‖)]
  have hA:-(inner ℂ a.1 a.2).re≤1:=by
    change -(inner ℂ ((c:ℂ) • u) ((c:ℂ) • v)).re≤1
    rw [inner_smul_left,inner_smul_right,Complex.conj_ofReal]
    have heq:-(↑c * (↑c * inner ℂ u v)).re=c^2*(-(inner ℂ u v).re):=by simp [Complex.mul_re,pow_two];ring
    rw [heq,hc2]
    exact (mul_le_mul_of_nonneg_left hD (inv_nonneg.mpr hb.le)).trans_eq (inv_mul_cancel₀ (ne_of_gt hb))
  have hsmall:=hdual a ha hA
  change ‖inner ℂ ((c:ℂ) • u) f‖<ε at hsmall
  rw [inner_smul_left,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc] at hsmall
  have hcb:c*b<ε:=(mul_le_mul_of_nonneg_left hB hc.le).trans_lt hsmall
  have hcbs:c*b=Real.sqrt b:=by
    calc
      c*b=c*(Real.sqrt b)^2:=congrArg (fun x=>c*x) (Real.sq_sqrt hb.le).symm
      _=Real.sqrt b:=by rw [show c=(Real.sqrt b)⁻¹ by rfl,pow_two,←mul_assoc,inv_mul_cancel₀ (ne_of_gt hcs),one_mul]
  rw [hcbs] at hcb
  nlinarith [Real.sq_sqrt hb.le]

theorem actualPalmResidualResolventDifferenceUniform (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity p i≠0) (ε:ℝ) (hε:0<ε):
    ∀ᶠ lm:ℝ×ℝ in (nhdsWithin 0 (Ioi 0)) ×ˢ (nhdsWithin 0 (Ioi 0)),
      ∀lam:ℝ,0<lam→∀u v:GlobalCloudL2,
      (u,v)∈(actualPalmCylinderGraph ρ p).topologicalClosure→
      (lam:ℂ) • u-v=(actualPalmTaggedCorrectorResidual ρ hρ hρ1 p hp hpos lm.1 k-
        actualPalmTaggedCorrectorResidual ρ hρ hρ1 p hp hpos lm.2 k)→
      lam*‖u‖^2-(inner ℂ u v).re≤ε^2:=by
  filter_upwards [actualPalmTaggedFullPhysicalResidualTrueUnitCauchy ρ hρ hρ1 p hp hpos hx hy k hv ε hε] with lm H
  intro lam hlam u v hG he
  exact actualPalmGraphUnitDualResolventBound ρ hρ hρ1 p hp hpos _ ε hε H lam hlam u v hG he

#print axioms actualPalmGraphUnitDualResolventBound
#print axioms actualPalmResidualResolventDifferenceUniform
end
end ASEPTwoPin
