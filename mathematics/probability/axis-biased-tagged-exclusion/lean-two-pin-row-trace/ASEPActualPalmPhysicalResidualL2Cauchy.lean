import ASEPActualPalmResidualResolventUniformApproximation
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical
set_option maxHeartbeats 1500000

theorem actualPalmReferenceEnergyLeNorm (n:ℕ) (g:GlobalCloudL2):
    complexExchangeEnergy n g≤(32*n:ℕ)*ENNReal.ofReal (‖g‖^2):=by
  have hg:Summable fun B:Finset Site=>‖g B‖^2:=by simpa using (lp.memℓp g).summable (by norm_num:0<(2:ℝ≥0∞).toReal)
  have hM:homogeneousSqMass n g≤ENNReal.ofReal (‖g‖^2):=by
    rw [show ‖g‖^2=∑'B:Finset Site,‖g B‖^2 by simpa using lp.norm_rpow_eq_tsum (by norm_num:0<(2:ℝ≥0∞).toReal) g,
      ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hg]
    unfold homogeneousSqMass;apply ENNReal.tsum_le_tsum;intro B;split_ifs <;> simp
  exact (actualReferenceEnergy_le_mass n g).trans (mul_le_mul_left' hM _)

theorem actualPalmTaggedFullPhysicalResidualNormUnitCauchy (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity p i≠0)
    (ε:ℝ) (hε:0<ε):
    ∀ᶠ lm:ℝ×ℝ in (nhdsWithin 0 (Ioi 0)) ×ˢ (nhdsWithin 0 (Ioi 0)),
      ∀g:GlobalCloudL2,‖g‖≤1→
      ‖inner ℂ g (actualPalmTaggedCorrectorResidual ρ hρ hρ1 p hp hpos lm.1 k-
        actualPalmTaggedCorrectorResidual ρ hρ hρ1 p hp hpos lm.2 k)‖<ε:=by
  filter_upwards [actualPalmTaggedFullPhysicalResidualUnitCauchy ρ hρ hρ1 p hp hpos k hv (ε/8) (by linarith)] with lm H
  intro g hg
  let c:ℂ:=1/8
  let a:=c • g
  have ha:‖a‖≤1/8:=by
    unfold a c;rw [norm_smul,norm_div,norm_one,show ‖(8:ℂ)‖=8 by norm_num]
    nlinarith
  have hs:ENNReal.ofReal (‖a‖^2)≤ENNReal.ofReal (1/64):=ENNReal.ofReal_le_ofReal (by nlinarith [norm_nonneg a])
  have hs1:(32:ℝ≥0∞)*ENNReal.ofReal (1/64)≤1:=by
    rw [←ENNReal.ofReal_ofNat (n:=32),←ENNReal.ofReal_mul (by norm_num:0≤(32:ℝ))]
    exact (ENNReal.ofReal_le_ofReal (by norm_num:32*(1/64:ℝ)≤1)).trans_eq (by norm_num)
  have hs2:(64:ℝ≥0∞)*ENNReal.ofReal (1/64)≤1:=by
    rw [←ENNReal.ofReal_ofNat (n:=64),←ENNReal.ofReal_mul (by norm_num:0≤(64:ℝ))]
    exact (ENNReal.ofReal_le_ofReal (by norm_num:64*(1/64:ℝ)≤1)).trans_eq (by norm_num)
  have h1:complexExchangeEnergy 1 a≤1:=(actualPalmReferenceEnergyLeNorm 1 a).trans
    ((mul_le_mul_left' hs _).trans (by norm_num;exact hs1))
  have h2:complexExchangeEnergy 2 a≤1:=(actualPalmReferenceEnergyLeNorm 2 a).trans
    ((mul_le_mul_left' hs _).trans (by norm_num;exact hs2))
  have h:=H a h1 h2
  unfold a c at h
  rw [inner_smul_left,norm_mul,Complex.norm_conj,norm_div,norm_one,show ‖(8:ℂ)‖=8 by norm_num] at h
  linarith

theorem actualCloudNormFromUnitInner (r:GlobalCloudL2) (ε:ℝ) (hε:0<ε)
    (h:∀g:GlobalCloudL2,‖g‖≤1→‖inner ℂ g r‖<ε):‖r‖<ε:=by
  by_cases hr:‖r‖=0
  · exact hr.trans_lt hε
  have hpR:0<‖r‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr)
  let c:ℝ:=‖r‖⁻¹
  let g:GlobalCloudL2:=(c:ℂ) • r
  have hg:‖g‖≤1:=by
    unfold g c
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hpR.le),inv_mul_cancel₀ hr]
  have hh:=h g hg
  unfold g at hh
  rw [inner_smul_left,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hpR.le),
      inner_self_eq_norm_sq_to_K,norm_pow] at hh
  change c*‖(‖r‖:ℂ)‖^2<ε at hh
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] at hh
  have hc:c*‖r‖^2=‖r‖:=by unfold c;rw [pow_two,←mul_assoc,inv_mul_cancel₀ hr,one_mul]
  rwa [hc] at hh

theorem actualCauchyFromJointDistance {α β:Type*} [PseudoMetricSpace β] (L:Filter α) [NeBot L] (f:α→β)
    (h:∀ε:ℝ,0<ε→∀ᶠ lm:α×α in L×ˢL,dist (f lm.1) (f lm.2)<ε):Cauchy (Filter.map f L):=by
  rw [Metric.cauchy_iff]
  refine ⟨inferInstance,?_⟩
  intro ε hε
  obtain ⟨t,ht,s,hs,hsub⟩:=Filter.mem_prod_iff.mp (h ε hε)
  let U:=t∩s
  refine ⟨f '' U,Filter.mem_map.mpr (mem_of_superset (inter_mem ht hs) (fun x hx=>⟨x,hx,rfl⟩)),?_⟩
  intro x hx y hy
  obtain ⟨a,ha,rfl⟩:=hx
  obtain ⟨b,hb,rfl⟩:=hy
  have hab:(a,b)∈t×ˢs:=⟨ha.1,hb.2⟩
  exact hsub hab

theorem actualPalmTaggedFullPhysicalResidualL2Cauchy (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity p i≠0):
    Cauchy (Filter.map (fun lam:ℝ=>actualPalmTaggedCorrectorResidual ρ hρ hρ1 p hp hpos lam k) (nhdsWithin 0 (Ioi 0))):=by
  apply actualCauchyFromJointDistance
  intro ε hε
  filter_upwards [actualPalmTaggedFullPhysicalResidualNormUnitCauchy ρ hρ hρ1 p hp hpos k hv ε hε] with lm h
  rw [dist_eq_norm]
  exact actualCloudNormFromUnitInner _ ε hε h

#print axioms actualPalmReferenceEnergyLeNorm
#print axioms actualPalmTaggedFullPhysicalResidualNormUnitCauchy
#print axioms actualPalmTaggedFullPhysicalResidualL2Cauchy
end
end ASEPTwoPin
