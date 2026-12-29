import ASEPActualPalmResidualAbsoluteDual
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical
set_option maxHeartbeats 1000000

theorem actualPalmResidualLimitReferenceAbsolute (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity p i≠0)
    (g:GlobalCloudL2) (hE1:complexExchangeEnergy 1 g≤1) (hE2:complexExchangeEnergy 2 g≤1):
    ENNReal.ofReal ‖inner ℂ g (actualPalmTaggedResidualLimit ρ hρ hρ1 p hp hpos k hv)‖≤actualPalmResidualUniformDualConstant ρ p k:=by
  let L:=nhdsWithin (0:ℝ) (Ioi 0)
  haveI:NeBot L:=by unfold L;infer_instance
  have hcont:Continuous (fun b:GlobalCloudL2=>ENNReal.ofReal ‖inner ℂ g b‖):=
    ENNReal.continuous_ofReal.comp ((continuous_const.inner continuous_id).norm)
  have hlim: Tendsto (fun lam:ℝ=>ENNReal.ofReal ‖inner ℂ g (actualPalmTaggedCorrectorResidual ρ hρ hρ1 p hp hpos lam k)‖)
      L (𝓝 (ENNReal.ofReal ‖inner ℂ g (actualPalmTaggedResidualLimit ρ hρ hρ1 p hp hpos k hv)‖)):=
    (hcont.tendsto _).comp (actualPalmTaggedResidualLimitStrong ρ hρ hρ1 p hp hpos k hv)
  apply le_of_tendsto hlim
  filter_upwards [show ∀ᶠlam:ℝ in L,0<lam from self_mem_nhdsWithin] with lam hlam
  exact actualPalmResidualReferenceUnitAbsolute ρ hρ hρ1 p hp hpos k hv lam hlam g hE1 hE2

theorem actualPalmResidualLimitTrueAbsolute (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity p i≠0):
    ∃C:ℝ,0<C∧∀a:GlobalCloudL2×GlobalCloudL2,a∈(actualPalmCylinderGraph ρ p).topologicalClosure→
      actualPalmGraphEnergy a≤1→‖inner ℂ a.1 (actualPalmTaggedResidualLimit ρ hρ hρ1 p hp hpos k hv)‖<C:=by
  let r:=min ((p 0+p 1)/8) ((p 2+p 3)/8)
  have hr:0<r:=lt_min (div_pos hx (by norm_num)) (div_pos hy (by norm_num))
  let c:=Real.sqrt (r/500)
  have hc:0<c:=Real.sqrt_pos.2 (div_pos hr (by norm_num))
  have hc2:c^2=r/500:=Real.sq_sqrt (div_nonneg hr.le (by norm_num))
  let K:=actualPalmResidualUniformDualConstant ρ p k
  have hK:K≠⊤:=actualPalmResidualUniformDualConstantFinite ρ hρ p k hv
  refine ⟨(K.toReal+1)/c,div_pos (by positivity) hc,?_⟩
  intro a ha hD
  let E:=∑'n:ℕ,complexExchangeEnergy n (actualCloudDegreeRestriction a.1 n)
  have hE:=actualPalmClosedGraphReferenceEnergyBound ρ hρ hρ1 p hp hpos a ha
  have heq:min (ENNReal.ofReal ((p 0+p 1)/8)) (ENNReal.ofReal ((p 2+p 3)/8))=ENNReal.ofReal r:=by
    unfold r
    by_cases h:((p 0+p 1)/8)≤((p 2+p 3)/8)
    · rw [min_eq_left h,min_eq_left (ENNReal.ofReal_le_ofReal h)]
    · rw [min_eq_right (le_of_not_ge h),min_eq_right (ENNReal.ofReal_le_ofReal (le_of_not_ge h))]
  rw [heq] at hE
  have hE':ENNReal.ofReal r*E≤500:=
    hE.trans ((mul_le_mul_left' (ENNReal.ofReal_le_ofReal hD) 500).trans_eq (by norm_num))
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
  have h:=actualPalmResidualLimitReferenceAbsolute ρ hρ hρ1 p hp hpos k hv ((c:ℂ) • a.1) (hs 1) (hs 2)
  have hh:=ENNReal.toReal_mono hK h
  rw [ENNReal.toReal_ofReal (norm_nonneg _),inner_smul_left,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc] at hh
  apply (lt_div_iff₀ hc).mpr
  linarith

theorem actualPalmFixedResidualResolventUniformBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity p i≠0):
    ∃C:ℝ,0<C∧∀lam:ℝ,∀hlam:0<lam,
      actualPalmGraphMassEnergy lam (actualPalmPhysicalResolventPair ρ hρ hρ1 p hp hpos lam hlam
        (actualPalmTaggedResidualLimit ρ hρ hρ1 p hp hpos k hv))≤C^2:=by
  obtain ⟨C,hC,H⟩:=actualPalmResidualLimitTrueAbsolute ρ hρ hρ1 p hp hpos hx hy k hv
  refine ⟨C,hC,?_⟩
  intro lam hlam
  let f:=actualPalmTaggedResidualLimit ρ hρ hρ1 p hp hpos k hv
  let a:=actualPalmPhysicalResolventPair ρ hρ hρ1 p hp hpos lam hlam f
  have ha:=actualPalmPhysicalResolventPairSpec ρ hρ hρ1 p hp hpos lam hlam f
  exact actualPalmGraphUnitDualResolventBound ρ hρ hρ1 p hp hpos f C hC H lam hlam a.1 a.2 ha.1 ha.2

theorem actualPalmResidualToFixedSourceResolventUniformApproximation (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity p i≠0) (ε:ℝ) (hε:0<ε):
    ∀ᶠ mu:ℝ in nhdsWithin 0 (Ioi 0),∀lam:ℝ,∀hlam:0<lam,
      actualPalmGraphMassEnergy lam
        (actualPalmPhysicalResolventPair ρ hρ hρ1 p hp hpos lam hlam (actualPalmTaggedCorrectorResidual ρ hρ hρ1 p hp hpos mu k)-
        actualPalmPhysicalResolventPair ρ hρ hρ1 p hp hpos lam hlam (actualPalmTaggedResidualLimit ρ hρ hρ1 p hp hpos k hv))≤ε^2:=by
  filter_upwards [actualPalmTaggedResidualLimitTrueUnit ρ hρ hρ1 p hp hpos hx hy k hv ε hε] with mu H
  intro lam hlam
  let R:=actualPalmPhysicalResolventPair ρ hρ hρ1 p hp hpos lam hlam
  let f:=actualPalmTaggedCorrectorResidual ρ hρ hρ1 p hp hpos mu k
  let g:=actualPalmTaggedResidualLimit ρ hρ hρ1 p hp hpos k hv
  let a:=R (f-g)
  have ha:=actualPalmPhysicalResolventPairSpec ρ hρ hρ1 p hp hpos lam hlam (f-g)
  have h:=actualPalmGraphUnitDualResolventBound ρ hρ hρ1 p hp hpos (f-g) ε hε H lam hlam a.1 a.2 ha.1 ha.2
  change actualPalmGraphMassEnergy lam (R f-R g)≤ε^2
  rw [←actualPalmPhysicalResolventPairSub ρ hρ hρ1 p hp hpos lam hlam f g]
  exact h

#print axioms actualPalmResidualLimitReferenceAbsolute
#print axioms actualPalmResidualLimitTrueAbsolute
#print axioms actualPalmFixedResidualResolventUniformBound
#print axioms actualPalmResidualToFixedSourceResolventUniformApproximation
end
end ASEPTwoPin
