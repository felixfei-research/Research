import ASEPActualPalmSymmetricResidualResolventLimit
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical
set_option maxHeartbeats 1000000

theorem actualPalmSymmetricResolventMassAndEnergyCauchy (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (f:GlobalCloudL2) (C:ℝ)
    (hC:∀a:GlobalCloudL2×GlobalCloudL2,a∈(actualPalmCylinderGraph ρ (actualPalmSymmetricRate p)).topologicalClosure→
      ‖inner ℂ a.1 f‖^2≤C^2*actualPalmGraphEnergy a):
    let R:=fun lam=>actualPalmSymmetricResidualPairAllMass ρ hρ hρ1 p hp hpos lam f
    Tendsto (fun lam:ℝ=>lam*‖(R lam).1‖^2) (nhdsWithin 0 (Ioi 0)) (𝓝 0) ∧
    Tendsto (fun lm:ℝ×ℝ=>actualPalmGraphEnergy (R lm.1-R lm.2))
      ((nhdsWithin 0 (Ioi 0))×ˢ(nhdsWithin 0 (Ioi 0))) (𝓝 0):=by
  intro R
  let L:=nhdsWithin (0:ℝ) (Ioi 0)
  let M:=fun lam=>(inner ℂ (R lam).1 f).re
  let s:=actualPalmSymmetricRate p
  have hs:=actualPalmSymmetricRateNonneg p hp
  have hspos:0<∑i:Fin 4,s i:=by unfold s;rw [actualPalmSymmetricRateSum];exact hpos
  have hposL:∀ᶠlam:ℝ in L,0<lam:=self_mem_nhdsWithin
  have hsmallL (r:ℝ) (hr:0<r):∀ᶠlam:ℝ in L,lam<r:=(nhdsWithin_le_nhds (Iio_mem_nhds hr))
  have hM (lam mu:ℝ) (hlam:0<lam) (hmu:0<mu) (hlm:lam≤mu):
    M mu+(mu-lam)*‖(R mu).1‖^2≤M lam ∧
      actualPalmGraphEnergy (R lam-R mu)≤M lam-M mu:=by
    have ha:=actualPalmSymmetricResidualPairAllMassSpec ρ hρ hρ1 p hp hpos lam hlam f
    have hb:=actualPalmSymmetricResidualPairAllMassSpec ρ hρ hρ1 p hp hpos mu hmu f
    exact actualPalmSymmetricResolventMonotone ρ hρ hρ1 p hp hpos f lam mu hlam hmu hlm _ _ ha.1 hb.1 ha.2 hb.2
  constructor
  · rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨r,hr,H⟩:=actualPalmSymmetricScalarNearSup ρ hρ hρ1 p hp hpos f C hC (ε/2) (by linarith)
    filter_upwards [hposL,hsmallL r hr] with lam hlam hlr
    have hh:=H (lam/2) lam (by linarith) (by linarith) hlam hlr
    have hmono:=(hM (lam/2) lam (by linarith) hlam (by linarith)).1
    have hlt:lam*‖(R lam).1‖^2<ε:=by
      rw [abs_lt] at hh
      linarith
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg hlam.le (sq_nonneg _))]
    exact hlt
  · rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨r,hr,H⟩:=actualPalmSymmetricScalarNearSup ρ hρ hρ1 p hp hpos f C hC ε hε
    have hF:∀ᶠlm:ℝ×ℝ in L×ˢL,0<lm.1∧lm.1<r:=tendsto_fst.eventually (hposL.and (hsmallL r hr))
    have hS:∀ᶠlm:ℝ×ℝ in L×ˢL,0<lm.2∧lm.2<r:=tendsto_snd.eventually (hposL.and (hsmallL r hr))
    filter_upwards [hF,hS] with lm h1 h2
    have ha:=actualPalmSymmetricResidualPairAllMassSpec ρ hρ hρ1 p hp hpos lm.1 h1.1 f
    have hb:=actualPalmSymmetricResidualPairAllMassSpec ρ hρ hρ1 p hp hpos lm.2 h2.1 f
    have hE:=actualPalmGraphEnergyNonneg ρ hρ hρ1 s hs hspos (R lm.1-R lm.2) (Submodule.sub_mem _ ha.1 hb.1)
    have hh:=H lm.1 lm.2 h1.1 h1.2 h2.1 h2.2
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hE]
    rw [abs_lt] at hh
    by_cases h:lm.1≤lm.2
    · exact ((hM lm.1 lm.2 h1.1 h2.1 h).2).trans_lt hh.2
    · rw [←actualPalmGraphEnergyNeg (R lm.1-R lm.2),neg_sub]
      apply ((hM lm.2 lm.1 h2.1 h1.1 (le_of_not_ge h)).2).trans_lt
      linarith

theorem actualPalmActualFixedResidualSymmetricStrongEnergy (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity p i≠0):
    let R:=fun lam=>actualPalmSymmetricResidualPairAllMass ρ hρ hρ1 p hp hpos lam
      (actualPalmTaggedResidualLimit ρ hρ hρ1 p hp hpos k hv)
    Tendsto (fun lam:ℝ=>lam*‖(R lam).1‖^2) (nhdsWithin 0 (Ioi 0)) (𝓝 0) ∧
    Tendsto (fun lm:ℝ×ℝ=>actualPalmGraphEnergy (R lm.1-R lm.2))
      ((nhdsWithin 0 (Ioi 0))×ˢ(nhdsWithin 0 (Ioi 0))) (𝓝 0):=by
  obtain ⟨C,_,hC⟩:=actualPalmResidualSymmetricGraphDual ρ hρ hρ1 p hp hpos hx hy k hv
  exact actualPalmSymmetricResolventMassAndEnergyCauchy ρ hρ hρ1 p hp hpos _ C hC

#print axioms actualPalmSymmetricResolventMassAndEnergyCauchy
#print axioms actualPalmActualFixedResidualSymmetricStrongEnergy
end
end ASEPTwoPin
