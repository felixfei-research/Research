import ASEPActualPalmSymmetricGraphEnergyDual
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical
set_option maxHeartbeats 1500000

theorem actualPalmSymmetricResidualImageL2 (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (f:GlobalCloudL2) (C:ℝ)
    (hC:∀a:GlobalCloudL2×GlobalCloudL2,a∈(actualPalmCylinderGraph ρ (actualPalmSymmetricRate p)).topologicalClosure→
      ‖inner ℂ a.1 f‖^2≤C^2*actualPalmGraphEnergy a):
    let R:=fun lam=>actualPalmSymmetricResidualPairAllMass ρ hρ hρ1 p hp hpos lam f
    Tendsto (fun lam:ℝ=>-(R lam).2) (nhdsWithin 0 (Ioi 0)) (𝓝 f):=by
  intro R
  let L:=nhdsWithin (0:ℝ) (Ioi 0)
  have hposL:∀ᶠlam:ℝ in L,0<lam:=self_mem_nhdsWithin
  have hsmall:∀ᶠlam:ℝ in L,lam<1:=nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num:0<(1:ℝ)))
  have hmass: Tendsto (fun lam:ℝ=>lam*‖(R lam).1‖^2) L (𝓝 0):=
    (actualPalmSymmetricResolventMassAndEnergyCauchy ρ hρ hρ1 p hp hpos f C hC).1
  have hLam: Tendsto (fun lam:ℝ=>(lam:ℂ) • (R lam).1) L (𝓝 0):=by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hes:∀ᶠlam:ℝ in L,lam*‖(R lam).1‖^2<ε^2:=hmass (Iio_mem_nhds (sq_pos_of_pos hε))
    filter_upwards [hposL,hsmall,hes] with lam hlam hl1 hes
    rw [dist_zero_right,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hlam]
    have hsq:(lam*‖(R lam).1‖)^2<ε^2:=by
      have hh:=mul_le_mul_of_nonneg_right hl1.le (mul_nonneg hlam.le (sq_nonneg ‖(R lam).1‖))
      nlinarith
    exact (sq_lt_sq₀ (mul_nonneg hlam.le (norm_nonneg _)) hε.le).mp hsq
  have hconst:Tendsto (fun _:ℝ=>f) L (𝓝 f):=tendsto_const_nhds
  have h:=hconst.sub hLam
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [hposL] with lam hlam
  have ha:=actualPalmSymmetricResidualPairAllMassSpec ρ hρ hρ1 p hp hpos lam hlam f
  change f-(lam:ℂ) • (R lam).1=-(R lam).2
  rw [←ha.2]
  abel

theorem actualPalmSymmetricResidualImageDual (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (f:GlobalCloudL2) (C:ℝ)
    (hC:∀a:GlobalCloudL2×GlobalCloudL2,a∈(actualPalmCylinderGraph ρ (actualPalmSymmetricRate p)).topologicalClosure→
      ‖inner ℂ a.1 f‖^2≤C^2*actualPalmGraphEnergy a) (ε:ℝ) (hε:0<ε):
    let R:=fun lam=>actualPalmSymmetricResidualPairAllMass ρ hρ hρ1 p hp hpos lam f
    ∀ᶠlam:ℝ in nhdsWithin 0 (Ioi 0),∀g:GlobalCloudL2×GlobalCloudL2,
      g∈(actualPalmCylinderGraph ρ (actualPalmSymmetricRate p)).topologicalClosure→actualPalmGraphEnergy g≤1→
      ‖inner ℂ g.1 (f+(R lam).2)‖<ε:=by
  intro R
  let L:=nhdsWithin (0:ℝ) (Ioi 0)
  haveI:NeBot L:=by unfold L;infer_instance
  let δ:=ε/4
  have hδ:0<δ:=by unfold δ;linarith
  have hCauchy:= (actualPalmSymmetricResolventMassAndEnergyCauchy ρ hρ hρ1 p hp hpos f C hC).2
  have hEv:∀ᶠlm:ℝ×ℝ in L×ˢL,actualPalmGraphEnergy (R lm.1-R lm.2)<δ^2:=
    hCauchy (Iio_mem_nhds (sq_pos_of_pos hδ))
  obtain ⟨P,hP,Q,hQ,hPQ⟩:=Filter.eventually_prod_iff.mp hEv
  have hposL:∀ᶠlam:ℝ in L,0<lam:=self_mem_nhdsWithin
  filter_upwards [hP,hposL] with lam hPl hlam
  intro g hg hG
  have ha:=actualPalmSymmetricResidualPairAllMassSpec ρ hρ hρ1 p hp hpos lam hlam f
  have hcont:Continuous (fun x:GlobalCloudL2=>‖inner ℂ g.1 (x+(R lam).2)‖):=
    (continuous_const.inner (continuous_id.add continuous_const)).norm
  have hlim:Tendsto (fun mu:ℝ=>‖inner ℂ g.1 (-(R mu).2+(R lam).2)‖) L (𝓝 ‖inner ℂ g.1 (f+(R lam).2)‖):=
    (hcont.tendsto f).comp (actualPalmSymmetricResidualImageL2 ρ hρ hρ1 p hp hpos f C hC)
  have hB:∀ᶠmu:ℝ in L,‖inner ℂ g.1 (-(R mu).2+(R lam).2)‖≤2*δ:=by
    filter_upwards [hQ,hposL] with mu hQm hmu
    have hb:=actualPalmSymmetricResidualPairAllMassSpec ρ hρ hρ1 p hp hpos mu hmu f
    have h:=actualPalmSymmetricGraphSmallEnergyDual ρ hρ hρ1 p hp hpos g (R lam-R mu) hg
      (Submodule.sub_mem _ ha.1 hb.1) δ hδ (hPQ hPl hQm).le hG
    change ‖inner ℂ g.1 ((R lam).2-(R mu).2)‖≤2*δ at h
    simpa only [sub_eq_add_neg,add_comm] using h
  exact (le_of_tendsto hlim hB).trans_lt (by unfold δ;linarith)

theorem actualPalmActualResidualSymmetricImageApproximation (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity p i≠0) (ε:ℝ) (hε:0<ε):
    let f:=actualPalmTaggedResidualLimit ρ hρ hρ1 p hp hpos k hv
    let R:=fun lam=>actualPalmSymmetricResidualPairAllMass ρ hρ hρ1 p hp hpos lam f
    Tendsto (fun lam:ℝ=>-(R lam).2) (nhdsWithin 0 (Ioi 0)) (𝓝 f) ∧
    (∀ᶠlam:ℝ in nhdsWithin 0 (Ioi 0),∀g:GlobalCloudL2×GlobalCloudL2,
      g∈(actualPalmCylinderGraph ρ (actualPalmSymmetricRate p)).topologicalClosure→actualPalmGraphEnergy g≤1→
      ‖inner ℂ g.1 (f+(R lam).2)‖<ε):=by
  obtain ⟨C,_,hC⟩:=actualPalmResidualSymmetricGraphDual ρ hρ hρ1 p hp hpos hx hy k hv
  exact ⟨actualPalmSymmetricResidualImageL2 ρ hρ hρ1 p hp hpos _ C hC,
    actualPalmSymmetricResidualImageDual ρ hρ hρ1 p hp hpos _ C hC ε hε⟩

#print axioms actualPalmSymmetricResidualImageL2
#print axioms actualPalmSymmetricResidualImageDual
#print axioms actualPalmActualResidualSymmetricImageApproximation
end
end ASEPTwoPin
