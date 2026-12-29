import ASEPActualPalmSymmetricResidualImageApproximation
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical
set_option maxHeartbeats 1000000

theorem actualPalmGraphEnergyNormUpper (a:GlobalCloudL2×GlobalCloudL2):
    actualPalmGraphEnergy a≤‖a‖^2:=by
  unfold actualPalmGraphEnergy
  have h:-(inner ℂ a.1 a.2).re≤‖inner ℂ a.1 a.2‖:=by
    simpa only [Complex.neg_re,norm_neg] using Complex.re_le_norm (-inner ℂ a.1 a.2)
  apply h.trans
  apply (norm_inner_le_norm _ _).trans
  rw [Prod.norm_def,pow_two]
  exact mul_le_mul (le_max_left _ _) (le_max_right _ _) (norm_nonneg _) ((norm_nonneg a.1).trans (le_max_left _ _))

theorem actualPalmSymmetricUnitDualTransferTrue (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (f:GlobalCloudL2) (C:ℝ) (hC:0<C)
    (h:∀a:GlobalCloudL2×GlobalCloudL2,a∈(actualPalmCylinderGraph ρ (actualPalmSymmetricRate p)).topologicalClosure→
      actualPalmGraphEnergy a≤1→‖inner ℂ a.1 f‖<C)
    (a:GlobalCloudL2×GlobalCloudL2) (ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure):
    ‖inner ℂ a.1 f‖^2≤C^2*actualPalmGraphEnergy a:=by
  let s:=actualPalmSymmetricRate p
  have hs:=actualPalmSymmetricRateNonneg p hp
  have hspos:0<∑i:Fin 4,s i:=by unfold s;rw [actualPalmSymmetricRateSum];exact hpos
  apply actualPalmClosedGraphDualBound ρ hρ hρ1 p hp hpos f C _ a ha
  intro V g hg
  let q:GlobalCloudL2×GlobalCloudL2:=(actualPalmCylinderLp V g hg,actualPalmCylinderGeneratorLp ρ s V g hg)
  have hq:q∈(actualPalmCylinderGraph ρ s).topologicalClosure:=
    (actualPalmCylinderGraph ρ s).le_topologicalClosure (Submodule.subset_span ⟨V,g,hg,rfl⟩)
  have hE:=actualPalmGraphEnergyNonneg ρ hρ hρ1 s hs hspos q hq
  have hD:=actualPalmGraphUnitDualSquared ρ s f C hC h q hq hE
  change ‖inner ℂ q.1 f‖^2≤C^2*actualPalmGraphEnergy (actualPalmCylinderLp V g hg,actualPalmCylinderGeneratorLp ρ p V g hg)
  rw [←actualPalmCylinderSymmetricTrueEnergy]
  exact hD

theorem actualPalmSymmetricResidualCylinderApproximation (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity p i≠0) (ε:ℝ) (hε:0<ε):
    let b:=actualPalmTaggedResidualLimit ρ hρ hρ1 p hp hpos k hv
    ∃V:Finset Site,∃g:Finset Site→ℂ,∃hg:∀B,¬B⊆V→g B=0,
      let f:=b+actualPalmCylinderGeneratorLp ρ (actualPalmSymmetricRate p) V g hg
      ‖f‖<ε ∧
      ∀a:GlobalCloudL2×GlobalCloudL2,a∈(actualPalmCylinderGraph ρ p).topologicalClosure→
        ‖inner ℂ a.1 f‖^2≤ε^2*actualPalmGraphEnergy a:=by
  intro b
  let s:=actualPalmSymmetricRate p
  let R:=fun lam=>actualPalmSymmetricResidualPairAllMass ρ hρ hρ1 p hp hpos lam b
  let L:=nhdsWithin (0:ℝ) (Ioi 0)
  haveI:NeBot L:=by unfold L;infer_instance
  have hposL:∀ᶠlam:ℝ in L,0<lam:=self_mem_nhdsWithin
  have hh:=actualPalmActualResidualSymmetricImageApproximation ρ hρ hρ1 p hp hpos hx hy k hv (ε/2) (by linarith)
  have hnorm:∀ᶠlam:ℝ in L,‖b+(R lam).2‖<ε/2:=by
    have h:∀ᶠlam:ℝ in L,dist (-(R lam).2) b<ε/2:=Metric.tendsto_nhds.mp hh.1 _ (by linarith)
    filter_upwards [h] with lam h
    rw [dist_eq_norm,←norm_neg,neg_sub] at h
    simpa [sub_eq_add_neg] using h
  have hEv:∀ᶠlam:ℝ in L,0<lam ∧ ‖b+(R lam).2‖<ε/2 ∧
      (∀t:GlobalCloudL2×GlobalCloudL2,t∈(actualPalmCylinderGraph ρ s).topologicalClosure→actualPalmGraphEnergy t≤1→
        ‖inner ℂ t.1 (b+(R lam).2)‖<ε/2):=by
    filter_upwards [hposL,hnorm,hh.2] with lam hl hn hu
    exact ⟨hl,hn,hu⟩
  obtain ⟨lam,hlam,hN,hU⟩:=hEv.exists
  have hR:=actualPalmSymmetricResidualPairAllMassSpec ρ hρ hρ1 p hp hpos lam hlam b
  let a:=R lam
  have ha:a∈(actualPalmCylinderGraph ρ s).topologicalClosure:=hR.1
  obtain ⟨q,hq,hclose⟩:=Metric.mem_closure_iff.mp (show a∈closure (↑(actualPalmCylinderGraph ρ s):Set _) from ha) (ε/8) (by linarith)
  have hs:=actualPalmSymmetricRateNonneg p hp
  have hspos:0<∑i:Fin 4,s i:=by unfold s;rw [actualPalmSymmetricRateSum];exact hpos
  obtain ⟨V,g,hg,hq'⟩:=actualPalmCylinderGraphExactPair ρ hρ hρ1 s hs hspos q hq
  subst q
  let q:GlobalCloudL2×GlobalCloudL2:=(actualPalmCylinderLp V g hg,actualPalmCylinderGeneratorLp ρ s V g hg)
  have hq:q∈(actualPalmCylinderGraph ρ s).topologicalClosure:=
    (actualPalmCylinderGraph ρ s).le_topologicalClosure (Submodule.subset_span ⟨V,g,hg,rfl⟩)
  have hclose':‖q-a‖<ε/8:=by rwa [dist_comm,dist_eq_norm] at hclose
  have hqE:actualPalmGraphEnergy (q-a)≤(ε/8)^2:=
    (actualPalmGraphEnergyNormUpper _).trans ((sq_le_sq₀ (norm_nonneg _) (by linarith)).mpr hclose'.le)
  refine ⟨V,g,hg,?_⟩
  change ‖b+q.2‖<ε∧_
  have hclose2:‖q.2-a.2‖<ε/8:= (le_max_right ‖(q-a).1‖ ‖(q-a).2‖).trans_lt (by simpa only [Prod.norm_def] using hclose')
  constructor
  · calc
      _=‖(b+a.2)+(q.2-a.2)‖:=by congr 1;abel
      _≤‖b+a.2‖+‖q.2-a.2‖:=norm_add_le _ _
      _<ε:=by change ‖b+a.2‖<ε/2 at hN;linarith
  · apply actualPalmSymmetricUnitDualTransferTrue ρ hρ hρ1 p hp hpos (b+q.2) ε hε
    intro t ht hT
    have hsmall:=actualPalmSymmetricGraphSmallEnergyDual ρ hρ hρ1 p hp hpos t (q-a) ht
      (Submodule.sub_mem _ hq ha) (ε/8) (by linarith) hqE hT
    change ‖inner ℂ t.1 (q.2-a.2)‖≤2*(ε/8) at hsmall
    have hU':‖inner ℂ t.1 (b+a.2)‖<ε/2:=hU t ht hT
    calc
      _=‖inner ℂ t.1 (b+a.2)+inner ℂ t.1 (q.2-a.2)‖:=by rw [←inner_add_right];congr 2;abel
      _≤‖inner ℂ t.1 (b+a.2)‖+‖inner ℂ t.1 (q.2-a.2)‖:=norm_add_le _ _
      _<ε:=by linarith

#print axioms actualPalmGraphEnergyNormUpper
#print axioms actualPalmSymmetricUnitDualTransferTrue
#print axioms actualPalmSymmetricResidualCylinderApproximation
end
end ASEPTwoPin
