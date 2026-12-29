import ASEPActualPalmBallisticWeakFiniteCutoffBound
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2200000

theorem actualFixedCutoffLpDegreeRestriction (n:ℕ) (hn:0<n) (p:UnitTorus2→ℝ)
    (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1) (f:GlobalCloudL2):
    actualFixedCutoffLp n hn p hp hb (actualCloudDegreeLpRestriction f n)=actualFixedCutoffLp n hn p hp hb f:=by
  apply lp.ext;funext B
  by_cases h:B.card=n
  · change actualPhysicalBoundedMultiplier n hn p hp hb (actualCloudDegreeLpRestriction f n) _ B=
      actualPhysicalBoundedMultiplier n hn p hp hb f _ B
    have H:=actualDegreeCutoffAgree n p hp hb (actualCloudDegreeLpRestriction f n) f (actualReferenceVecL2 _) (actualReferenceVecL2 _) (fun C hc=>by change actualCloudDegreeRestriction f n C=f C;simp [actualCloudDegreeRestriction,hc]) B h
    simpa [actualDegreeBoundedCutoff,hn] using H
  · rw [actualFixedCutoffLpHomogeneous _ _ _ _ _ _ _ h,actualFixedCutoffLpHomogeneous _ _ _ _ _ _ _ h]

theorem actualPalmCompletedCutoffWeakZBound (T q α ρ:ℝ) (hT:1≤T) (hα:0≤α)
    (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i)
    (lam:ℕ→ℝ) (hlam:∀i,0<lam i) (hl: Tendsto lam atTop (𝓝 0))
    (f:ℕ→GlobalCloudL2×GlobalCloudL2) (hf:∀i,f i∈(actualPalmCylinderGraph ρ p).topologicalClosure)
    (u:actualPalmTrueEnergyHilbertSubmodule ρ hρ hρ1 p hp hpos)
    (hlim:∀v:ActualPalmArrowL2,Tendsto (fun i=>inner ℂ v (actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos (f i) (hf i))) atTop (𝓝 (inner ℂ v u.1)))
    (C:ℝ) (hC:0≤C)
    (hZ:∀i,let t:=fun n:ℕ=>T*((n:ℝ)+1)
       let w:=fun n:ℕ=>((n:ℝ)+1)^(-q)
       let ht:∀n,1≤t n:=by intro n;apply one_le_mul_of_one_le_of_one_le hT;dsimp [t];linarith [show 0≤(n:ℝ) by positivity]
       (∑'k:ℕ,actualDegreeBallisticZ (k+1) (by omega) (lam i) (t (k+1)) (w (k+1)) α ρ 8 (hlam i) (ht (k+1)) (actualPalmTaggedVelocity p) (actualCloudDegreeLpRestriction (f i).1 (k+1)))≤ENNReal.ofReal C)
    (s:ℕ→UnitTorus2→ℝ) (hs:∀n,Measurable (s n)) (hb:∀n z,0≤s n z∧s n z≤1)
    (J:actualPalmTrueEnergyHilbertSubmodule ρ hρ hρ1 p hp hpos→L[ℂ] GlobalCloudL2)
    (hJ:∀a ha n hn,actualCloudDegreeLpRestriction (J ⟨actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos a ha,actualPalmTrueEnergyHilbertMem ρ hρ hρ1 p hp hpos a ha⟩) n=
      actualFixedCutoffLp n hn (s n) (hs _) (hb _) a.1)
    (μ:ℝ) (hμ:0<μ):
    let t:=fun n:ℕ=>T*((n:ℝ)+1)
    let w:=fun n:ℕ=>((n:ℝ)+1)^(-q)
    let ht:∀n,1≤t n:=by intro n;apply one_le_mul_of_one_le_of_one_le hT;dsimp [t];linarith [show 0≤(n:ℝ) by positivity]
    (∑'k:ℕ,actualDegreeBallisticZ (k+1) (by omega) μ (t (k+1)) (w (k+1)) α ρ 8 hμ (ht (k+1)) (actualPalmTaggedVelocity p) (actualCloudDegreeLpRestriction (J u) (k+1)))≤ENNReal.ofReal C:=by
  intro t w ht
  let K:=actualPalmTrueEnergyHilbertSubmodule ρ hρ hρ1 p hp hpos
  haveI:CompleteSpace K:=(Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let a:=fun i:ℕ=>(⟨actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos (f i) (hf i),actualPalmTrueEnergyHilbertMem ρ hρ hρ1 p hp hpos (f i) (hf i)⟩:K)
  let R:=fun (n:ℕ)=>(ContinuousLinearMap.comp ((actualPalmDegreeAtMostSubmodule n).subtype.mkContinuous 1 (by intro x;simp))
      (actualCloudDegreeLpRestrictionCLM n n le_rfl)).comp J
  have hR (n:ℕ) (x:K):R n x=actualCloudDegreeLpRestriction (J x) n:=rfl
  have hweak:∀n:ℕ,∀v:GlobalCloudL2,Tendsto (fun i=>inner ℂ v (actualCloudDegreeLpRestriction (J (a i)) n)) atTop (𝓝 (inner ℂ v (actualCloudDegreeLpRestriction (J u) n))) :=by
    intro n v
    have he:=hlim (((R n).adjoint v:K):ActualPalmArrowL2)
    change Tendsto (fun i=>inner ℂ ((R n).adjoint v) (a i)) atTop (𝓝 (inner ℂ ((R n).adjoint v) u)) at he
    simp_rw [ContinuousLinearMap.adjoint_inner_left,hR] at he
    exact he
  have hlim':∀k:ℕ,∀w:GlobalCloudL2,Tendsto (fun i=>inner ℂ w (actualFixedCutoffLp (k+1) (by omega) (s (k+1)) (hs _) (hb _) (actualCloudDegreeLpRestriction (f i).1 (k+1)))) atTop (𝓝 (inner ℂ w (actualCloudDegreeLpRestriction (J u) (k+1)))):=by
    intro k v
    simp_rw [actualFixedCutoffLpDegreeRestriction]
    apply (hweak (k+1) v).congr'
    exact Eventually.of_forall (fun i=>congrArg (fun x=>inner ℂ v x) (hJ (f i) (hf i) (k+1) (by omega)))
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro I
  have hμ':∀ᶠi:ℕ in atTop,lam i≤μ:=hl.eventually (Iic_mem_nhds hμ)
  have H:=actualBallisticWeakFiniteCutoffBound I μ T q α ρ hμ hT hα (actualPalmTaggedVelocity p) lam hlam hμ' s hs hb
    (fun i n=>actualCloudDegreeLpRestriction (f i).1 n) (fun k=>actualCloudDegreeLpRestriction (J u) (k+1)) (fun k _ v=>hlim' k v) C hC hZ
  have hfin:∀k:ℕ,actualDegreeBallisticZ (k+1) (by omega) μ (t (k+1)) (w (k+1)) α ρ 8 hμ (ht (k+1)) (actualPalmTaggedVelocity p) (actualCloudDegreeLpRestriction (J u) (k+1))≠⊤:=fun k=>
    actualBallisticDegreeZFinite _ _ _ _ _ _ _ _ _ _ hα _ _ (actualCloudDegreeLpHomogeneous (J u) (k+1))
  rw [←ENNReal.ofReal_toReal (ENNReal.sum_ne_top.mpr (fun k _=>hfin k)),ENNReal.toReal_sum (fun k _=>hfin k)]
  exact ENNReal.ofReal_le_ofReal H

#print axioms actualFixedCutoffLpDegreeRestriction
#print axioms actualPalmCompletedCutoffWeakZBound
end
end ASEPTwoPin
