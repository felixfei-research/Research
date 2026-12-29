import ASEPActualPalmTaggedCorrectorUnitNegligible
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem actualPalmTaggedCorrectorEndpointNegligible (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity p i≠0) (ε:ℝ) (hε:0<ε):
    Tendsto (fun n:ℕ=>(actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)
      {a|∃t:NNReal,t≤(((n+1)^10:ℕ):NNReal)∧ε*actualPalmCorrectorGridScale n <
        |actualPalmTaggedCorrectorEndpointVersion ρ hρ hρ1 p hp hpos k n t a| }) atTop (𝓝 0):=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  let X:=fun n=>actualPalmTaggedCorrectorEndpointVersion ρ hρ hρ1 p hp hpos k n
  let Y:=fun n a t=>actualPalmCloudEnvObs ρ hρ hρ1 (actualPalmTaggedCorrectorCloudAllMass (actualPalmCorrectorGridMass n) ρ p k) a t
  let G:=fun n=>{a|∃t∈actualPalmCorrectorIntegerGrid n,ε/2*actualPalmCorrectorGridScale n < |Y n a t|}
  let E:=fun n=>{a|∃j:ℕ,j<(n+1)^10∧∃t:NNReal,(j:NNReal)≤t∧t≤(j:NNReal)+1∧
    ε/2*actualPalmCorrectorGridScale n < |X n t a-X n j a|}
  have hG:Tendsto (fun n=>μ (G n)) atTop (𝓝 0):=actualPalmTaggedCorrectorGridNegligible ρ hρ hρ1 p hp hpos k hv (ε/2) (by positivity)
  have hE:Tendsto (fun n=>μ (E n)) atTop (𝓝 0):=actualPalmTaggedCorrectorUnitNegligible ρ hρ hρ1 p hp hpos k hv (ε/2) (by positivity)
  have hEq (n:ℕ):∀ᵐa ∂μ,∀j:ℕ,X n j a=Y n a j:=by
    rw [ae_all_iff]
    intro j
    exact actualPalmCloudGraphEndpointFixedAE ρ hρ hρ1 p hp hpos (actualPalmTaggedCorrectorGridPair ρ hρ hρ1 p hp hpos k n)
      (actualPalmTaggedCorrectorGridPairClosed ρ hρ hρ1 p hp hpos k n) j
  have H (n:ℕ):μ {a|∃t:NNReal,t≤(((n+1)^10:ℕ):NNReal)∧ε*actualPalmCorrectorGridScale n < |X n t a| }≤μ (G n)+μ (E n):=by
    apply le_trans (b:=μ (G n∪E n)) _ (measure_union_le _ _)
    apply measure_mono_ae
    filter_upwards [hEq n] with a he ha
    obtain ⟨t,ht,h⟩:=ha
    let N:ℕ:=(n+1)^10
    let S:=actualPalmCorrectorGridScale n
    have hS:0<S:=by unfold S actualPalmCorrectorGridScale;positivity
    change t≤(N:NNReal) at ht
    by_contra hno
    have hg (j:ℕ) (hj:j≤N):|X n j a|≤ε/2*S:=by
      apply le_of_not_gt
      intro h
      apply hno
      left
      refine ⟨(j:NNReal),?_,?_⟩
      · unfold actualPalmCorrectorIntegerGrid
        exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by omega),rfl⟩
      · rw [←he j]
        exact h
    by_cases htN:t=(N:NNReal)
    · rw [htN] at h
      exact (not_lt_of_ge ((hg N le_rfl).trans (by nlinarith [mul_nonneg hε.le hS.le]))) h
    · have htL:t<(N:NNReal):=lt_of_le_of_ne ht htN
      let j:=⌊t⌋₊
      have hj:j<N:=(Nat.floor_lt (zero_le t)).mpr htL
      have hjt:(j:NNReal)≤t:=Nat.floor_le (zero_le t)
      have htj:t≤(j:NNReal)+1:=(Nat.lt_floor_add_one t).le
      have hE:|X n t a-X n j a|≤ε/2*S:=by
        apply le_of_not_gt
        intro h
        exact hno (Or.inr ⟨j,hj,t,hjt,htj,h⟩)
      have h0:=hg j hj.le
      have hTri:=abs_sub_le (X n t a) (X n j a) 0
      simp only [sub_zero] at hTri
      change ε*S < |X n t a| at h
      linarith
  have hL:Tendsto (fun n=>μ (G n)+μ (E n)) atTop (𝓝 0):=by simpa using hG.add hE
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hL (Eventually.of_forall fun _=>zero_le _) (Eventually.of_forall H)

#print axioms actualPalmTaggedCorrectorEndpointNegligible
end
end ASEPTwoPin
