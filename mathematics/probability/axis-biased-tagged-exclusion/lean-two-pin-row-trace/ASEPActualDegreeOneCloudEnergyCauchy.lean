import ASEPActualDegreeOneCloudStrongEnergy
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualDegreeOneCloudCoeff_sub (u v:JointOrbitSeq) (B:Finset Site):
    actualDegreeOneCloudCoeff (u-v) B=actualDegreeOneCloudCoeff u B-actualDegreeOneCloudCoeff v B:=by
  by_cases h:B.card=1
  · simp only [actualDegreeOneCloudCoeff,dif_pos h,lp.coeFn_sub,Pi.sub_apply]
  · simp [actualDegreeOneCloudCoeff,h]

theorem actualDegreeOneCloudLp_sub (u v:JointOrbitSeq):
    actualDegreeOneCloudLp (u-v)=actualDegreeOneCloudLp u-actualDegreeOneCloudLp v:=by
  apply Subtype.ext
  funext B
  change actualDegreeOneCloudCoeff (u-v) B=_
  rw [actualDegreeOneCloudCoeff_sub]
  rfl

theorem actualPalmTaggedCorrectorReferenceCauchy (ρ:ℝ) (hρ:0<ρ) (p:Fin 4→ℝ) (k:Fin 2)
    (hv:∃i,actualPalmTaggedVelocity p i≠0):
    Tendsto (fun lm:ℝ×ℝ=>complexExchangeEnergy 1
      (fun B=>actualPalmTaggedCorrectorCloudAllMass lm.1 ρ p k B-actualPalmTaggedCorrectorCloudAllMass lm.2 ρ p k B))
      (Filter.comap Prod.fst (nhdsWithin (0:ℝ) (Ioi 0)) ⊓ Filter.comap Prod.snd (nhdsWithin (0:ℝ) (Ioi 0))) (𝓝 0):=by
  let N:=nhdsWithin (0:ℝ) (Ioi 0)
  have hlim:Tendsto (fun lam:ℝ=>∫⁻ z,actualTaggedCorrectorWeightedError lam ρ p k z) N (𝓝 0):=
    (actualPalmTaggedDegreeOneTransportLimits ρ hρ p k hv).2
  let P:Filter (ℝ×ℝ):=Filter.comap Prod.fst N ⊓ Filter.comap Prod.snd N
  have hf:Tendsto Prod.fst P N:=tendsto_iff_comap.mpr inf_le_left
  have hg:Tendsto Prod.snd P N:=tendsto_iff_comap.mpr inf_le_right
  have h1:=hlim.comp hf
  have h2:=hlim.comp hg
  have hs:Tendsto (fun lm:ℝ×ℝ=>8*((∫⁻ z,actualTaggedCorrectorWeightedError lm.1 ρ p k z)+(∫⁻ z,actualTaggedCorrectorWeightedError lm.2 ρ p k z))) P (𝓝 0):=by
    have hh:=((ENNReal.continuous_const_mul (by norm_num: (8:ℝ≥0∞)≠⊤)).tendsto (0:ℝ≥0∞)).comp (by simpa using h1.add h2)
    simpa using hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs (Eventually.of_forall fun _=>zero_le _)
  have hp1:∀ᶠ lm:ℝ×ℝ in P,0<lm.1:=hf.eventually (self_mem_nhdsWithin:Ioi (0:ℝ)∈N)
  have hp2:∀ᶠ lm:ℝ×ℝ in P,0<lm.2:=hg.eventually (self_mem_nhdsWithin:Ioi (0:ℝ)∈N)
  filter_upwards [hp1,hp2] with lm hLam hMu
  have h:=actualPalmTaggedCorrectorReferencePairBound lm.1 lm.2 ρ hLam hMu p k
  unfold actualPalmTaggedCorrectorCloudAllMass actualPalmTaggedCorrectorAllMass
  rw [dif_pos hLam,dif_pos hMu]
  have he:actualDegreeOneCloudCoeff (actualPalmTaggedCorrectorSequence lm.1 ρ hLam p k-actualPalmTaggedCorrectorSequence lm.2 ρ hMu p k)=
    (fun B=>actualDegreeOneCloudLp (actualPalmTaggedCorrectorSequence lm.1 ρ hLam p k) B-actualDegreeOneCloudLp (actualPalmTaggedCorrectorSequence lm.2 ρ hMu p k) B):=by
    funext B;exact actualDegreeOneCloudCoeff_sub _ _ _
  rw [he] at h
  exact h

#print axioms actualDegreeOneCloudLp_sub
#print axioms actualPalmTaggedCorrectorReferenceCauchy
end
end ASEPTwoPin
