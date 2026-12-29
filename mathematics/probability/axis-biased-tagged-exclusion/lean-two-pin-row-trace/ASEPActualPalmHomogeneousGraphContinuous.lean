import ASEPActualPalmSkewDegreeBandwidth
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualCloudDegreeLpRestrictionNorm (n:ℕ) (f:GlobalCloudL2):
    ‖actualCloudDegreeLpRestriction f n‖≤‖f‖:=by
  rw [←sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  rw [←ENNReal.ofReal_le_ofReal_iff (sq_nonneg _),←actualCloudDegreeMassSum f]
  exact ENNReal.le_tsum n

def actualCloudDegreeLpRestrictionLinear (m n:ℕ) (hn:n≤m):GlobalCloudL2→ₗ[ℂ] actualPalmDegreeAtMostSubmodule m where
  toFun f:=⟨actualCloudDegreeLpRestriction f n,(actualPalmDegreeAtMostSubmoduleMem m _).mpr (fun B hB=>actualCloudDegreeLpHomogeneous f n B (by omega))⟩
  map_add' f g:=by
    apply Subtype.ext
    apply lp.ext
    funext B
    change actualCloudDegreeRestriction (f+g) n B=actualCloudDegreeRestriction f n B+actualCloudDegreeRestriction g n B
    unfold actualCloudDegreeRestriction
    split_ifs <;> simp
  map_smul' c f:=by
    apply Subtype.ext
    apply lp.ext
    funext B
    change actualCloudDegreeRestriction (c • f) n B=c*actualCloudDegreeRestriction f n B
    unfold actualCloudDegreeRestriction
    split_ifs <;> simp

def actualCloudDegreeLpRestrictionCLM (m n:ℕ) (hn:n≤m):GlobalCloudL2→L[ℂ] actualPalmDegreeAtMostSubmodule m:=
  (actualCloudDegreeLpRestrictionLinear m n hn).mkContinuous 1 (fun f=>by simpa using actualCloudDegreeLpRestrictionNorm n f)

theorem actualPalmHomogeneousGeneratorPairContinuous (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (m n:ℕ) (hn:n≤m):
    Continuous (fun f:GlobalCloudL2=>actualPalmHomogeneousGeneratorPair ρ hρ hρ1 p hp hpos m n f hn):=by
  let K:=actualPalmDegreeAtMostSubmodule m
  let hK:∀x:K,actualDegreeAtMost m x.1:=fun x=>(actualPalmDegreeAtMostSubmoduleMem m x.1).mp x.2
  let T:=actualCloudDegreeLpRestrictionCLM m n hn
  let L:=actualPalmFiniteDegreeGeneratorCLM ρ hρ hρ1 p hp hpos m K hK
  change Continuous (fun f:GlobalCloudL2=>(K.subtypeL (T f),L (T f)))
  exact (K.subtypeL.continuous.comp T.continuous).prodMk (L.continuous.comp T.continuous)

theorem actualPalmHomogeneousSkewPairContinuous (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (m n k:ℕ) (hn:n≤m) (hk:k≤m):
    Continuous (fun z:GlobalCloudL2×GlobalCloudL2=>actualPalmGraphSkewPair
      (actualPalmHomogeneousGeneratorPair ρ hρ hρ1 p hp hpos m k z.1 hk)
      (actualPalmHomogeneousGeneratorPair ρ hρ hρ1 p hp hpos m n z.2 hn)):=by
  let A:=fun z:GlobalCloudL2×GlobalCloudL2=>actualPalmHomogeneousGeneratorPair ρ hρ hρ1 p hp hpos m k z.1 hk
  let B:=fun z:GlobalCloudL2×GlobalCloudL2=>actualPalmHomogeneousGeneratorPair ρ hρ hρ1 p hp hpos m n z.2 hn
  have hA:Continuous A:=(actualPalmHomogeneousGeneratorPairContinuous ρ hρ hρ1 p hp hpos m k hk).comp continuous_fst
  have hB:Continuous B:=(actualPalmHomogeneousGeneratorPairContinuous ρ hρ hρ1 p hp hpos m n hn).comp continuous_snd
  unfold actualPalmGraphSkewPair
  exact (((continuous_fst.comp hA).inner (continuous_snd.comp hB)).sub ((continuous_snd.comp hA).inner (continuous_fst.comp hB))).div_const _

#print axioms actualCloudDegreeLpRestrictionNorm
#print axioms actualCloudDegreeLpRestrictionCLM
#print axioms actualPalmHomogeneousGeneratorPairContinuous
#print axioms actualPalmHomogeneousSkewPairContinuous
end
end ASEPTwoPin
