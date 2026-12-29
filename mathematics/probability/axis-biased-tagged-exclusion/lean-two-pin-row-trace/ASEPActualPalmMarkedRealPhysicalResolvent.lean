import ASEPActualPalmGraphRealArrowProjection
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section

theorem actualPalmRealLpRealSMul {ι:Type*} (r:ℝ) (f:lp (fun _:ι=>ℂ) 2):
    actualPalmRealLp ((r:ℂ) • f)=(r:ℂ) • actualPalmRealLp f:=by
  apply lp.ext
  funext B
  rw [lp.coeFn_smul]
  change actualPalmRealCoeffMap (((r:ℂ) • f) B)=r*actualPalmRealCoeffMap (f B)
  rw [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  simp [actualPalmRealCoeffMap,Complex.mul_re]

theorem actualPalmTaggedDriftCloudReal (ρ:ℝ) (p:Fin 4→ℝ) (k:Fin 2):
    actualPalmRealLp (actualPalmTaggedDriftCloud ρ p k)=actualPalmTaggedDriftCloud ρ p k:=by
  apply lp.ext
  funext B
  change actualPalmRealCoeffMap (actualPalmTaggedDriftCloud ρ p k B)=_
  rw [actualPalmTaggedDriftCloudExact]
  unfold actualPalmTaggedDriftCoeff actualPalmRealCoeffMap
  simp only [Complex.re_sum,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp [actualPalmTaggedDriftCoeffWeight]

theorem actualPalmPhysicalResolventPairReal (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (lam:ℝ) (hlam:0<lam) (f:GlobalCloudL2)
    (hf:actualPalmRealLp f=f):
    actualPalmRealGraphPair (actualPalmPhysicalResolventPair ρ hρ hρ1 p hp hpos lam hlam f)=
      actualPalmPhysicalResolventPair ρ hρ hρ1 p hp hpos lam hlam f:=by
  let a:=actualPalmPhysicalResolventPair ρ hρ hρ1 p hp hpos lam hlam f
  have ha:=actualPalmPhysicalResolventPairSpec ρ hρ hρ1 p hp hpos lam hlam f
  change a∈(actualPalmCylinderGraph ρ p).topologicalClosure∧(lam:ℂ)•a.1-a.2=f at ha
  apply actualPalmPhysicalResolventPairUnique ρ hρ hρ1 p hp hpos lam hlam _ _ (actualPalmRealGraphPairClosed ρ hρ hρ1 p hp hpos a ha.1) ha.1
  have he:=congrArg actualPalmRealLp ha.2
  change actualPalmRealLp ((lam:ℂ)•a.1-a.2)=actualPalmRealLp f at he
  rw [actualPalmRealLpSub,actualPalmRealLpRealSMul,hf] at he
  exact he.trans ha.2.symm

theorem actualPalmTaggedPhysicalResolventRealCylinderApproximation (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (lam:ℝ) (hlam:0<lam) (k:Fin 2):
    ∃(V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (hg:∀n B,¬B⊆V n→g n B=0),
      (∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V n) (g n) η).im=0)∧
      Tendsto (fun n=>(actualPalmCylinderLp (V n) (g n) (hg n),actualPalmCylinderGeneratorLp ρ p (V n) (g n) (hg n)))
        atTop (𝓝 (actualPalmPhysicalResolventPair ρ hρ hρ1 p hp hpos lam hlam (actualPalmTaggedDriftCloud ρ p k))):=by
  let a:=actualPalmPhysicalResolventPair ρ hρ hρ1 p hp hpos lam hlam (actualPalmTaggedDriftCloud ρ p k)
  obtain ⟨V,g,hg,hR,H⟩:=actualPalmRealGraphCylinderApproximation ρ hρ hρ1 p hp hpos a
    (actualPalmPhysicalResolventPairSpec ρ hρ hρ1 p hp hpos lam hlam _).1
  rw [show actualPalmRealGraphPair a=a from actualPalmPhysicalResolventPairReal ρ hρ hρ1 p hp hpos lam hlam _ (actualPalmTaggedDriftCloudReal ρ p k)] at H
  exact ⟨V,g,hg,hR,H⟩

#print axioms actualPalmRealLpRealSMul
#print axioms actualPalmTaggedDriftCloudReal
#print axioms actualPalmPhysicalResolventPairReal
#print axioms actualPalmTaggedPhysicalResolventRealCylinderApproximation
end
end ASEPTwoPin
