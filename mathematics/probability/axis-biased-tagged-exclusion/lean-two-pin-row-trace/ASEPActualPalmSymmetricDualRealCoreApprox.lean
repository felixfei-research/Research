import ASEPActualPalmSymmetricCylinderMaximal
import ASEPActualPalmSymmetricResidualImageApproximation
import ASEPActualPalmMarkedRealPhysicalResolvent
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem actualPalmGraphEnergyContinuous:
    Continuous actualPalmGraphEnergy:=by
  unfold actualPalmGraphEnergy
  exact (Complex.continuous_re.comp (continuous_fst.inner continuous_snd)).neg

theorem actualPalmSymmetricDualRealCylinderApprox (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (f:GlobalCloudL2) (hf:actualPalmRealLp f=f) (C:ℝ)
    (hC:∀a:GlobalCloudL2×GlobalCloudL2,a∈(actualPalmCylinderGraph ρ (actualPalmSymmetricRate p)).topologicalClosure→
      ‖inner ℂ a.1 f‖^2≤C^2*actualPalmGraphEnergy a) (δ:ℝ) (hδ:0<δ):
    ∃V:Finset Site,∃g:Finset Site→ℂ,∃hg:∀B,¬B⊆V→g B=0,
      (∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0)∧
      ‖f+actualPalmCylinderGeneratorLp ρ (actualPalmSymmetricRate p) V g hg‖<δ∧
      actualPalmGraphEnergy (actualPalmCylinderLp V g hg,actualPalmCylinderGeneratorLp ρ p V g hg)<C^2+δ:=by
  let s:=actualPalmSymmetricRate p
  have hs:=actualPalmSymmetricRateNonneg p hp
  have hspos:0<∑i:Fin 4,s i:=by unfold s;rw [actualPalmSymmetricRateSum];exact hpos
  let R:=fun lam=>actualPalmSymmetricResidualPairAllMass ρ hρ hρ1 p hp hpos lam f
  let L:=nhdsWithin (0:ℝ) (Ioi 0)
  haveI:NeBot L:=by unfold L;infer_instance
  have hP:∀ᶠlam:ℝ in L,0<lam:=self_mem_nhdsWithin
  have hL:Tendsto (fun lam:ℝ=>-(R lam).2) L (𝓝 f):=actualPalmSymmetricResidualImageL2 ρ hρ hρ1 p hp hpos f C hC
  have hE:∀ᶠlam:ℝ in L,‖f+(R lam).2‖<δ/2:=by
    filter_upwards [Metric.tendsto_nhds.mp hL _ (by positivity:0<δ/2)] with lam h
    rw [dist_eq_norm,←norm_neg,neg_sub] at h
    simpa [sub_eq_add_neg] using h
  obtain ⟨lam,hlam,herr⟩:=(hP.and hE).exists
  let a:=R lam
  have ha:=actualPalmSymmetricResidualPairAllMassSpec ρ hρ hρ1 p hp hpos lam hlam f
  have hReal:actualPalmRealGraphPair a=a:=by
    unfold a R actualPalmSymmetricResidualPairAllMass
    rw [dif_pos hlam]
    exact actualPalmPhysicalResolventPairReal ρ hρ hρ1 s hs hspos lam hlam f hf
  have hBound:= (actualPalmSymmetricGraphDualMassBound ρ hρ hρ1 p hp hpos f C hC lam hlam).2
  have hAE:actualPalmGraphEnergy a≤C^2:=by
    apply le_trans _ hBound
    unfold actualPalmGraphMassEnergy
    exact le_add_of_nonneg_left (mul_nonneg hlam.le (sq_nonneg _))
  obtain ⟨V,g,hg,hRg,H⟩:=actualPalmRealGraphCylinderApproximation ρ hρ hρ1 s hs hspos a ha.1
  rw [hReal] at H
  let q:=fun n=>(actualPalmCylinderLp (V n) (g n) (hg n),actualPalmCylinderGeneratorLp ρ s (V n) (g n) (hg n))
  have ht:Tendsto (fun n=>‖f+(q n).2‖) atTop (𝓝 ‖f+a.2‖):=(tendsto_const_nhds.add (continuous_snd.continuousAt.tendsto.comp H)).norm
  have hE':∀ᶠn:ℕ in atTop,‖f+(q n).2‖<δ:=ht.eventually (Iio_mem_nhds (herr.trans (by linarith)))
  have hG:Tendsto (fun n=>actualPalmGraphEnergy (q n)) atTop (𝓝 (actualPalmGraphEnergy a)):=
    actualPalmGraphEnergyContinuous.continuousAt.tendsto.comp H
  have hG':∀ᶠn:ℕ in atTop,actualPalmGraphEnergy (q n)<C^2+δ:=hG.eventually (Iio_mem_nhds (hAE.trans_lt (lt_add_of_pos_right _ hδ)))
  obtain ⟨n,hn,hne⟩:=(hE'.and hG').exists
  refine ⟨V n,g n,hg n,hRg n,hn,?_⟩
  rw [←actualPalmCylinderSymmetricTrueEnergy ρ p (V n) (g n) (hg n)]
  exact hne

#print axioms actualPalmGraphEnergyContinuous
#print axioms actualPalmSymmetricDualRealCylinderApprox
end
end ASEPTwoPin
