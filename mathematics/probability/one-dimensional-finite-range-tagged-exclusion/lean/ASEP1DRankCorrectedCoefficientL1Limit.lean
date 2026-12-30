import ASEP1DRankCorrectedCoefficientL1
import ASEPActualPalmMarkedCorrectedBracketArrowTail
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3000000
theorem rankCorrectedCoefficientL1_limit (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F:ℕ→LineCylinderSpace)
    (R:ℕ→ℤ) (hR:∀n,0≤R n∧orderPhysicalSupport (R n) (F n).1)
    (j:LineJumpL2 ρ hρ hρ1 S) (hJ:Tendsto (fun n=>lineJumpVector true ρ hρ hρ1 S hS p L hZ (F n)) atTop (𝓝 j)):
    ∃Q:Lp ℝ 1 (palmMeasure ρ hρ hρ1),
      Tendsto (fun n=>rankCorrectedCoefficientL1 S hS ρ hρ hρ1 p hp (R n) L (hR n).1 hL hZ (F n) (hR n).2) atTop (𝓝 Q):=by
  haveI:Fact (1≤(1:ℝ≥0∞)):=⟨le_rfl⟩
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨e,he,N,HN⟩:=actualPalmMarkedArrowYoungTail (rankRawArrowVector ρ hρ hρ1 S p L hZ) j _ hJ ε hε
  refine ⟨N,fun m hm n hn=>?_⟩
  rw [dist_eq_norm]
  exact (rankCorrectedCoefficientL1_young S hS ρ hρ hρ1 p hp hpos (R m) (R n) L (hR m).1 (hR n).1 hL hZ (F m) (F n) (hR m).2 (hR n).2 e he).trans_lt (HN m hm n hn)
theorem rankCorrectedCoefficientL1_norm (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (R L:ℤ) (hR:0≤R) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F:LineCylinderSpace) (hF:orderPhysicalSupport R F.1):
    ‖rankCorrectedCoefficientL1 S hS ρ hρ hρ1 p hp R L hR hL hZ F hF‖=
      ‖rankRawArrowVector ρ hρ hρ1 S p L hZ+lineJumpVector true ρ hρ hρ1 S hS p L hZ F‖^2:=by
  unfold rankCorrectedCoefficientL1
  rw [actualPalmRealLpOneIntegral]
  rw [rankCorrectedArrowVector_normSq ρ hρ hρ1 S hS p hp L R hL hR hZ F hF]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro η
  exact abs_of_nonneg (rankCorrectedLineCoefficient_nonneg S p hp R L F.1 η)
theorem rankCorrectedCoefficientL1_limitNorm (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F:ℕ→LineCylinderSpace)
    (R:ℕ→ℤ) (hR:∀n,0≤R n∧orderPhysicalSupport (R n) (F n).1)
    (j:LineJumpL2 ρ hρ hρ1 S) (hJ:Tendsto (fun n=>lineJumpVector true ρ hρ hρ1 S hS p L hZ (F n)) atTop (𝓝 j))
    (Q:Lp ℝ 1 (palmMeasure ρ hρ hρ1))
    (hQ:Tendsto (fun n=>rankCorrectedCoefficientL1 S hS ρ hρ hρ1 p hp (R n) L (hR n).1 hL hZ (F n) (hR n).2) atTop (𝓝 Q)):
    ‖Q‖=‖rankRawArrowVector ρ hρ hρ1 S p L hZ+j‖^2:=by
  have H:=hQ.norm
  simp_rw [rankCorrectedCoefficientL1_norm S hS ρ hρ hρ1 p hp _ L _ hL hZ _ _] at H
  exact tendsto_nhds_unique H ((tendsto_const_nhds.add hJ).norm.pow 2)
#print axioms rankCorrectedCoefficientL1_limit
#print axioms rankCorrectedCoefficientL1_norm
#print axioms rankCorrectedCoefficientL1_limitNorm
end
end ASEP1D
