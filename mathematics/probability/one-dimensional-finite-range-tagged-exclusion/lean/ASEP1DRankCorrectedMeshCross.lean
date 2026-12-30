import ASEP1DRankStepErrorMeshL1
import ASEP1DRankCorrectedCoefficientMeasurable
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3000000
theorem correctedSquareCross_difference (x y z C:ℝ) (hC:|z|≤C):
    |((x+z)^2-(y+z)^2)-(x^2-y^2)|≤2*C*|x-y|:=by
  rw [show ((x+z)^2-(y+z)^2)-(x^2-y^2)=2*z*(x-y) by ring,abs_mul,abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC (by norm_num)) (abs_nonneg _)
def actualRankCorrectedCrossError (S:Finset ℤ) (p:ℤ→ℝ) (F:(Site→Bool)→ℝ) (s t:NNReal) (n:ℕ)
    (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):ℝ:=
  if (8*(∑z∈S,p z))*(rankMeshWidth s t n:ℝ)≤1/2 then
    ∑i∈Finset.range (n+1),2*(F (asepFiniteRangeMarkedJointRegularization (embeddedSupport S) a (rankMeshTime s (rankMeshWidth s t n) (i+1))).1-
      F (asepFiniteRangeMarkedJointRegularization (embeddedSupport S) a (rankMeshTime s (rankMeshWidth s t n) i)).1)*
      (actualRankAdapted S (rankMeshTime s (rankMeshWidth s t n) (i+1)) a-actualRankAdapted S (rankMeshTime s (rankMeshWidth s t n) i) a-
        actualRankStepSigned S a (rankMeshTime s (rankMeshWidth s t n) i) (rankMeshWidth s t n)) else 0
theorem actualRankCorrectedCrossError_bound (S:Finset ℤ) (p:ℤ→ℝ) (F:(Site→Bool)→ℝ) (C:ℝ) (hC:∀η,|F η|≤C)
    (s t:NNReal) (n:ℕ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):
    |actualRankCorrectedCrossError S p F s t n a|≤4*C*actualRankStepErrorMesh S p s t n a:=by
  unfold actualRankCorrectedCrossError actualRankStepErrorMesh
  split_ifs
  · apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum;intro i hi
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    have H:=abs_sub (F (asepFiniteRangeMarkedJointRegularization (embeddedSupport S) a (rankMeshTime s (rankMeshWidth s t n) (i+1))).1)
      (F (asepFiniteRangeMarkedJointRegularization (embeddedSupport S) a (rankMeshTime s (rankMeshWidth s t n) i)).1)
    linarith [hC (asepFiniteRangeMarkedJointRegularization (embeddedSupport S) a (rankMeshTime s (rankMeshWidth s t n) (i+1))).1,
      hC (asepFiniteRangeMarkedJointRegularization (embeddedSupport S) a (rankMeshTime s (rankMeshWidth s t n) i)).1]
  · simp
theorem actualRankCorrectedCrossError_L1 (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (p:ℤ→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z) (F:(Site→Bool)→ℝ) (C:ℝ) (hC:∀η,|F η|≤C)
    (s t:NNReal) (hst:s<t):
    Tendsto (fun n=>eLpNorm (actualRankCorrectedCrossError S p F s t n) 1 (pathLaw S ρ hρ hρ1 p hp)) atTop (𝓝 0):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  have hC0:0≤C:=(abs_nonneg _).trans (hC default)
  have H:=actualRankStepErrorMesh_L1 S hS ρ hρ hρ1 p hp hpos s t hst
  have hT:Tendsto (fun n=>ENNReal.ofReal (4*C)*eLpNorm (actualRankStepErrorMesh S p s t n) 1 μ) atTop (𝓝 0):=by
    simpa using (ENNReal.Tendsto.const_mul (a:=ENNReal.ofReal (4*C)) H (Or.inr ENNReal.ofReal_ne_top))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT (Eventually.of_forall fun _=>zero_le _)
  apply Eventually.of_forall;intro n
  have HH:eLpNorm (actualRankCorrectedCrossError S p F s t n) 1 μ≤eLpNorm (fun a=>4*C*actualRankStepErrorMesh S p s t n a) 1 μ:=by
    apply eLpNorm_mono_ae
    apply Eventually.of_forall;intro a
    rw [Real.norm_eq_abs,Real.norm_eq_abs]
    exact (actualRankCorrectedCrossError_bound S p F C hC s t n a).trans (le_abs_self _)
  have he:eLpNorm (fun a=>4*C*actualRankStepErrorMesh S p s t n a) 1 μ=ENNReal.ofReal (4*C)*eLpNorm (actualRankStepErrorMesh S p s t n) 1 μ:=by
    change eLpNorm ((4*C) • actualRankStepErrorMesh S p s t n) 1 μ=_
    rw [eLpNorm_const_smul]
    simp [Real.enorm_eq_ofReal_abs,abs_of_nonneg hC0]
  exact HH.trans_eq he
#print axioms correctedSquareCross_difference
#print axioms actualRankCorrectedCrossError_bound
#print axioms actualRankCorrectedCrossError_L1
end
end ASEP1D
