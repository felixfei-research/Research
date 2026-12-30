import ASEP1DLabMixtureMeanDynkin
import ASEP1DAmbientTaylorGeneratorBound
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1000000
theorem labTaylorGenerator_bound (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (L:ℤ) (hL:1≤L) (m:ℕ)
    (F:(ℤ→Bool)→ℝ) (C:ℝ) (hC:∀η,|F η|≤C) (η:ℤ→Bool):
    |labEnvGenerator S p (ambientRadius L m) L F η|≤ambientTaylorRate S p L*((m+1:ℕ):ℝ)*C:=by
  have hL0:0≤L:=by omega
  have hC0:0≤C:=(abs_nonneg (F η)).trans (hC η)
  have hp0:0≤∑z∈S,p z:=Finset.sum_nonneg fun z hz=>hp z
  apply (labEnvGenerator_bound S p hp (ambientRadius L m) L (ambientRadius_nonneg L hL0 m) hL0 F C hC η).trans
  unfold ambientTaylorRate ambientRadius
  push_cast
  have hLr:(1:ℝ)≤(L:ℝ):=by exact_mod_cast hL
  have hm:(0:ℝ)≤(m:ℝ):=by positivity
  have hA:2*( (2:ℝ)*(L:ℝ)*(m:ℝ)+(L:ℝ))+1≤((4:ℝ)*(L:ℝ)+1)*((m:ℝ)+1):=by nlinarith
  calc
    _≤(∑z∈S,p z)*(((4:ℝ)*(L:ℝ)+1)*((m:ℝ)+1))*(2*C):=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA hp0) (by positivity)
    _=_:=by ring
#print axioms labTaylorGenerator_bound
end
end ASEP1D
