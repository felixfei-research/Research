import ASEP1DTaylorIntegralBound
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1000000
def ambientRadius (L:ℤ) (m:ℕ):ℤ:=2*L*(m:ℤ)
def ambientTaylorRate (S:Finset ℤ) (p:ℤ→ℝ) (L:ℤ):ℝ:=(∑z∈S,p z)*(8*(L:ℝ)+2)
theorem ambientRadius_nonneg (L:ℤ) (hL:0≤L) (m:ℕ):0≤ambientRadius L m:=by unfold ambientRadius;positivity
theorem ambientRadius_succ (L:ℤ) (m:ℕ):ambientRadius L m+2*L=ambientRadius L (m+1):=by unfold ambientRadius;push_cast;ring
theorem ambientTaylorRate_pos (S:Finset ℤ) (p:ℤ→ℝ) (hpos:0<∑z∈S,p z) (L:ℤ) (hL:1≤L):0<ambientTaylorRate S p L:=by
  unfold ambientTaylorRate
  have H:(1:ℝ)≤(L:ℝ):=by exact_mod_cast hL
  exact mul_pos hpos (by linarith)
theorem ambientTaylorGenerator_bound (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (L:ℤ) (hL:1≤L) (m:ℕ)
    (F:(ℤ→Bool)→ℝ) (C:ℝ) (hC:∀η,|F η|≤C) (η:ℤ→Bool):
    |orderEnvGenerator S p (ambientRadius L m) L F η|≤ambientTaylorRate S p L*((m+1:ℕ):ℝ)*C:=by
  have hL0:0≤L:=by omega
  have hC0:0≤C:=(abs_nonneg (F η)).trans (hC η)
  have hp0:0≤∑z∈S,p z:=Finset.sum_nonneg fun z hz=>hp z
  apply (orderEnvGenerator_bound S p hp (ambientRadius L m) L (ambientRadius_nonneg L hL0 m) hL0 F C hC η).trans
  unfold ambientTaylorRate ambientRadius
  push_cast
  have hLr:(1:ℝ)≤(L:ℝ):=by exact_mod_cast hL
  have hm:(0:ℝ)≤(m:ℝ):=by positivity
  have hA:2*( (2:ℝ)*(L:ℝ)*(m:ℝ)+(L:ℝ))+1≤((4:ℝ)*(L:ℝ)+1)*((m:ℝ)+1):=by nlinarith
  calc
    _≤(∑z∈S,p z)*(((4:ℝ)*(L:ℝ)+1)*((m:ℝ)+1))*(2*C):=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA hp0) (by positivity)
    _=_:=by ring
#print axioms ambientRadius_nonneg
#print axioms ambientRadius_succ
#print axioms ambientTaylorRate_pos
#print axioms ambientTaylorGenerator_bound
end
end ASEP1D
