import ASEP1DLabLinearVariance
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1500000
def labArrowGateReal (η:ℤ→Bool) (x z:ℤ):ℝ:=labOccReal η x*(1-labOccReal η (x+z))
theorem labArrowGateReal_bound (η:ℤ→Bool) (x z:ℤ):|labArrowGateReal η x z|≤1:=by
  unfold labArrowGateReal labOccReal
  cases η x <;> cases η (x+z) <;> norm_num
theorem labArrowGateReal_expand (η:ℤ→Bool) (ρ:ℝ) (x z:ℤ):
    labArrowGateReal η x z=ρ*(1-ρ)+(1-ρ)*labCenteredOcc ρ η x-ρ*labCenteredOcc ρ η (x+z)-labCenteredOcc ρ η x*labCenteredOcc ρ η (x+z):=by
  unfold labArrowGateReal labCenteredOcc
  ring
def labCutArrowCoefficient (V:Finset ℤ) (w:ℤ→ℝ) (x z:ℤ):ℝ:=
  ∑k∈V,w k*(jumpCurrent k x (x+z):ℝ)
theorem labCutArrowCoefficient_pos (V:Finset ℤ) (w:ℤ→ℝ) (x z:ℤ) (hz:0≤z):
    labCutArrowCoefficient V w x z=∑k∈V,if x≤k∧k<x+z then w k else 0:=by
  unfold labCutArrowCoefficient
  apply Finset.sum_congr rfl
  intro k hk
  rw [jumpCurrent_crossing_sign]
  split_ifs with h1 h2 h3 <;> simp_all <;> omega
theorem labCutArrowCoefficient_neg (V:Finset ℤ) (w:ℤ→ℝ) (x z:ℤ) (hz:z≤0):
    labCutArrowCoefficient V w x z= -(∑k∈V,if x+z≤k∧k<x then w k else 0):=by
  unfold labCutArrowCoefficient
  rw [←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rw [jumpCurrent_crossing_sign]
  split_ifs with h1 h2 h3 <;> simp_all <;> omega
def labWeightedFlux (D S:Finset ℤ) (p:ℤ→ℝ) (h:ℤ→ℤ→ℝ) (η:ℤ→Bool):ℝ:=
  ∑z∈S,p z*(∑x∈D,h x z*labArrowGateReal η x z)
def labAlignedQuadraticFlux (D S:Finset ℤ) (p:ℤ→ℝ) (w:ℤ→ℝ) (ρ:ℝ) (η:ℤ→Bool):ℝ:=
  ∑z∈S,p z*(z:ℝ)*(∑x∈D,w x*labCenteredOcc ρ η x*labCenteredOcc ρ η (x+z))
theorem labWeightedFlux_alignment (D S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (h:ℤ→ℤ→ℝ) (w:ℤ→ℝ) (η:ℤ→Bool):
    |labWeightedFlux D S p h η-labWeightedFlux D S p (fun x z=>(z:ℝ)*w x) η|≤
      ∑z∈S,p z*(∑x∈D,|h x z-(z:ℝ)*w x|):=by
  unfold labWeightedFlux
  rw [←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro z hz
  rw [←mul_sub,abs_mul,abs_of_nonneg (hp z),←Finset.sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ (hp z)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro x hx
  rw [←sub_mul,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (labArrowGateReal_bound η x z)
theorem labAlignedFlux_expand (D S:Finset ℤ) (p:ℤ→ℝ) (w:ℤ→ℝ) (ρ:ℝ) (η:ℤ→Bool):
    labWeightedFlux D S p (fun x z=>(z:ℝ)*w x) η=
      ρ*(1-ρ)*meanJump S p*(∑x∈D,w x)+(1-ρ)*meanJump S p*(∑x∈D,w x*labCenteredOcc ρ η x)-
      ρ*(∑z∈S,p z*(z:ℝ)*(∑x∈D,w x*labCenteredOcc ρ η (x+z)))-labAlignedQuadraticFlux D S p w ρ η:=by
  unfold labWeightedFlux labAlignedQuadraticFlux meanJump
  simp_rw [labArrowGateReal_expand η ρ]
  have H(z:ℤ):(∑x∈D,(z:ℝ)*w x*(ρ*(1-ρ)+(1-ρ)*labCenteredOcc ρ η x-ρ*labCenteredOcc ρ η (x+z)-labCenteredOcc ρ η x*labCenteredOcc ρ η (x+z)))=
     (z:ℝ)*(ρ*(1-ρ)*(∑x∈D,w x)+(1-ρ)*(∑x∈D,w x*labCenteredOcc ρ η x)-ρ*(∑x∈D,w x*labCenteredOcc ρ η (x+z))-(∑x∈D,w x*labCenteredOcc ρ η x*labCenteredOcc ρ η (x+z))) :=by
    simp only [←Finset.sum_add_distrib,←Finset.sum_sub_distrib,Finset.mul_sum]
    -- Rewrite the scalar factors as sums before recombining.
    apply Finset.sum_congr rfl
    intro x hx
    ring
  simp_rw [H]
  have H2(z:ℤ):p z*((z:ℝ)*(ρ*(1-ρ)*(∑x∈D,w x)+(1-ρ)*(∑x∈D,w x*labCenteredOcc ρ η x)-ρ*(∑x∈D,w x*labCenteredOcc ρ η (x+z))-(∑x∈D,w x*labCenteredOcc ρ η x*labCenteredOcc ρ η (x+z))))=
      ρ*(1-ρ)*((z:ℝ)*p z)*(∑x∈D,w x)+(1-ρ)*((z:ℝ)*p z)*(∑x∈D,w x*labCenteredOcc ρ η x)-
        ρ*(p z*(z:ℝ)*(∑x∈D,w x*labCenteredOcc ρ η (x+z)))-p z*(z:ℝ)*(∑x∈D,w x*labCenteredOcc ρ η x*labCenteredOcc ρ η (x+z)):=by ring
  simp_rw [H2]
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  simp only [←Finset.mul_sum,←Finset.sum_mul]
#print axioms labArrowGateReal_bound
#print axioms labArrowGateReal_expand
#print axioms labCutArrowCoefficient_pos
#print axioms labCutArrowCoefficient_neg
#print axioms labWeightedFlux_alignment
#print axioms labAlignedFlux_expand
end
end ASEP1D
