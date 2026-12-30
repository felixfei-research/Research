import ASEP1DGapClampGeneratorSupport
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem orderGapClampGenerator_bound (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (N L:ℤ) (hN:0≤N)
    (hZ:∀z∈S,|z|≤L) (V:Finset ℤ) (F:(ℤ→ℕ)→ℝ) (hF:gapCylinderSupport V F)
    (C:ℝ) (hC:∀g,|F g|≤C) (η:ℤ→Bool):
    |orderEnvGenerator S p N L (fun ξ=>F (gapSequence (orderClamp N ξ))) η|≤(∑z∈S,p z)*((2*V.card+3)*(2*L+1).toNat:ℕ)*(2*C):=by
  have hC0:0≤C:=(abs_nonneg (F default)).trans (hC _)
  unfold orderEnvGenerator
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _≤∑z∈S,p z*(((2*V.card+3)*(2*L+1).toNat:ℕ)*(2*C)):=by
      apply Finset.sum_le_sum
      intro z hz
      rw [abs_mul,abs_of_nonneg (hp z)]
      apply mul_le_mul_of_nonneg_left _ (hp z)
      let U:=Finset.Icc (-(N+L)) (N+L)
      let A:=gapClampArrowOrigins V N L η
      let a:=fun u=>F (gapSequence (orderClamp N (orderArrowUpdate η u z)))-F (gapSequence (orderClamp N η))
      change |∑u∈U,a u|≤_
      have he:∑u∈U∩A,a u=∑u∈U,a u:=Finset.sum_subset Finset.inter_subset_left (by
        intro u hu hnot
        have H:u∉A:=fun H=>hnot (Finset.mem_inter.mpr ⟨hu,H⟩)
        exact sub_eq_zero.mpr (gapClampArrowOrigins_far V N L hN η u z (hZ z hz) H F hF))
      rw [←he]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      calc
        _≤∑u∈U∩A,2*C:=Finset.sum_le_sum fun u hu=>(abs_sub _ _).trans (by linarith [hC (gapSequence (orderClamp N (orderArrowUpdate η u z))),hC (gapSequence (orderClamp N η))])
        _≤_:=by
          rw [Finset.sum_const,nsmul_eq_mul]
          have H: (U∩A).card≤(2*V.card+3)*(2*L+1).toNat:=(Finset.card_le_card Finset.inter_subset_right).trans (gapClampArrowOrigins_card V N L η)
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast H) (by positivity)
    _=_:=by rw [←Finset.sum_mul];ring
#print axioms orderGapClampGenerator_bound
end
end ASEP1D
