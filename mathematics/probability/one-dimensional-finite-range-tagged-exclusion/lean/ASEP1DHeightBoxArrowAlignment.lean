import ASEP1DHeightBoxArrowMass
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
theorem heightArrow_boxAlignmentShift (N:ℕ) (hN:0<N) (y:ℝ) (D:Finset ℤ) (a:ℤ) (n:ℕ)
    (h:∀j∈Finset.range n,(a+(j:ℤ)).natAbs≤n):
    ∑u∈D,|(∑j∈Finset.range n,heightBoxWeight N y (u+a+(j:ℤ))) - (n:ℝ)*heightBoxWeight N y u|≤2*(n:ℝ)^2/N := by
  have he(u:ℤ):(n:ℝ)*heightBoxWeight N y u=∑ _j∈Finset.range n,heightBoxWeight N y u:=by simp
  simp_rw [he,←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑u∈D,∑j∈Finset.range n,|heightBoxWeight N y (u+a+(j:ℤ))-heightBoxWeight N y u|:=by
      apply Finset.sum_le_sum
      intro u hu
      exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑j∈Finset.range n,∑u∈D,|heightBoxWeight N y (u+a+(j:ℤ))-heightBoxWeight N y u|:=Finset.sum_comm
    _ ≤ ∑_j∈Finset.range n,2*(n:ℝ)/N:=by
      apply Finset.sum_le_sum
      intro j hj
      simp_rw [add_assoc,abs_sub_comm (heightBoxWeight N y (_+(a+(j:ℤ))))]
      apply (heightBoxWeight_shiftVariation N hN y D (a+(j:ℤ))).trans
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      gcongr
      exact_mod_cast h j hj
    _ = _:=by simp;ring
theorem heightArrow_boxAlignment (N:ℕ) (hN:0<N) (y:ℝ) (V D:Finset ℤ)
    (hV:Finset.Icc ⌊y⌋ (⌊y⌋+(N:ℤ))⊆V) (z:ℤ):
    ∑u∈D,|labCutArrowCoefficient V (heightBoxWeight N y) u z-(z:ℝ)*heightBoxWeight N y u|≤2*(z.natAbs:ℝ)^2/N := by
  have hw:∀k∉V,heightBoxWeight N y k=0:=fun k hk=>heightBoxWeight_support N y k (fun hh=>hk (hV hh))
  by_cases hz:0≤z
  · simp_rw [heightArrow_posRange _ _ hw _ z hz]
    have H:=heightArrow_boxAlignmentShift N hN y D 0 z.natAbs (fun j hj=>by simp only [zero_add,Int.natAbs_natCast];exact Nat.le_of_lt (Finset.mem_range.mp hj))
    have he:(z.natAbs:ℝ)=(z:ℝ):=by
      have H:(z.natAbs:ℤ)=z:=by omega
      simpa using congrArg (fun k:ℤ=>(k:ℝ)) H
    simpa only [add_zero,he] using H
  · have hz':z≤0:=by omega
    have he:(z:ℝ)=-(z.natAbs:ℝ):=by exact_mod_cast (show z=-(z.natAbs:ℤ) by omega)
    have H:=heightArrow_boxAlignmentShift N hN y D z z.natAbs (fun j hj=>by have H:=Finset.mem_range.mp hj;omega)
    simp_rw [heightArrow_negRange _ _ hw _ z hz',he,neg_mul,sub_neg_eq_add]
    have H2(u:ℤ): |-(∑j∈Finset.range z.natAbs,heightBoxWeight N y (u+z+(j:ℤ))) + (z.natAbs:ℝ)*heightBoxWeight N y u|=|(∑j∈Finset.range z.natAbs,heightBoxWeight N y (u+z+(j:ℤ))) - (z.natAbs:ℝ)*heightBoxWeight N y u|:=by rw [neg_add_eq_sub,abs_sub_comm]
    simp_rw [H2]
    exact H
#print axioms heightArrow_boxAlignmentShift
#print axioms heightArrow_boxAlignment
end
end ASEP1D
