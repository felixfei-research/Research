import ASEP1DHeightBoxShift
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
def heightArrowEmbedding (a:ℤ):ℕ↪ℤ where
  toFun n:=a+n
  inj':=by intro m n h;change a+(m:ℤ)=a+(n:ℤ) at h;omega
theorem heightArrow_sumRange (w:ℤ→ℝ) (V:Finset ℤ)
    (hV:∀ k∉V,w k=0) (a:ℤ) (n:ℕ):
    (∑ k∈V,if a≤k∧k<a+(n:ℤ) then w k else 0)=∑ j∈Finset.range n,w (a+(j:ℤ)) := by
  let I:Finset ℤ:=(Finset.range n).map (heightArrowEmbedding a)
  have hI : ∀k:ℤ,k∈I ↔ a≤k∧k<a+(n:ℤ):=by
    intro k
    simp only [I,Finset.mem_map,Finset.mem_range]
    constructor
    · rintro ⟨j,hj,rfl⟩
      change a≤a+(j:ℤ) ∧ a+(j:ℤ)<a+(n:ℤ)
      omega
    · intro hk
      refine ⟨(k-a).toNat,by omega,?_⟩
      change a+((k-a).toNat:ℤ)=k
      omega
  have H:∑k∈V,(if a≤k∧k<a+(n:ℤ) then w k else 0)=∑k∈I,w k:=by
    have eq:∀ k,(if a≤k∧k<a+(n:ℤ) then w k else 0)=(if k∈I then w k else 0):=by intro k;simp only [hI]
    simp_rw [eq]
    rw [←Finset.sum_filter]
    apply Finset.sum_subset
    · intro k hk
      exact (Finset.mem_filter.mp hk).2
    · intro k hk hnk
      apply hV
      intro hv
      exact hnk (Finset.mem_filter.mpr ⟨hv,hk⟩)
  rw [H,Finset.sum_map]
  rfl
theorem heightArrow_posRange (w:ℤ→ℝ) (V:Finset ℤ) (hV:∀ k∉V,w k=0) (u z:ℤ) (hz:0≤z):
    labCutArrowCoefficient V w u z=∑ j∈Finset.range z.natAbs,w (u+(j:ℤ)) := by
  rw [labCutArrowCoefficient_pos V w u z hz]
  have he : (z.natAbs:ℤ)=z:=by omega
  simpa only [he] using heightArrow_sumRange w V hV u z.natAbs
theorem heightArrow_negRange (w:ℤ→ℝ) (V:Finset ℤ) (hV:∀ k∉V,w k=0) (u z:ℤ) (hz:z≤0):
    labCutArrowCoefficient V w u z= -(∑ j∈Finset.range z.natAbs,w (u+z+(j:ℤ))) := by
  rw [labCutArrowCoefficient_neg V w u z hz]
  have he : u+z+(z.natAbs:ℤ)=u:=by omega
  rw [← heightArrow_sumRange w V hV (u+z) z.natAbs,he]
theorem heightArrow_boxPointBound (N:ℕ) (y:ℝ) (V:Finset ℤ)
    (hV:Finset.Icc ⌊y⌋ (⌊y⌋+(N:ℤ))⊆V) (u z:ℤ):
    |labCutArrowCoefficient V (heightBoxWeight N y) u z|≤z.natAbs/(N:ℝ) := by
  have hw:∀k∉V,heightBoxWeight N y k=0:=fun k hk=>heightBoxWeight_support N y k (fun hh=>hk (hV hh))
  have H(a:ℤ): |∑j∈Finset.range z.natAbs,heightBoxWeight N y (a+(j:ℤ))|≤z.natAbs/(N:ℝ):=by
    rw [abs_of_nonneg (Finset.sum_nonneg fun i hi=>heightBoxWeight_nonneg N y _)]
    calc
      _ ≤ ∑ _j∈Finset.range z.natAbs,(1:ℝ)/N:=Finset.sum_le_sum fun j hj=>heightBoxWeight_le N y _
      _ = _ := by simp [div_eq_mul_inv]
  by_cases hz:0≤z
  · rw [heightArrow_posRange _ _ hw u z hz]
    exact H u
  · rw [heightArrow_negRange _ _ hw u z (by omega),abs_neg]
    exact H (u+z)
#print axioms heightArrow_sumRange
#print axioms heightArrow_posRange
#print axioms heightArrow_negRange
#print axioms heightArrow_boxPointBound
end
end ASEP1D
