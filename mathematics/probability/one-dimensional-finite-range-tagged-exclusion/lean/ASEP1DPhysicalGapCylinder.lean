import ASEP1DRankAmbientResolvent
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 8000000
theorem gapPosition_index_bound (g:ℤ→ℕ) (j:ℤ):|j|≤|gapPosition g j|:=by
  cases j with
  | ofNat n=>
    change |(n:ℤ)|≤|gapPosition g (n:ℤ)|
    have H:=gapPosition_ofNat_ge g n
    rw [abs_of_nonneg (by omega:0≤(n:ℤ)),abs_of_nonneg (by omega:0≤gapPosition g n)]
    exact H
  | negSucc n=>
    have H:=gapPosition_negSucc_le g n
    rw [abs_of_nonpos (by omega:(Int.negSucc n)≤0),abs_of_nonpos (by omega:gapPosition g (Int.negSucc n)≤0)]
    omega
theorem gapPosition_local (R:ℤ) (g h:ℤ→ℕ) (hgh:∀i∈Finset.Icc (-R) R,g i=h i)
    (j:ℤ) (hj:|j|≤R):gapPosition g j=gapPosition h j:=by
  cases j with
  | ofNat n=>
    unfold gapPosition
    apply Finset.sum_congr rfl
    intro i hi
    have H:=Finset.mem_range.mp hi
    have hiR:(i:ℤ)∈Finset.Icc (-R) R:=by change |(n:ℤ)|≤R at hj;rw [abs_of_nonneg (by omega:(0:ℤ)≤(n:ℤ))] at hj;rw [Finset.mem_Icc];omega
    rw [hgh _ hiR]
  | negSucc n=>
    unfold gapPosition
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have H:=Finset.mem_range.mp hi
    have hiR:Int.negSucc i∈Finset.Icc (-R) R:=by rw [abs_of_nonpos (by omega:Int.negSucc n≤0)] at hj;rw [Finset.mem_Icc];omega
    rw [hgh _ hiR]
theorem physicalCylinder_as_gapCylinder (R:ℤ) (F:(ℤ→Bool)→ℝ) (hF:orderPhysicalSupport R F):
    gapCylinderSupport (Finset.Icc (-R) R) (F ∘ gapDecode):=by
  intro g h hgh
  apply hF
  intro x hx
  have he:(∃j,gapPosition g j=x)↔∃j,gapPosition h j=x:=by
    constructor
    · rintro ⟨j,hj⟩
      have hi:|j|≤R:=(gapPosition_index_bound g j).trans (by rw [hj];exact hx)
      exact ⟨j,(gapPosition_local R g h hgh j hi).symm.trans hj⟩
    · rintro ⟨j,hj⟩
      have hi:|j|≤R:=(gapPosition_index_bound h j).trans (by rw [hj];exact hx)
      exact ⟨j,(gapPosition_local R g h hgh j hi).trans hj⟩
  cases e:palmOccupation (gapDecode g) x
  · by_contra! hn
    have h':palmOccupation (gapDecode h) x=true:=by cases h':palmOccupation (gapDecode h) x <;> simp_all
    have H:=(gapDecode_palm_iff h x).mp h'
    have :=(gapDecode_palm_iff g x).mpr (he.mpr H)
    simp_all
  · exact ((gapDecode_palm_iff h x).mpr (he.mp ((gapDecode_palm_iff g x).mp e))).symm
#print axioms gapPosition_index_bound
#print axioms gapPosition_local
#print axioms physicalCylinder_as_gapCylinder
end
end ASEP1D
