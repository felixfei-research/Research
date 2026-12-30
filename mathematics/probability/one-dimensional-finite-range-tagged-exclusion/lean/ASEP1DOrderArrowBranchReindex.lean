import ASEP1DOrderArrowBranchIntegral
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem orderArrowBranch_nonzero_near (u z d:ℤ) (hd:d≠0) (h:(orderArrowBranch u z d).Nonempty):|u|≤|z|:=by
  obtain ⟨η,hη⟩:=h
  have H:¬(0<min u (u+z)∨max u (u+z)<0):=by
    intro ho
    have he:orderArrowShift (palmOccupation η) u z=0:=by unfold orderArrowShift;rw [if_pos ho]
    exact hd (hη.2.2.2.symm.trans he)
  by_cases hz:0≤z
  · rw [abs_of_nonneg hz,abs_le];omega
  · rw [abs_of_nonpos (by omega:z≤0),abs_le];omega
theorem orderArrowBranch_reverse_nonempty (u z d:ℤ) (h:(orderArrowBranch u z d).Nonempty):
    (orderArrowBranch (u+z-d) (-z) (-d)).Nonempty:=by
  obtain ⟨η,hη⟩:=h
  exact ⟨_,orderArrowBranch_update_mem u z d η hη⟩
def orderArrowIndex (I:Finset ℤ) (z:ℤ):Finset (ℤ×ℤ):=
  (I.product (orderShiftRange z)).filter fun x=>(orderArrowBranch x.1 z x.2).Nonempty
theorem orderArrowIndex_sum {G:Type*} [AddCommMonoid G] (I:Finset ℤ) (z:ℤ) (F:ℤ×ℤ→G)
    (hF:∀u d,¬(orderArrowBranch u z d).Nonempty→F (u,d)=0):
    (∑u∈I,∑d∈orderShiftRange z,F (u,d))=∑x∈orderArrowIndex I z,F x:=by
  rw [←Finset.sum_product]
  unfold orderArrowIndex
  symm;apply Finset.sum_subset (Finset.filter_subset _ _)
  intro x hx hnot
  have hn:¬(orderArrowBranch x.1 z x.2).Nonempty:=by intro H;apply hnot;exact Finset.mem_filter.mpr ⟨hx,H⟩
  exact hF x.1 x.2 hn
theorem orderArrowIndex_reindex {G:Type*} [AddCommMonoid G] (R z:ℤ) (hR:3*|z|≤R)
    (F:ℤ×ℤ→G):
    (∑x∈orderArrowIndex (Finset.Icc (-R) R) z,F (x.1+z-x.2,-x.2))=
      ∑y∈orderArrowIndex (Finset.Icc (-R+z) (R+z)) (-z),F y:=by
  apply Finset.sum_bij (fun x _=>(x.1+z-x.2,-x.2))
  · intro x hx
    have H:=Finset.mem_filter.mp hx
    have H1:=Finset.mem_product.mp H.1
    have hu:=H1.1
    have hd:=H1.2
    have hn:=H.2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨?_,?_⟩,orderArrowBranch_reverse_nonempty _ _ _ hn⟩
    · rw [Finset.mem_Icc] at hu ⊢
      by_cases h0:x.2=0
      · omega
      · have H:=orderArrowBranch_nonzero_near x.1 z x.2 h0 hn
        rw [orderShiftRange,Finset.mem_Icc] at hd
        rw [abs_le] at H
        omega
    · unfold orderShiftRange at hd ⊢
      rw [Finset.mem_Icc] at hd ⊢
      rw [abs_neg];omega
  · intro a ha b hb he
    have h1:=congrArg Prod.fst he
    have h2:=congrArg Prod.snd he
    apply Prod.ext <;> dsimp only at * <;> omega
  · intro y hy
    have H:=Finset.mem_filter.mp hy
    have H1:=Finset.mem_product.mp H.1
    have hn:=H.2
    let x:ℤ×ℤ:=(y.1-z-y.2,-y.2)
    have hxNon:(orderArrowBranch x.1 z x.2).Nonempty:=by
      have H:=orderArrowBranch_reverse_nonempty y.1 (-z) y.2 hn
      simpa [x,sub_eq_add_neg] using H
    refine ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_,?_⟩,hxNon⟩,?_⟩
    · have hu:=H1.1
      rw [Finset.mem_Icc] at hu ⊢
      change -R≤y.1-z-y.2∧y.1-z-y.2≤R
      by_cases h0:y.2=0
      · omega
      · have HH:=orderArrowBranch_nonzero_near y.1 (-z) y.2 h0 hn
        have hd:=H1.2
        rw [orderShiftRange,Finset.mem_Icc,abs_neg] at hd
        rw [abs_neg,abs_le] at HH
        have hza:=le_abs_self z
        have hzb:=neg_abs_le z
        omega
    · have hd:=H1.2
      unfold orderShiftRange at hd ⊢
      rw [Finset.mem_Icc,abs_neg] at hd
      rw [Finset.mem_Icc]
      change -|z|≤ -y.2∧ -y.2≤|z|
      omega
    · apply Prod.ext <;> simp [x] <;> omega
  · intro x hx;rfl
#print axioms orderArrowBranch_nonzero_near
#print axioms orderArrowBranch_reverse_nonempty
#print axioms orderArrowIndex_sum
#print axioms orderArrowIndex_reindex
end
end ASEP1D
