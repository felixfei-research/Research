import ASEP1DGapClampGeneratorBound
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem orderArrowUpdate_twoSided (η:ℤ→Bool) (u z:ℤ) (hη:labTwoSided η):labTwoSided (orderArrowUpdate η u z):=by
  unfold orderArrowUpdate
  split_ifs with h
  · exact rootedEnv_twoSided _ _ (ordinaryJump_twoSided _ _ _ (palmOccupation_twoSided η hη))
  · exact hη
theorem orderArrowUpdate_far_palm (η:ℤ→Bool) (R u z:ℤ) (hR:0≤R) (hu:R+|z| < |u|):
    ∀x,|x|≤R→palmOccupation (orderArrowUpdate η u z) x=palmOccupation η x:=by
  intro x hx
  let F:(ℤ→Bool)→ℝ:=fun η=>if palmOccupation η x then 1 else 0
  have hF:orderPhysicalSupport R F:=by intro a b h;unfold F;rw [h x hx]
  have H:=orderArrowUpdate_farPhysical R F hF hR η u z hu
  unfold F at H
  by_cases h1:palmOccupation (orderArrowUpdate η u z) x<;>by_cases h2:palmOccupation η x<;>simp_all
theorem gapClampGenerator_eventual (S:Finset ℤ) (p:ℤ→ℝ) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (V:Finset ℤ) (F:(ℤ→ℕ)→ℝ) (hF:gapCylinderSupport V F) (η:ℤ→Bool) (hη:labTwoSided η):
    ∀ᶠN:ℕ in atTop,orderEnvGenerator S p (N:ℤ) L (fun ξ=>F (gapSequence (orderClamp N ξ))) η=orderGapGenerator S p L V F η:=by
  obtain ⟨R,hR,hLoc⟩:=gapCylinder_localPhysical V F hF η hη
  let U:=Finset.Icc (-(R+L)) (R+L)
  have hEv:∀ᶠN:ℕ in atTop,∀z∈S,∀u∈U,F (gapSequence (orderClamp N (orderArrowUpdate η u z)))=F (gapSequence (orderArrowUpdate η u z)):=by
    rw [Filter.eventually_all_finset]
    intro z hz
    rw [Filter.eventually_all_finset]
    intro u hu
    exact gapCylinderClamp_eventual V F hF (orderArrowUpdate η u z) (orderArrowUpdate_twoSided η u z hη)
  filter_upwards [hEv,gapCylinderClamp_eventual V F hF η hη,eventually_ge_atTop R.toNat] with N hgood hbase hN
  have hNR:R≤(N:ℤ):=by have E:((R.toNat:ℕ):ℤ)=R:=Int.toNat_of_nonneg hR;omega
  let T:=Finset.Icc (-((N:ℤ)+L)) ((N:ℤ)+L)
  let A:=gapCylinderArrowOrigins V η L
  have hUT:U⊆T:=by
    intro u hu
    rw [Finset.mem_Icc] at hu ⊢
    omega
  have hfar(z:ℤ)(hz:z∈S)(u:ℤ)(hu:u∉U):R+|z| < |u|:=by
    unfold U at hu
    rw [Finset.mem_Icc,←abs_le,not_le] at hu
    exact lt_of_le_of_lt (by linarith [hZ z hz]) hu
  have hbaseFar(z:ℤ)(hz:z∈S)(u:ℤ)(hu:u∉U):
      F (gapSequence (orderArrowUpdate η u z))=F (gapSequence η):=
    hLoc _ (orderArrowUpdate_twoSided η u z hη) (fun x hx=>(orderArrowUpdate_far_palm η R u z hR (hfar z hz u hu) x hx).symm)
  have hclampFar(z:ℤ)(hz:z∈S)(u:ℤ)(hu:u∉U):
      F (gapSequence (orderClamp N (orderArrowUpdate η u z)))=F (gapSequence η):=
    hLoc _ (orderClamp_twoSided N _) (fun x hx=>(orderArrowUpdate_far_palm η R u z hR (hfar z hz u hu) x hx).symm.trans
      (orderClamp_palm N (orderArrowUpdate η u z) x (hx.trans hNR)).symm)
  unfold orderEnvGenerator orderGapGenerator
  apply Finset.sum_congr rfl
  intro z hz
  congr 1
  let fn:=fun u=>F (gapSequence (orderClamp N (orderArrowUpdate η u z)))-F (gapSequence (orderClamp N η))
  let f:=fun u=>F (gapSequence (orderArrowUpdate η u z))-F (gapSequence η)
  change (∑u∈T,fn u)=∑u∈A,f u
  have h1:(∑u∈U,fn u)=∑u∈T,fn u:=Finset.sum_subset hUT (by intro u hu hnot;unfold fn;rw [hclampFar z hz u hnot,hbase,sub_self])
  have h2:(∑u∈U∩A,f u)=∑u∈U,f u:=Finset.sum_subset Finset.inter_subset_left (by
    intro u hu hnot
    unfold f
    rw [gapCylinderArrowOrigins_far V η hη L u z (hZ z hz) (fun H=>hnot (Finset.mem_inter.mpr ⟨hu,H⟩)) F hF,sub_self])
  have h3:(∑u∈U∩A,f u)=∑u∈A,f u:=Finset.sum_subset Finset.inter_subset_right (by
    intro u hu hnot
    unfold f
    rw [hbaseFar z hz u (fun H=>hnot (Finset.mem_inter.mpr ⟨H,hu⟩)),sub_self])
  rw [←h1,←h3,h2]
  apply Finset.sum_congr rfl
  intro u hu
  unfold fn f
  rw [hgood z hz u hu,hbase]
#print axioms orderArrowUpdate_twoSided
#print axioms orderArrowUpdate_far_palm
#print axioms gapClampGenerator_eventual
end
end ASEP1D
