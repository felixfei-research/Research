import ASEP1DGapClampCylinder
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
def gapCylinderSupport (V:Finset ℤ) (F:(ℤ→ℕ)→ℝ):Prop:=
  ∀g h,(∀j∈V,g j=h j)→F g=F h
def gapCylinderArrowOrigins (V:Finset ℤ) (η:ℤ→Bool) (L:ℤ):Finset ℤ:=
  V.biUnion (fun j=>Finset.Icc (orderPosition η j-L) (orderPosition η j+L) ∪
    Finset.Icc (orderPosition η (j+1)-L) (orderPosition η (j+1)+L))
theorem gapCylinderArrowOrigins_far (V:Finset ℤ) (η:ℤ→Bool) (hη:labTwoSided η) (L u z:ℤ) (hZ:|z|≤L)
    (hU:u∉gapCylinderArrowOrigins V η L) (F:(ℤ→ℕ)→ℝ) (hF:gapCylinderSupport V F):
    F (gapSequence (orderArrowUpdate η u z))=F (gapSequence η):=by
  apply hF
  intro j hj
  have H:u∉Finset.Icc (orderPosition η j-L) (orderPosition η j+L) ∪
    Finset.Icc (orderPosition η (j+1)-L) (orderPosition η (j+1)+L):=by
    intro hu;exact hU (Finset.mem_biUnion.mpr ⟨j,hj,hu⟩)
  rw [Finset.mem_union,not_or] at H
  simp only [Finset.mem_Icc,not_and_or,not_le] at H
  have hzz:=abs_le.mp hZ
  apply orderArrowUpdate_gap_outside η hη u z j
  · rcases H.1 with h|h <;> simp only [lt_min_iff,max_lt_iff] <;> omega
  · rcases H.2 with h|h <;> simp only [lt_min_iff,max_lt_iff] <;> omega
theorem gapCylinderClamp_eventual (V:Finset ℤ) (F:(ℤ→ℕ)→ℝ) (hF:gapCylinderSupport V F)
    (η:ℤ→Bool) (hη:labTwoSided η):
    ∀ᶠN:ℕ in atTop,F (gapSequence (orderClamp N η))=F (gapSequence η):=by
  let R:ℕ:=∑j∈V,((|orderPosition η j|).toNat+(|orderPosition η (j+1)|).toNat)
  filter_upwards [eventually_ge_atTop R] with N hN
  apply hF
  intro j hj
  have H:((|orderPosition η j|).toNat+(|orderPosition η (j+1)|).toNat)≤R:=Finset.single_le_sum (f:=fun j=>((|orderPosition η j|).toNat+(|orderPosition η (j+1)|).toNat)) (fun i hi=>Nat.zero_le _) hj
  have h1:(↑((|orderPosition η j|).toNat):ℤ)=|orderPosition η j|:=Int.toNat_of_nonneg (abs_nonneg _)
  have h2:(↑((|orderPosition η (j+1)|).toNat):ℤ)=|orderPosition η (j+1)|:=Int.toNat_of_nonneg (abs_nonneg _)
  apply gapSequence_clamp_exact (N:ℤ) η hη j (Int.natCast_nonneg _)
  · omega
  · omega
#print axioms gapCylinderArrowOrigins_far
#print axioms gapCylinderClamp_eventual
end
end ASEP1D
