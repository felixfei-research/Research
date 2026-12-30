import ASEP1DLineCylinderIndependence
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2500000
def lineCopyShift (R:ℕ) (i:ℕ):ℤ:=((2*R+1:ℕ):ℤ)*((i:ℤ)+1)
theorem lineCopyShift_disjoint (V:Finset ℤ) (R:ℕ) (hV:∀x∈V,|x|≤(R:ℤ)) (i j:ℕ) (hij:i≠j):
    Disjoint (gapShiftSupport (lineCopyShift R i) V) (gapShiftSupport (lineCopyShift R j) V):=by
  rw [Finset.disjoint_left]
  intro x hx hy
  obtain ⟨a,ha,he⟩:=Finset.mem_image.mp hx
  obtain ⟨b,hb,hf⟩:=Finset.mem_image.mp hy
  have ha':=abs_le.mp (hV a ha)
  have hb':=abs_le.mp (hV b hb)
  unfold lineCopyShift at he hf
  by_cases H:i<j
  · have H1:(i:ℤ)+1 ≤ (j:ℤ):=by omega
    have H2:=mul_le_mul_of_nonneg_left H1 (by positivity:0≤((2*R+1:ℕ):ℤ))
    push_cast at he hf H2
    nlinarith
  · have H1:(j:ℤ)+1 ≤ (i:ℤ):=by omega
    have H2:=mul_le_mul_of_nonneg_left H1 (by positivity:0≤((2*R+1:ℕ):ℤ))
    push_cast at he hf H2
    nlinarith
theorem lineCopyShift_outside (V:Finset ℤ) (R:ℕ) (hV:∀x∈V,|x|≤(R:ℤ)) (i:ℕ):
    ∀x∈V.toList,∀y∈V.toList,x+lineCopyShift R i≠y:=by
  intro x hx y hy he
  have hx':=abs_le.mp (hV x (Finset.mem_toList.mp hx))
  have hy':=abs_le.mp (hV y (Finset.mem_toList.mp hy))
  have H:((2*R+1:ℕ):ℤ)≤((2*R+1:ℕ):ℤ)*((i:ℤ)+1):=by
    exact le_mul_of_one_le_right (by positivity) (by omega)
  unfold lineCopyShift at he
  push_cast at H he
  linarith
def lineCylinderCopy (F:LineCylinderSpace) (V:Finset ℤ) (R i:ℕ):LineCylinderSpace:=
  lineCylinderPerm F (lineSwapWord (lineCopyShift R i) V.toList)
theorem lineCylinderCopy_exact (F:LineCylinderSpace) (V:Finset ℤ) (hF:orderCylinderSupport V F.1)
    (R:ℕ) (hV:∀x∈V,|x|≤(R:ℤ)) (i:ℕ) (η:ℤ→Bool):
    (lineCylinderCopy F V R i).1 η=F.1 (fun x=>η (lineCopyShift R i+x)):=by
  apply hF
  intro x hx
  change η (lineSwapWord (lineCopyShift R i) V.toList x)=_
  rw [lineSwapWord_translate _ _ (Finset.nodup_toList _) (lineCopyShift_outside V R hV i) _ (Finset.mem_toList.mpr hx),add_comm]
theorem lineCylinderCopy_support (F:LineCylinderSpace) (V:Finset ℤ) (hF:orderCylinderSupport V F.1)
    (R:ℕ) (hV:∀x∈V,|x|≤(R:ℤ)) (i:ℕ):
    orderCylinderSupport (gapShiftSupport (lineCopyShift R i) V) (lineCylinderCopy F V R i).1:=by
  intro η ξ h
  rw [lineCylinderCopy_exact F V hF R hV i η,lineCylinderCopy_exact F V hF R hV i ξ]
  apply hF
  intro x hx
  exact h _ (Finset.mem_image.mpr ⟨x,hx,rfl⟩)
#print axioms lineCopyShift_disjoint
#print axioms lineCopyShift_outside
#print axioms lineCylinderCopy_exact
#print axioms lineCylinderCopy_support
end
end ASEP1D
