import ASEP1DPhysicalRankHeightAllReal
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
namespace ASEP1D
noncomputable section
def lineSignedCarrier (D:Finset ℤ):Finset ℤ:=D∪D.image (fun z=> -z)
def lineKernelZeroExtend (D:Finset ℤ) (p:ℤ→ℝ) (z:ℤ):ℝ:=if z∈D then p z else 0
theorem lineSignedCarrier_nonzero (D:Finset ℤ) (hD:0∉D):0∉lineSignedCarrier D:=by
  unfold lineSignedCarrier
  simp [hD]
theorem lineSignedCarrier_sym (D:Finset ℤ) (z:ℤ):-z∈lineSignedCarrier D↔z∈lineSignedCarrier D:=by
  unfold lineSignedCarrier
  have H (x:ℤ):x∈D.image (fun z=> -z)↔ -x∈D:=by
    constructor
    · intro h
      obtain ⟨r,hr,he⟩:=Finset.mem_image.mp h
      have hR:r= -x:=by omega
      rwa [←hR]
    · intro h
      exact Finset.mem_image.mpr ⟨-x,h,by simp⟩
  simp only [Finset.mem_union,H,neg_neg]
  exact or_comm
theorem lineKernelZeroExtend_nonneg (D:Finset ℤ) (p:ℤ→ℝ) (hp:∀z∈D,0≤p z):∀z,0≤lineKernelZeroExtend D p z:=by
  intro z
  unfold lineKernelZeroExtend
  split_ifs with h
  · exact hp z h
  · exact le_rfl
theorem lineKernelZeroExtend_positive (D:Finset ℤ) (p:ℤ→ℝ):
    labPositiveSteps (lineSignedCarrier D) (lineKernelZeroExtend D p)=labPositiveSteps D p:=by
  ext z
  simp only [labPositiveSteps,Set.mem_setOf_eq,lineSignedCarrier,Finset.mem_union,lineKernelZeroExtend]
  by_cases h:z∈D <;> simp [h]
theorem lineKernelZeroExtend_moment (D:Finset ℤ) (p f:ℤ→ℝ):
    (∑z∈lineSignedCarrier D,lineKernelZeroExtend D p z*f z)=∑z∈D,p z*f z:=by
  have hsub:D⊆lineSignedCarrier D:=by unfold lineSignedCarrier;exact Finset.subset_union_left
  rw [←Finset.sum_subset hsub (fun z hz hzd=>by simp [lineKernelZeroExtend,hzd])]
  exact Finset.sum_congr rfl (fun z hz=>by simp [lineKernelZeroExtend,hz])
theorem lineKernelZeroExtend_total (D:Finset ℤ) (p:ℤ→ℝ):
    (∑z∈lineSignedCarrier D,lineKernelZeroExtend D p z)=∑z∈D,p z:=by simpa using lineKernelZeroExtend_moment D p (fun _=>1)
theorem lineKernelZeroExtend_drift (D:Finset ℤ) (p:ℤ→ℝ):
    (∑z∈lineSignedCarrier D,lineKernelZeroExtend D p z*(z:ℝ))=∑z∈D,p z*(z:ℝ):=lineKernelZeroExtend_moment D p (fun z=>(z:ℝ))
#print axioms lineSignedCarrier_nonzero
#print axioms lineSignedCarrier_sym
#print axioms lineKernelZeroExtend_nonneg
#print axioms lineKernelZeroExtend_positive
#print axioms lineKernelZeroExtend_moment
#print axioms lineKernelZeroExtend_total
#print axioms lineKernelZeroExtend_drift
end
end ASEP1D
