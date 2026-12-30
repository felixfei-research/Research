import ASEP1DActualEventRankFluxSupport
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
def gatedPhysicalRankFlux (η:ℤ→Bool) (u z:ℤ) (F:(ℤ→Bool)→ℝ) (j:ℤ):ℝ:=
  if η∈orderArrowGateSet u z then physicalRankFlux η u z F j else 0
def gatedPhysicalRankCorrection (η:ℤ→Bool) (u z:ℤ) (F:(ℤ→Bool)→ℝ) (j:ℤ):ℝ:=
  if η∈orderArrowGateSet u z then physicalRankCorrection η u z F j else 0
def actualRankFlux (S:Finset ℤ) (p:ℤ→ℝ) (F:(ℤ→Bool)→ℝ) (η:ℤ→Bool):ℝ:=
  ∑z∈S,p z*∑u∈orderShiftRange z,gatedPhysicalRankFlux η u z F 0
theorem gatedPhysicalRankFlux_divergence (η:ℤ→Bool) (u z j:ℤ) (F:(ℤ→Bool)→ℝ):
    gatedPhysicalRankFlux η u z F j-gatedPhysicalRankFlux η u z F (j-1)=gatedPhysicalRankCorrection η u z F j:=by
  unfold gatedPhysicalRankFlux gatedPhysicalRankCorrection
  split_ifs
  · exact physicalRankFlux_divergence η u z F j
  · ring
theorem gatedPhysicalRankFlux_reroot (η:ℤ→Bool) (hη:labTwoSided η) (u z k j:ℤ) (F:(ℤ→Bool)→ℝ):
    gatedPhysicalRankFlux (orderReroot η k) (u-orderPosition η k) z F j=gatedPhysicalRankFlux η u z F (k+j):=by
  have hP:palmOccupation (orderReroot η k)=fun x=>palmOccupation η (orderPosition η k+x):=funext fun x=>orderReroot_palm η k hη.1 hη.2 x
  have he:orderReroot η k∈orderArrowGateSet (u-orderPosition η k) z↔η∈orderArrowGateSet u z:=by
    unfold orderArrowGateSet
    simp only [Set.mem_setOf_eq,hP]
    rw [show orderPosition η k+(u-orderPosition η k)=u by ring,show orderPosition η k+(u-orderPosition η k+z)=u+z by ring]
  unfold gatedPhysicalRankFlux
  simp only [he]
  split_ifs
  · exact physicalRankFlux_reroot η hη u z k j F
  · rfl
theorem gatedPhysicalRankFlux_zero_far (η:ℤ→Bool) (hη:labTwoSided η) (u z j:ℤ) (hz:z≠0)
    (h:|z| < |u-orderPosition η j|) (F:(ℤ→Bool)→ℝ):
    gatedPhysicalRankFlux η u z F j=0:=by
  unfold gatedPhysicalRankFlux
  split_ifs with H
  · exact physicalRankFlux_farZero η hη u z j hz H.1 H.2 F h
  · rfl
theorem gatedPhysicalRankCorrection_zero_far (η:ℤ→Bool) (u z:ℤ) (h:|z| < |u|) (F:(ℤ→Bool)→ℝ):
    gatedPhysicalRankCorrection η u z F 0=0:=by
  unfold gatedPhysicalRankCorrection
  split_ifs with H
  · apply physicalRankCorrection_outsideInterval
    rw [orderPosition_zero]
    have hz:=abs_le.mp (le_refl |z|)
    by_cases hu:0≤u
    · rw [abs_of_nonneg hu] at h
      left;omega
    · rw [abs_of_nonpos (by omega:u≤0)] at h
      right;omega
  · rfl
theorem gatedPhysicalRankFlux_previous_far (η:ℤ→Bool) (hη:labTwoSided η) (u z:ℤ) (hz:z≠0) (h:|z| < |u|) (F:(ℤ→Bool)→ℝ):
    gatedPhysicalRankFlux η u z F (-1)=0:=by
  have H:=gatedPhysicalRankFlux_divergence η u z 0 F
  rw [gatedPhysicalRankFlux_zero_far η hη u z 0 hz (by rwa [orderPosition_zero,sub_zero]) F,gatedPhysicalRankCorrection_zero_far η u z h F] at H
  norm_num at H
  exact H
theorem actualRankFlux_previous (η:ℤ→Bool) (hη:labTwoSided η) (uZ:ℤ) (hz:uZ≠0) (F:(ℤ→Bool)→ℝ):
    ∑u∈orderShiftRange uZ,gatedPhysicalRankFlux (orderReroot η (-1)) u uZ F 0=
      ∑u∈orderShiftRange uZ,gatedPhysicalRankFlux η u uZ F (-1):=by
  let A:=orderShiftRange uZ
  let X:=orderPosition η (-1)
  let B:=A.image (fun u=>u+X)
  let G:=fun u=>gatedPhysicalRankFlux η u uZ F (-1)
  have hA:∀u∉A,G u=0:=by
    intro u hu
    have H:|uZ| < |u|:=by unfold A orderShiftRange at hu;rw [Finset.mem_Icc,←abs_le] at hu;omega
    exact gatedPhysicalRankFlux_previous_far η hη u uZ hz H F
  have hB:∀u∉B,G u=0:=by
    intro u hu
    have H:u-X∉A:=fun h=>hu (Finset.mem_image.mpr ⟨u-X,h,by ring⟩)
    have HF:|uZ| < |u-X|:=by unfold A orderShiftRange at H;rw [Finset.mem_Icc,←abs_le] at H;omega
    exact gatedPhysicalRankFlux_zero_far η hη u uZ (-1) hz HF F
  change ∑u∈A,gatedPhysicalRankFlux (orderReroot η (-1)) u uZ F 0=∑u∈A,G u
  rw [←finiteSum_sameSupport B A G hB hA]
  unfold B
  rw [Finset.sum_image (by intro a ha b hb H;change a+X=b+X at H;omega)]
  apply Finset.sum_congr rfl
  intro u hu
  have H:=gatedPhysicalRankFlux_reroot η hη (u+X) uZ (-1) 0 F
  change gatedPhysicalRankFlux (orderReroot η (-1)) (u+X-X) uZ F 0=gatedPhysicalRankFlux η (u+X) uZ F (-1+0) at H
  simpa only [add_sub_cancel_right,add_zero,G] using H
#print axioms gatedPhysicalRankFlux_divergence
#print axioms gatedPhysicalRankFlux_reroot
#print axioms gatedPhysicalRankFlux_zero_far
#print axioms gatedPhysicalRankCorrection_zero_far
#print axioms gatedPhysicalRankFlux_previous_far
#print axioms actualRankFlux_previous
end
end ASEP1D
