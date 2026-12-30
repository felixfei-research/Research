import ASEP1DLabEnvGenerator
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1000000
theorem labComplement_arrow (η:ℤ→Bool) (u z:ℤ) (hz:z≠0):
    labComplement (labArrowUpdate η u z)=labArrowUpdate (labComplement η) (u+z) (-z):=by
  have he:u+z+-z=u:=by ring
  have hne:u≠u+z:=by omega
  funext x
  unfold labArrowUpdate
  rw [he]
  by_cases h:η u=true∧η (u+z)=false
  · have h':labComplement η (u+z)=true∧labComplement η u=false:=by simp [labComplement,h.1,h.2]
    rw [if_pos h,if_pos h']
    unfold labComplement ordinaryJump
    by_cases h1:x=u
    · subst x;simp [hne]
    · by_cases h2:x=u+z
      · subst x;simp [h1]
      · simp [h1,h2]
  · have h':¬(labComplement η (u+z)=true∧labComplement η u=false):=by
      simpa [labComplement,and_comm] using h
    rw [if_neg h,if_neg h']
theorem labComplement_support (R:ℤ) (F:(ℤ→Bool)→ℝ) (hF:labPhysicalSupport R F):labPhysicalSupport R (F∘labComplement):=by
  intro η ξ h
  apply hF
  intro x hx
  simp [labComplement,h x hx]
theorem labArrowUpdate_farPhysical (R L:ℤ) (F:(ℤ→Bool)→ℝ) (hF:labPhysicalSupport R F) (η:ℤ→Bool) (u z:ℤ)
    (hz:|z|≤L) (hu:R+L < |u|):F (labArrowUpdate η u z)=F η:=by
  unfold labArrowUpdate
  split_ifs
  · exact labJumpIncrement_far R L u z hz hu F hF η
  · rfl
theorem labComplement_directionSum (R L:ℤ) (hR:0≤R) (hL:0≤L) (z:ℤ) (hz:z≠0) (hzL:|z|≤L)
    (F:(ℤ→Bool)→ℝ) (hF:labPhysicalSupport R F) (η:ℤ→Bool):
    (∑u∈Finset.Icc (-(R+L)) (R+L), (F (labComplement (labArrowUpdate η u z))-F (labComplement η)))=
    ∑u∈Finset.Icc (-(R+L)) (R+L), (F (labArrowUpdate (labComplement η) u (-z))-F (labComplement η)):=by
  let K:=R+2*L
  let A:=Finset.Icc (-(R+L)) (R+L)
  let B:=Finset.Icc (-K) K
  let G:=fun v=>F (labArrowUpdate (labComplement η) v (-z))-F (labComplement η)
  have hA:∀u, u∉A→G u=0:=by
    intro u hu
    have hfar:R+L < |u|:=by
      by_contra! h
      exact hu (Finset.mem_Icc.mpr (abs_le.mp h))
    unfold G
    rw [labArrowUpdate_farPhysical R L F hF _ _ _ (by simpa using hzL) hfar,sub_self]
  simp_rw [labComplement_arrow η _ z hz]
  change ∑u∈A,G (u+z)=∑u∈A,G u
  have he:∑u∈A,G (u+z)=∑v∈A.image (fun u=>u+z),G v:=by
    rw [Finset.sum_image];intro a ha b hb h;change a+z=b+z at h;omega
  rw [he]
  apply Finset.sum_eq_of_zero_symmDiff
  · intro v hv hn
    exact hA v hn
  · intro v hv hn
    have hn':v-z∉A:=by
      intro h
      exact hn (Finset.mem_image.mpr ⟨v-z,h,by ring⟩)
    have hfar:R+L < |v-z|:=by
      by_contra! h
      exact hn' (Finset.mem_Icc.mpr (abs_le.mp h))
    have H:=labArrowUpdate_farPhysical R L (F∘labComplement) (labComplement_support R F hF) η (v-z) z hzL hfar
    simp only [Function.comp_apply] at H
    rw [labComplement_arrow η (v-z) z hz,show v-z+z=v by ring] at H
    unfold G;rw [H,sub_self]
theorem labComplement_generator (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S)
    (p:ℤ→ℝ) (R L:ℤ) (hR:0≤R) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (F:(ℤ→Bool)→ℝ) (hF:labPhysicalSupport R F) (η:ℤ→Bool):
    labEnvGenerator S (reversedLineRate p) R L (F∘labComplement) η=
      labEnvGenerator S p R L F (labComplement η):=by
  unfold labEnvGenerator reversedLineRate
  simp only [Function.comp_apply]
  rw [Finset.sum_congr rfl fun z hz=>congrArg (fun a=>p (-z)*a) (labComplement_directionSum R L hR hL z (fun h=>hS (h ▸ hz)) (hZ z hz) F hF η)]
  apply Finset.sum_bij (fun z _=>-z)
  · intro z hz;exact (hSym z).mp hz
  · intro z hz w hw he;omega
  · intro z hz;exact ⟨-z,(hSym z).mp hz,neg_neg z⟩
  · intro z hz;rfl
#print axioms labComplement_arrow
#print axioms labComplement_support
#print axioms labArrowUpdate_farPhysical
#print axioms labComplement_directionSum
#print axioms labComplement_generator
end
end ASEP1D
