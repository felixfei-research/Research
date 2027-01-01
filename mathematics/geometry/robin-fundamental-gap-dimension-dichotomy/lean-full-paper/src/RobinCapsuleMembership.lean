import RobinCapsuleActualRegion
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology Pointwise NNReal ENNReal
namespace RobinFull
open RobinCapsule
set_option maxHeartbeats 1500000
def capsuleAxial (d:ℕ) (z:Ambient d):ℝ:=(splitCoordinates d z).1
def capsuleCross (d:ℕ) (z:Ambient d):CrossSection d:=(splitCoordinates d z).2
theorem capsule_axial_apply (d:ℕ) (z:Ambient d):capsuleAxial d z=z 0:=rfl
theorem capsule_cross_apply (d:ℕ) (z:Ambient d) (i:Fin (d+1)):capsuleCross d z i=z i.succ:=by
  change z ((0:Fin (d+2)).succAbove i)=z i.succ
  rw [Fin.succAbove_zero]
theorem capsule_axis_distance_sq (d:ℕ) (z:Ambient d) (x:ℝ):‖z-onAxis d x‖^2=‖capsuleCross d z‖^2+(capsuleAxial d z-x)^2:=by
  have H:=splitCoordinates_norm d (z-onAxis d x)
  have h1:capsuleCross d (z-onAxis d x)=capsuleCross d z:=by
    ext i;rw [capsule_cross_apply,capsule_cross_apply]
    simp [onAxis,EuclideanSpace.single_apply]
  have h2:capsuleAxial d (z-onAxis d x)=capsuleAxial d z-x:=by
    rw [capsule_axial_apply,capsule_axial_apply];simp [onAxis]
  change ‖capsuleCross d (z-onAxis d x)‖^2+(capsuleAxial d (z-onAxis d x))^2=‖z-onAxis d x‖^2 at H
  rw [h1,h2] at H
  exact H.symm
def capsuleAxialExcess (D ε x:ℝ):ℝ:=max 0 (|x|-(D/2-ε))
theorem capsule_axial_excess_min (D ε x:ℝ) (hD:ε≤D/2):
    ∃ t∈Icc (-(D/2-ε)) (D/2-ε),|x-t|=capsuleAxialExcess D ε x ∧
      ∀ s∈Icc (-(D/2-ε)) (D/2-ε),capsuleAxialExcess D ε x≤|x-s| := by
  let a:=D/2-ε
  have ha:0≤a:=by dsimp [a];linarith
  let t:=max (-a) (min x a)
  have ht:t∈Icc (-a) a:=⟨le_max_left _ _,max_le (by linarith) (min_le_right _ _)⟩
  refine ⟨t,ht,?_,?_⟩
  · change |x-t|=max 0 (|x|-a)
    unfold t
    rcases lt_trichotomy x (-a) with h|h|h
    · rw [min_eq_left (by linarith),max_eq_left h.le,abs_of_nonpos (by linarith),abs_of_nonpos (by linarith),max_eq_right (by linarith)]
      ring
    · rw [h];simp [ha,abs_of_nonneg ha,min_eq_left (show -a≤a by linarith)]
    · by_cases hx:x≤a
      · rw [min_eq_left hx,max_eq_right h.le,sub_self,abs_zero,max_eq_left (sub_nonpos.mpr (abs_le.mpr ⟨h.le,hx⟩))]
      · rw [min_eq_right (le_of_not_ge hx),max_eq_right (by linarith),abs_of_nonneg (by linarith),abs_of_nonneg (by linarith),max_eq_right (by linarith)]
  · intro s hs
    change max 0 (|x|-a)≤|x-s|
    have hsA:|s|≤a:=abs_le.mpr hs
    have H:=abs_add_le (x-s) s
    rw [sub_add_cancel] at H
    exact max_le (abs_nonneg _) (by linarith)
theorem capsule_mem_squared (d:ℕ) {D ε:ℝ} (hε:0<ε) (hD:ε≤D/2) (z:Ambient d):
    z∈actualCapsule d D ε ↔ ‖capsuleCross d z‖^2+capsuleAxialExcess D ε (capsuleAxial d z)^2<ε^2 := by
  obtain ⟨t,ht,hEq,hMin⟩:=capsule_axial_excess_min D ε (capsuleAxial d z) hD
  have hE:0≤capsuleAxialExcess D ε (capsuleAxial d z):=le_max_left _ _
  constructor
  · rintro ⟨_,⟨s,hs,rfl⟩,v,hv,hZ⟩
    have hv':‖z-onAxis d s‖<ε:=by rw [←hZ,add_sub_cancel_left];simpa [mem_ball,dist_zero_right] using hv
    have hS:‖z-onAxis d s‖^2<ε^2:=pow_lt_pow_left₀ hv' (norm_nonneg _) (by norm_num)
    rw [capsule_axis_distance_sq] at hS
    have H:=pow_le_pow_left₀ hE (hMin s hs) 2
    rw [sq_abs] at H
    linarith
  · intro H
    have hT:‖z-onAxis d t‖^2<ε^2:=by rw [capsule_axis_distance_sq]; rwa [←hEq,sq_abs] at H
    have htN:‖z-onAxis d t‖<ε:=lt_of_pow_lt_pow_left₀ 2 hε.le hT
    refine ⟨onAxis d t,⟨t,ht,rfl⟩,z-onAxis d t,by simpa [mem_ball,dist_zero_right] using htN,?_⟩
    abel
#print axioms capsule_axis_distance_sq
#print axioms capsule_axial_excess_min
#print axioms capsule_mem_squared
end RobinFull
