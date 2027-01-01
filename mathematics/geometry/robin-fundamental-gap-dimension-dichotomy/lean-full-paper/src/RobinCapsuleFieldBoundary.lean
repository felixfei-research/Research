import RobinCapsuleFieldDerivative
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal InnerProductSpace
namespace RobinFull
open RobinCapsule
set_option maxHeartbeats 2500000
def capTransverseIndices (d:ℕ):Finset (Fin (d+2)):=Finset.univ.erase 0
theorem cap_transverse_card (d:ℕ):(capTransverseIndices d).card=d+1:=by
  simp [capTransverseIndices]
theorem cap_transverse_sum (d:ℕ) (z:Ambient d):∑ i∈capTransverseIndices d,(z i)^2=‖capsuleCross d z‖^2:=by
  have H:=splitCoordinates_norm d z
  unfold capTransverseIndices
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ 0)]
  simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs] at H
  -- norm expression, unfold only target
  rw [show (∑ i:Fin (d+2),(z i)^2)=‖z‖^2 by simp [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]]
  change ‖z‖^2-(z 0)^2=‖capsuleCross d z‖^2
  have H':‖capsuleCross d z‖^2+(capsuleAxial d z)^2=‖z‖^2:=splitCoordinates_norm d z
  rw [capsule_axial_apply] at H'
  linarith
theorem cap_radial_sq_readout (d:ℕ) (ε:ℝ) (z:Ambient d):capRadialSq (capTransverseIndices d) ε z=‖capsuleCross d z‖^2/ε^2:=by
  unfold capRadialSq
  simp_rw [div_pow]
  rw [←Finset.sum_div,cap_transverse_sum]
theorem cap_normal_coordinate (d:ℕ) (D ε:ℝ) (z:Ambient d) (i:Fin (d+2)):
    capsuleNormal d D ε z i=if i=0 then (capsuleAxial d z-capsuleClamp D ε (capsuleAxial d z))/ε else z i/ε := by
  unfold capsuleNormal onAxis
  rw [PiLp.smul_apply,PiLp.sub_apply,EuclideanSpace.single_apply,capsule_axial_apply]
  split_ifs with hi
  · subst i;rw [smul_eq_mul];ring
  · rw [smul_eq_mul];ring
theorem cap_boundary_coefficient_ae (d:ℕ) {D ε β:ℝ} (hε:0<ε) (hD:ε<D/2):
    ∀ᵐ z ∂surfaceMeasure (capsuleActualCentered d D ε hε hD),
      β+(∑ i:Fin (d+2),outwardCovector (capsuleActualRegion d D ε hε hD) 0 z (EuclideanSpace.single i 1)*capDrift (capTransverseIndices d) ε (ε*β) i z)=
      β*(capsuleNormal d D ε z 0)^2*(1+ε*β*capRadialSq (capTransverseIndices d) ε z/(d+3)) := by
  classical
  let K:=capsuleActualCentered d D ε hε hD
  filter_upwards [capsule_outward_normal_ae d hε hD,radial_surface_supported K] with z hz hZ
  let S:=capTransverseIndices d
  let s:=capRadialSq S ε z
  let c:=capsuleLogCoeff S.card (ε*β) s
  have hs: s+(capsuleNormal d D ε z 0)^2=1:=by
    unfold s S
    rw [cap_radial_sq_readout,cap_normal_coordinate,if_pos rfl,div_pow]
    have H:=capsule_normal_frontier d hε hD hZ
    have H':‖z-onAxis d (capsuleClamp D ε (capsuleAxial d z))‖^2=ε^2:=congrArg (fun t:ℝ=>t^2) H
    rw [capsule_axis_distance_sq] at H'
    rw [←add_div,H',div_self (pow_ne_zero _ hε.ne')]
  have H:(∑ i:Fin (d+2),outwardCovector (capsuleActualRegion d D ε hε hD) 0 z (EuclideanSpace.single i 1)*capDrift S ε (ε*β) i z)=c*s/ε:=by
    rw [hz]
    have He (i:Fin (d+2)): (innerSL ℝ (capsuleNormal d D ε z)) (EuclideanSpace.single i 1)=capsuleNormal d D ε z i:=by
      change ⟪capsuleNormal d D ε z,EuclideanSpace.single i (1:ℝ)⟫_ℝ=_
      simp [EuclideanSpace.inner_single_right]
    simp_rw [He,capDrift]
    by_cases hS:S=∅
    · simp [hS,s,capRadialSq]
    · simp_rw [mul_ite,mul_zero]
      rw [Finset.sum_ite_mem,Finset.univ_inter]
      change (∑ i∈S,capsuleNormal d D ε z i*(c*z i/ε^2))=_
      unfold s capRadialSq
      rw [Finset.mul_sum,Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i hi
      have hi0:i≠0:=by simpa [S,capTransverseIndices] using hi
      rw [cap_normal_coordinate,if_neg hi0]
      field_simp <;> ring
  rw [H]
  change β+c*s/ε=β*(capsuleNormal d D ε z 0)^2*(1+ε*β*s/(d+3))
  unfold c capsuleLogCoeff S
  rw [cap_transverse_card]
  rw [show (capsuleNormal d D ε z 0)^2=1-s by linarith]
  have hD':(d:ℝ)+3≠0:=by positivity
  field_simp
  push_cast
  ring
#print axioms cap_transverse_sum
#print axioms cap_radial_sq_readout
#print axioms cap_boundary_coefficient_ae
end RobinFull
