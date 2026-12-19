import RobinCapsuleGeometry
import Mathlib.Analysis.Normed.Group.Pointwise

open Filter Set Topology Metric
open scoped Pointwise

noncomputable section
namespace RobinCapsule

def onAxis (d : ℕ) (a : ℝ) : Ambient d := EuclideanSpace.single 0 a

def actualCapsule (d : ℕ) (D ε : ℝ) : Set (Ambient d) :=
  onAxis d '' Icc (-(D/2-ε)) (D/2-ε) + ball 0 ε

theorem axis_add (d : ℕ) (a b : ℝ) : onAxis d (a+b)=onAxis d a+onAxis d b := by
  ext i
  simp [onAxis,EuclideanSpace.single_apply]
  split <;> simp

theorem axis_neg (d : ℕ) (a : ℝ) : onAxis d (-a)= -onAxis d a := by
  ext i
  simp [onAxis,EuclideanSpace.single_apply]
  split <;> simp

theorem axis_norm (d : ℕ) (a : ℝ) : ‖onAxis d a‖=|a| := by
  simp [onAxis,Real.norm_eq_abs]

theorem axis_dist (d : ℕ) (a b : ℝ) : dist (onAxis d a) (onAxis d b)=|a-b| := by
  rw [dist_eq_norm,sub_eq_add_neg,←axis_neg,←axis_add,axis_norm,←sub_eq_add_neg]

theorem capsule_dist_bound (d : ℕ) {D ε : ℝ} (hε : 0<ε)
    {x y : Ambient d} (hx : x∈actualCapsule d D ε) (hy : y∈actualCapsule d D ε) :
    dist x y ≤ D := by
  rcases hx with ⟨_,⟨a,ha,rfl⟩,u,hu,rfl⟩
  rcases hy with ⟨_,⟨b,hb,rfl⟩,v,hv,rfl⟩
  have hz : dist (onAxis d a+u) (onAxis d b+v) ≤
      dist (onAxis d a) (onAxis d b)+dist u v := by
    simp only [dist_eq_norm]
    have hf : onAxis d a+u-(onAxis d b+v)=(onAxis d a-onAxis d b)+(u-v) := by abel
    rw [hf]
    exact norm_add_le _ _
  rw [axis_dist] at hz
  have hab : |a-b|≤D-2*ε := abs_le.mpr ⟨by linarith [ha.1,hb.2],by linarith [ha.2,hb.1]⟩
  have huv : dist u v<2*ε := by
    have h1 : dist u 0<ε := hu
    have h2 : dist v 0<ε := hv
    rw [dist_comm v] at h2
    linarith [dist_triangle u 0 v]
  linarith

theorem point_mem_actualCapsule (d : ℕ) {D ε t : ℝ} (hε : 0<ε) (hDε : ε≤D/2)
    (ht : 0<t) (htt : t<ε) :
    onAxis d (D/2-t) ∈ actualCapsule d D ε ∧ onAxis d (-(D/2-t)) ∈ actualCapsule d D ε := by
  have hAx : D/2-ε∈Icc (-(D/2-ε)) (D/2-ε) := ⟨by linarith,le_rfl⟩
  have hAx₀ : -(D/2-ε)∈Icc (-(D/2-ε)) (D/2-ε) := ⟨le_rfl,by linarith⟩
  refine ⟨⟨onAxis d (D/2-ε),⟨_,hAx,rfl⟩,onAxis d (ε-t),?_ ,?_⟩,
    ⟨onAxis d (-(D/2-ε)),⟨_,hAx₀,rfl⟩,onAxis d (-(ε-t)),?_ ,?_⟩⟩
  · rw [mem_ball,dist_zero_right,axis_norm,abs_of_pos (by linarith : 0<ε-t)]
    linarith
  · simp only [←axis_add]
    congr 1
    ring
  · rw [mem_ball,dist_zero_right,axis_norm,abs_neg,abs_of_pos (by linarith : 0<ε-t)]
    linarith
  · simp only [←axis_add]
    congr 1
    ring

theorem actual_capsule_fixed_diameter (d : ℕ) {D ε : ℝ}
    (hε : 0<ε) (hDε : ε≤D/2) : Metric.diam (actualCapsule d D ε)=D := by
  have hD : 0<D := by linarith
  have hup : Metric.diam (actualCapsule d D ε)≤D :=
    Metric.diam_le_of_forall_dist_le hD.le (fun x hx y hy => capsule_dist_bound d hε hx hy)
  apply le_antisymm hup
  by_contra! hh
  let t := min (ε/2) ((D-Metric.diam (actualCapsule d D ε))/4)
  have htp : 0<t := lt_min (by positivity) (by linarith)
  have hte : t<ε := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨hp,hn⟩ := point_mem_actualCapsule d hε hDε htp hte
  have hb : Bornology.IsBounded (actualCapsule d D ε) :=
    Metric.isBounded_iff.mpr ⟨D, fun x hx y hy => capsule_dist_bound d hε hx hy⟩
  have hd := Metric.dist_le_diam_of_mem hb hp hn
  rw [axis_dist,abs_of_nonneg (by linarith : 0≤D/2-t-(-(D/2-t)))] at hd
  have ht := min_le_right (ε/2) ((D-Metric.diam (actualCapsule d D ε))/4)
  change t≤_ at ht
  linarith

#print axioms actual_capsule_fixed_diameter
end RobinCapsule
