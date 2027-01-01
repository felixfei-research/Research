import RobinCrossCutVolume
import RobinWallVolumeDerivative
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology Pointwise
namespace RobinFull
set_option maxHeartbeats 800000
theorem cross_cut_inner_loose (k : ℕ) {a : ℝ} (ha : a≤1) :
    ball (0 : Point (k+2)) (1/4)⊆crossCut k a := by
  intro y hy
  rw [mem_ball,dist_zero_right] at hy
  have H (i : Fin (k+2)) : |y i|<1/4 := by
    rw [←Real.norm_eq_abs]
    exact (PiLp.norm_apply_le y i).trans_lt hy
  refine ⟨fun i=>(H i).trans (by norm_num),?_,?_⟩
  · have H' := (abs_add_le (y 0) (y 1)).trans_lt (add_lt_add (H 0) (H 1))
    linarith
  · have H' := (abs_sub (y 0) (y 1)).trans_lt (add_lt_add (H 0) (H 1))
    linarith
def crossCutLoose (k : ℕ) (a : ℝ) (ha : a≤1) : Region (k+2) :=
  ⟨crossCut k a,cross_cut_open k a,(isBounded_closedBall (x:=0) (r:=(k:ℝ)+2)).subset
    (fun y hy=>by simpa [mem_closedBall,dist_zero_right] using cross_cut_outer k a hy),
    cross_cut_convex k a,⟨0,cross_cut_inner_loose k ha (mem_ball_self (by norm_num))⟩⟩
theorem cross_cut_box_scaled (k : ℕ) {s a : ℝ} (hs : 0<s) :
    crossCutBox k s a=s•crossCut k (a/s) := by
  ext z
  constructor
  · intro hz
    refine ⟨s⁻¹•z,?_,?_⟩
    · obtain ⟨h1,h2,h3⟩:=hz
      change (∀ i,|(s⁻¹•z) i|<1) ∧ |(s⁻¹•z) 0+(s⁻¹•z) 1|<2-a/s ∧
        |(s⁻¹•z) 0-(s⁻¹•z) 1|<2-a/s
      simp only [PiLp.smul_apply,smul_eq_mul]
      refine ⟨?_,?_,?_⟩
      · intro i
        rw [abs_mul,abs_of_pos (inv_pos.mpr hs),←div_eq_inv_mul,div_lt_iff₀ hs,one_mul]
        exact h1 i
      · rw [←mul_add,abs_mul,abs_of_pos (inv_pos.mpr hs),←div_eq_inv_mul,div_lt_iff₀ hs]
        rw [show (2-a/s)*s=2*s-a by field_simp]
        exact h2
      · rw [←mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hs),←div_eq_inv_mul,div_lt_iff₀ hs]
        rw [show (2-a/s)*s=2*s-a by field_simp]
        exact h3
    · change s•(s⁻¹•z)=z
      rw [smul_smul,mul_inv_cancel₀ hs.ne',one_smul]
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨h1,h2,h3⟩:=hy
    change (∀ i,|(s•y) i|<s) ∧ |(s•y) 0+(s•y) 1|<2*s-a ∧ |(s•y) 0-(s•y) 1|<2*s-a
    simp only [PiLp.smul_apply,smul_eq_mul]
    refine ⟨?_,?_,?_⟩
    · intro i
      rw [abs_mul,abs_of_pos hs]
      simpa using mul_lt_mul_of_pos_left (h1 i) hs
    · rw [←mul_add,abs_mul,abs_of_pos hs]
      have H := mul_lt_mul_of_pos_left h2 hs
      rw [show s*(2-a/s)=2*s-a by field_simp] at H
      exact H
    · rw [←mul_sub,abs_mul,abs_of_pos hs]
      have H := mul_lt_mul_of_pos_left h3 hs
      rw [show s*(2-a/s)=2*s-a by field_simp] at H
      exact H
def crossCutBoxRegion (k : ℕ) (s a : ℝ) (hs : 0<s) (ha : a≤s) : Region (k+2) :=
  scaledRegion (crossCutLoose k (a/s) ((div_le_iff₀ hs).2 (by simpa using ha))) s hs
theorem cross_cut_box_region_carrier (k : ℕ) (s a : ℝ) (hs : 0<s) (ha : a≤s) :
    (crossCutBoxRegion k s a hs ha).carrier=crossCutBox k s a :=
  (cross_cut_box_scaled k hs).symm
theorem cross_cut_box_region_origin (k : ℕ) (s a : ℝ) (hs : 0<s) (ha : a≤s) :
    (0:Point (k+2))∈(crossCutBoxRegion k s a hs ha).carrier := by
  rw [cross_cut_box_region_carrier]
  exact ⟨fun i=>by simpa using hs,by simpa using (show 0<2*s-a by linarith),by simpa using (show 0<2*s-a by linarith)⟩
#print axioms cross_cut_inner_loose
#print axioms cross_cut_box_scaled
#print axioms cross_cut_box_region_carrier
#print axioms cross_cut_box_region_origin
end RobinFull
