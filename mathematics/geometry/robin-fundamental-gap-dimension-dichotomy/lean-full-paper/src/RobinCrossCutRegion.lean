import RobinAxialChart
import RobinThinDomain
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
open RobinThin
set_option maxHeartbeats 1000000
def crossCut (k : ℕ) (a : ℝ) : Set (Point (k+2)) :=
  {y | (∀ j : Fin (k+2),|y j|<1) ∧ |y 0+y 1|<2-a ∧ |y 0-y 1|<2-a}
theorem cross_cut_open (k : ℕ) (a : ℝ) : IsOpen (crossCut k a) := by
  have he : crossCut k a=((⋂ j : Fin (k+2),{y : Point (k+2) | |y j|<1}) ∩
    {y : Point (k+2) | |y 0+y 1|<2-a} ∩ {y : Point (k+2) | |y 0-y 1|<2-a}) := by ext y; simp [crossCut,and_assoc]
  rw [he]
  exact ((isOpen_iInter_of_finite fun j=>isOpen_lt (by fun_prop) continuous_const).inter
    (isOpen_lt (by fun_prop) continuous_const)).inter (isOpen_lt (by fun_prop) continuous_const)
theorem cross_cut_convex (k : ℕ) (a : ℝ) : Convex ℝ (crossCut k a) := by
  intro x hx y hy s t hs ht hst
  obtain ⟨hx1,hxp,hxm⟩:=hx
  obtain ⟨hy1,hyp,hym⟩:=hy
  have H (p q c : ℝ) (hp : |p|<c) (hq : |q|<c) : |s*p+t*q|<c := by
    have H := (abs_barycentric hs ht (u:=p) (v:=q)).trans_lt (barycentric_strict hs ht hst hp hq)
    rwa [←add_mul,hst,one_mul] at H
  change (∀ j,|(s•x+t•y) j|<1) ∧ |(s•x+t•y) 0+(s•x+t•y) 1|<2-a ∧
    |(s•x+t•y) 0-(s•x+t•y) 1|<2-a
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  refine ⟨fun j=>H _ _ _ (hx1 j) (hy1 j),?_,?_⟩
  · convert H _ _ _ hxp hyp using 2 <;> ring
  · convert H _ _ _ hxm hym using 2 <;> ring
theorem cross_cut_outer (k : ℕ) (a : ℝ) {y : Point (k+2)} (hy : y∈crossCut k a) : ‖y‖≤(k:ℝ)+2 := by
  have H (i : Fin (k+2)) : (y i)^2≤1 := by nlinarith [abs_lt.mp (hy.1 i)]
  have H' : ‖y‖^2≤(k:ℝ)+2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs,sq_abs]
    exact (Finset.sum_le_sum (fun i _=>H i)).trans_eq (by simp)
  have hK : (2:ℝ)≤(k:ℝ)+2 := by linarith [Nat.cast_nonneg (α:=ℝ) k]
  nlinarith [norm_nonneg y]
theorem cross_cut_inner (k : ℕ) {a : ℝ} (ha : a≤1/10) :
    ball (0 : Point (k+2)) (1/2)⊆crossCut k a := by
  intro y hy
  rw [mem_ball,dist_zero_right] at hy
  have H (i : Fin (k+2)) : |y i|<1/2 := by
    rw [←Real.norm_eq_abs]
    exact (PiLp.norm_apply_le y i).trans_lt hy
  refine ⟨fun i=>(H i).trans (by norm_num),?_,?_⟩
  · have H' := (abs_add_le (y 0) (y 1)).trans_lt (add_lt_add (H 0) (H 1))
    linarith
  · have H' := (abs_sub (y 0) (y 1)).trans_lt (add_lt_add (H 0) (H 1))
    linarith
def crossCutRegion (k : ℕ) (a : ℝ) (ha : a≤1/10) : Region (k+2) :=
  ⟨crossCut k a,cross_cut_open k a,(isBounded_closedBall (x:=0) (r:=(k:ℝ)+2)).subset
    (fun y hy=>by simpa [mem_closedBall,dist_zero_right] using cross_cut_outer k a hy),
    cross_cut_convex k a,⟨0,cross_cut_inner k ha (mem_ball_self (by norm_num))⟩⟩
def crossCutCentered (k : ℕ) (a : ℝ) (ha : a≤1/10) : CenteredRegion (k+2) :=
  ⟨crossCutRegion k a ha,0,cross_cut_inner k ha (mem_ball_self (by norm_num))⟩
#print axioms cross_cut_open
#print axioms cross_cut_convex
#print axioms cross_cut_outer
#print axioms cross_cut_inner
end RobinFull
