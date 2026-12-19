import CHKPlanarInterpolator
import Mathlib.Analysis.InnerProductSpace.PiL2
open WithLp
namespace CHKClock
noncomputable def wedgePoint (s t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (![s+t/2,t*Real.sqrt 3/2] : Fin 2→ℝ)

theorem point_norm_sq (s t : ℝ) : ‖wedgePoint s t‖^2=s^2+t^2+s*t := by
  have hs : (Real.sqrt 3)^2=3 := Real.sq_sqrt (by norm_num)
  rw [EuclideanSpace.norm_sq_eq]
  simp [wedgePoint,Fin.sum_univ_two,sq_abs]
  linear_combination t^2/4*hs

theorem point_sub (s t x y : ℝ) :
    wedgePoint s t-wedgePoint x y = wedgePoint (s-x) (t-y) := by
  ext i
  fin_cases i <;> simp [wedgePoint,PiLp.sub_apply] <;> ring

theorem point_node_square (x y : ℕ) : ‖wedgePoint x y‖^2=radialSq (pairNode x y) := by
  rw [point_norm_sq,pairNode_radial]

theorem upper_face_distances {σ τ : ℝ} (hs : 0≤σ) (ht : 0≤τ) (h1 : σ+τ≤1) :
    σ^2+τ^2+σ*τ≤1 ∧ (σ-1)^2+τ^2+(σ-1)*τ≤1 ∧
      σ^2+(τ-1)^2+σ*(τ-1)≤1 := by
  have H (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (hab : a+b≤1) : a^2+b^2+a*b≤1 := by
    have h := sq_le_sq' (show -1≤a+b by linarith) hab
    nlinarith only [h,mul_nonneg ha hb]
  refine ⟨H _ _ hs ht h1,?_,?_⟩
  · have h := H (1-σ-τ) τ (by linarith) ht (by linarith)
    linarith only [show (σ-1)^2+τ^2+(σ-1)*τ=(1-σ-τ)^2+τ^2+(1-σ-τ)*τ by ring,h]
  · have h := H σ (1-σ-τ) hs (by linarith) (by linarith)
    linarith only [show σ^2+(τ-1)^2+σ*(τ-1)=σ^2+(1-σ-τ)^2+σ*(1-σ-τ) by ring,h]

theorem lower_face_distances {σ τ : ℝ} (hs : σ≤1) (ht : τ≤1) (h1 : 1≤σ+τ) :
    (σ-1)^2+(τ-1)^2+(σ-1)*(τ-1)≤1 ∧
      σ^2+(τ-1)^2+σ*(τ-1)≤1 ∧ (σ-1)^2+τ^2+(σ-1)*τ≤1 := by
  obtain ⟨a,b,c⟩ := upper_face_distances (show 0≤1-σ by linarith) (show 0≤1-τ by linarith) (by linarith)
  refine ⟨?_,?_,?_⟩ <;> nlinarith only [a,b,c]

theorem node_radius_near {s t : ℝ} {x y : ℕ}
    (h : (s-x)^2+(t-y)^2+(s-x)*(t-y)≤1) :
    ‖wedgePoint x y‖≤‖wedgePoint s t‖+1 ∧ ‖wedgePoint s t‖≤‖wedgePoint x y‖+1 := by
  have ha : ‖wedgePoint s t-wedgePoint x y‖≤1 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [point_sub,point_norm_sq]
    norm_num
    exact h
  constructor
  · have hb := norm_add_le (wedgePoint s t) (-(wedgePoint s t-wedgePoint x y))
    rw [neg_sub,add_sub_cancel, norm_sub_rev] at hb
    linarith
  · have hb := norm_add_le (wedgePoint x y) (wedgePoint s t-wedgePoint x y)
    rw [add_sub_cancel] at hb
    linarith

end CHKClock
