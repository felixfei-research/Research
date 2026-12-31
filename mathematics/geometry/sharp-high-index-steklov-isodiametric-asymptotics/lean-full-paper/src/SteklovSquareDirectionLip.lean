import SteklovSquareDirectionCover

noncomputable section
open Set Metric MeasureTheory
open scoped NNReal ENNReal Pointwise Topology
namespace SharpSteklov

theorem steklov_square_direction_lip (i : Fin 4) : LipschitzWith 1 (steklovSquareDir i) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  apply le_of_sq_le_sq _ (by positivity)
  simp only [NNReal.coe_one,one_mul,Real.dist_eq,sq_abs]
  fin_cases i
  · change dist (steklovSquareDir (0:Fin 4) x) (steklovSquareDir (0:Fin 4) y)^2 ≤ (x-y)^2
    simp only [steklov_square_dir_zero,planeCart_dist_sq,sub_self,zero_pow (by decide : (2:ℕ)≠0),zero_add,le_refl]
  · change dist (steklovSquareDir (1:Fin 4) x) (steklovSquareDir (1:Fin 4) y)^2 ≤ (x-y)^2
    simp only [steklov_square_dir_one,planeCart_dist_sq,sub_self,zero_pow (by decide : (2:ℕ)≠0),zero_add,le_refl]
  · change dist (steklovSquareDir (2:Fin 4) x) (steklovSquareDir (2:Fin 4) y)^2 ≤ (x-y)^2
    simp only [steklov_square_dir_two,planeCart_dist_sq,sub_self,zero_pow (by decide : (2:ℕ)≠0),add_zero,le_refl]
  · change dist (steklovSquareDir (3:Fin 4) x) (steklovSquareDir (3:Fin 4) y)^2 ≤ (x-y)^2
    simp only [steklov_square_dir_three,planeCart_dist_sq,sub_self,zero_pow (by decide : (2:ℕ)≠0),add_zero,le_refl]

theorem steklov_square_radius_bounds (K : DiameterAlignedBody) {c : Plane}
    (hc : c∈interior K.carrier) (i : Fin 4) :
    ∃ m M : ℝ,0<m ∧ ∀ t∈Icc (-1:ℝ) 1,
      m≤steklovRadialRadius K c i t ∧ steklovRadialRadius K c i t≤M :=
  steklov_radius_pos_bounds K.convex K.compact hc (steklovSquareDir i) isCompact_Icc
    ⟨0,by norm_num⟩ (steklov_square_direction_lip i).continuous.continuousOn
    (fun t _=>steklov_squareDir_nonzero i t)

theorem steklov_square_chart_lip (K : DiameterAlignedBody) {c : Plane}
    (hc : c∈interior K.carrier) (i : Fin 4) :
    ∃ C : ℝ≥0,LipschitzOnWith C (steklovRadialChart K c i) (Icc (-1:ℝ) 1) :=
  steklov_chart_lipschitz K.convex K.compact hc (steklovSquareDir i) isCompact_Icc
    ⟨0,by norm_num⟩ (steklov_square_direction_lip i).lipschitzOnWith
    (fun t _=>steklov_squareDir_nonzero i t)

def steklovSquareLong (i : Fin 4) (z : Plane) : ℝ :=
  if i=0 then euclideanX z else if i=1 then -euclideanX z
  else if i=2 then euclideanY z else -euclideanY z

def steklovSquareShort (i : Fin 4) (z : Plane) : ℝ :=
  if i=0 then euclideanY z else if i=1 then euclideanY z else euclideanX z

theorem steklov_squareLong_dir (i : Fin 4) (t r : ℝ) :
    steklovSquareLong i (r • steklovSquareDir i t)=r := by
  rw [show r • steklovSquareDir i t = r • steklovSquareDir i t from rfl]
  fin_cases i
  · change steklovSquareLong 0 (r • steklovSquareDir 0 t)=r
    rw [steklov_square_dir_zero,steklov_scale_cart]
    simp [steklovSquareLong,planeCart_x]
  · change steklovSquareLong 1 (r • steklovSquareDir 1 t)=r
    rw [steklov_square_dir_one,steklov_scale_cart]
    simp [steklovSquareLong,show (1:Fin 4)≠0 by decide,planeCart_x]
  · change steklovSquareLong 2 (r • steklovSquareDir 2 t)=r
    rw [steklov_square_dir_two,steklov_scale_cart]
    simp [steklovSquareLong,show (2:Fin 4)≠0 by decide,show (2:Fin 4)≠1 by decide,planeCart_y]
  · change steklovSquareLong 3 (r • steklovSquareDir 3 t)=r
    rw [steklov_square_dir_three,steklov_scale_cart]
    simp [steklovSquareLong,show (3:Fin 4)≠0 by decide,show (3:Fin 4)≠1 by decide,show (3:Fin 4)≠2 by decide,planeCart_y]

theorem steklov_squareShort_dir (i : Fin 4) (t r : ℝ) :
    steklovSquareShort i (r • steklovSquareDir i t)=r*t := by
  fin_cases i
  · change steklovSquareShort 0 (r • steklovSquareDir 0 t)=r*t
    rw [steklov_square_dir_zero,steklov_scale_cart]
    simp [steklovSquareShort,planeCart_y]
  · change steklovSquareShort 1 (r • steklovSquareDir 1 t)=r*t
    rw [steklov_square_dir_one,steklov_scale_cart]
    simp [steklovSquareShort,show (1:Fin 4)≠0 by decide,planeCart_y]
  · change steklovSquareShort 2 (r • steklovSquareDir 2 t)=r*t
    rw [steklov_square_dir_two,steklov_scale_cart]
    simp [steklovSquareShort,show (2:Fin 4)≠0 by decide,show (2:Fin 4)≠1 by decide,planeCart_x]
  · change steklovSquareShort 3 (r • steklovSquareDir 3 t)=r*t
    rw [steklov_square_dir_three,steklov_scale_cart]
    simp [steklovSquareShort,show (3:Fin 4)≠0 by decide,show (3:Fin 4)≠1 by decide,planeCart_x]

theorem steklov_squareLong_lip (i : Fin 4) : LipschitzWith 1 (steklovSquareLong i) := by
  unfold steklovSquareLong
  split_ifs <;> first | exact euclideanX_lipschitz | exact euclideanY_lipschitz |
    exact euclideanX_lipschitz.neg | exact euclideanY_lipschitz.neg

theorem steklov_squareShort_lip (i : Fin 4) : LipschitzWith 1 (steklovSquareShort i) := by
  unfold steklovSquareShort
  split_ifs <;> first | exact euclideanY_lipschitz | exact euclideanX_lipschitz

#print axioms steklov_square_direction_lip
#print axioms steklov_square_radius_bounds
#print axioms steklov_square_chart_lip
#print axioms steklov_squareLong_dir
#print axioms steklov_squareShort_dir
end SharpSteklov
