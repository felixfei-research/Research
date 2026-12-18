import EndoJordanPlacement
import Mathlib.Analysis.SpecialFunctions.Pow.Real
noncomputable section
namespace EndoJordan
open Set MeasureTheory
open scoped ENNReal Real

def euclidDistance (p q : Plane) : ℝ :=
  Real.sqrt ((p.1-q.1)^2+(p.2-q.2)^2)

def innerDepth (x y w h : ℝ) (p : Plane) : ℝ :=
  min (min (p.1-x) (x+w-p.1)) (min (p.2-y) (y+h-p.2))

def innerTube (U : Set Plane) (ε : ℝ) : Set Plane :=
  {p | p∈U ∧ ∃ q∉U, euclidDistance p q<ε}

theorem abs_first_le_distance (p q : Plane) : |p.1-q.1|≤euclidDistance p q := by
  unfold euclidDistance
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

theorem abs_second_le_distance (p q : Plane) : |p.2-q.2|≤euclidDistance p q := by
  unfold euclidDistance
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

theorem rect_depth_lower (x y w h : ℝ) (p q : Plane)
    (hq : q∉openRect x y w h) :
    innerDepth x y w h p ≤ euclidDistance p q := by
  have hL : innerDepth x y w h p ≤ p.1-x := (min_le_left ..).trans (min_le_left ..)
  have hR : innerDepth x y w h p ≤ x+w-p.1 := (min_le_left ..).trans (min_le_right ..)
  have hB : innerDepth x y w h p ≤ p.2-y := (min_le_right ..).trans (min_le_left ..)
  have hT : innerDepth x y w h p ≤ y+h-p.2 := (min_le_right ..).trans (min_le_right ..)
  simp only [openRect,mem_prod,mem_Ioo,not_and_or,not_lt] at hq
  rcases hq with (l|r)|(b|t)
  · exact hL.trans ((show p.1-x≤p.1-q.1 by linarith).trans ((le_abs_self _).trans (abs_first_le_distance _ _)))
  · exact hR.trans ((show x+w-p.1≤-(p.1-q.1) by linarith).trans ((neg_le_abs _).trans (abs_first_le_distance _ _)))
  · exact hB.trans ((show p.2-y≤p.2-q.2 by linarith).trans ((le_abs_self _).trans (abs_second_le_distance _ _)))
  · exact hT.trans ((show y+h-p.2≤-(p.2-q.2) by linarith).trans ((neg_le_abs _).trans (abs_second_le_distance _ _)))

theorem rect_depth_attained (x y w h : ℝ) (p : Plane)
    (hp : p∈openRect x y w h) :
    ∃ q∉openRect x y w h, euclidDistance p q=innerDepth x y w h p := by
  have hm := hp
  simp only [openRect,mem_prod,mem_Ioo] at hm
  unfold innerDepth
  rcases min_cases (min (p.1-x) (x+w-p.1)) (min (p.2-y) (y+h-p.2)) with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rw [h₁]
    rcases min_cases (p.1-x) (x+w-p.1) with ⟨h₃,h₄⟩|⟨h₃,h₄⟩
    · rw [h₃]
      refine ⟨(x,p.2),by simp [openRect],?_⟩
      simp [euclidDistance,Real.sqrt_sq_eq_abs,abs_of_pos (sub_pos.mpr hm.1.1)]
    · rw [h₃]
      refine ⟨(x+w,p.2),by simp [openRect],?_⟩
      simp [euclidDistance,Real.sqrt_sq_eq_abs,abs_of_neg (sub_neg.mpr hm.1.2)]
  · rw [h₁]
    rcases min_cases (p.2-y) (y+h-p.2) with ⟨h₃,h₄⟩|⟨h₃,h₄⟩
    · rw [h₃]
      refine ⟨(p.1,y),by simp [openRect],?_⟩
      simp [euclidDistance,Real.sqrt_sq_eq_abs,abs_of_pos (sub_pos.mpr hm.2.1)]
    · rw [h₃]
      refine ⟨(p.1,y+h),by simp [openRect],?_⟩
      simp [euclidDistance,Real.sqrt_sq_eq_abs,abs_of_neg (sub_neg.mpr hm.2.2)]

theorem open_rect_inner_tube_eq (x y w h ε : ℝ) :
    innerTube (openRect x y w h) ε =
      {p | p∈openRect x y w h ∧ innerDepth x y w h p<ε} := by
  ext p
  constructor
  · rintro ⟨hp,q,hq,hε⟩
    exact ⟨hp,(rect_depth_lower x y w h p q hq).trans_lt hε⟩
  · rintro ⟨hp,H⟩
    obtain ⟨q,hq,e⟩ := rect_depth_attained x y w h p hp
    exact ⟨hp,q,hq,e ▸ H⟩

theorem rectangular_core_eq (x y w h ε : ℝ) (hε : 0<ε) :
    openRect x y w h \ innerTube (openRect x y w h) ε =
    Icc (x+ε) (x+w-ε) ×ˢ Icc (y+ε) (y+h-ε) := by
  rw [open_rect_inner_tube_eq]
  ext p
  simp only [openRect,mem_diff,mem_setOf_eq,mem_prod,mem_Ioo,mem_Icc,innerDepth,le_min_iff]
  constructor
  · rintro ⟨hp,hp'⟩
    have hc := le_of_not_gt fun he => hp' ⟨hp,he⟩
    simp only [le_min_iff] at hc
    exact ⟨⟨by linarith [hc.1.1],by linarith [hc.1.2]⟩,
      ⟨by linarith [hc.2.1],by linarith [hc.2.2]⟩⟩
  · rintro ⟨⟨ha,hb⟩,⟨hc,hd⟩⟩
    refine ⟨⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩,?_⟩
    have H : ε ≤ min (min (p.1-x) (x+w-p.1)) (min (p.2-y) (y+h-p.2)) :=
      le_min (le_min (by linarith) (by linarith)) (le_min (by linarith) (by linarith))
    exact fun h => (not_lt_of_ge H) h.2

theorem exact_rectangle_core_area (x y w h ε : ℝ) (hε : 0<ε) :
    volume (openRect x y w h \ innerTube (openRect x y w h) ε) =
      ENNReal.ofReal (w-2*ε) * ENNReal.ofReal (h-2*ε) := by
  rw [rectangular_core_eq x y w h ε hε,Measure.volume_eq_prod,Measure.prod_prod,
    Real.volume_Icc,Real.volume_Icc]
  congr 2 <;> ring

#print axioms exact_rectangle_core_area
end EndoJordan
