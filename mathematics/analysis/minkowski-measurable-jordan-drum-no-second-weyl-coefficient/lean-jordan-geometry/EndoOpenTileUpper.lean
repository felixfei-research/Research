import EndoPhysicalSprayTube
import EndoJordanLocalBoundary
noncomputable section
namespace EndoJordan
open Set MeasureTheory Filter
open scoped Topology ENNReal

theorem innerTube_mono_inside {U V : Set Plane} (h : U⊆V) (ε : ℝ) :
    U ∩ innerTube V ε ⊆ innerTube U ε := by
  rintro x ⟨hx,_,y,hy,hd⟩
  exact ⟨hx,y,fun H => hy (h H),hd⟩

theorem innerTube_rectangle_bound (x y w h : ℝ) (hw : 0≤w) (hh : 0≤h)
    {ε : ℝ} (he : 0<ε) :
    volume (innerTube (openRect x y w h) ε) ≤ ENNReal.ofReal ((2*ε)*(w+h)) := by
  apply (ENNReal.toReal_le_toReal (rect_tube_finite _ _ _ _ _) ENNReal.ofReal_ne_top).mp
  rw [real_rect_tube_area _ _ _ _ _ hw hh he,ENNReal.toReal_ofReal (by positivity)]
  by_cases hw' : 2*ε≤w
  · by_cases hh' : 2*ε≤h
    · rw [max_eq_left (sub_nonneg.mpr hw'),max_eq_left (sub_nonneg.mpr hh')]
      nlinarith [sq_nonneg ε]
    · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge hh')),mul_zero]
      nlinarith [mul_nonneg hw (show 0≤2*ε-h by linarith),mul_nonneg hh he.le]
  · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge hw')),zero_mul]
    nlinarith [mul_nonneg hh (show 0≤2*ε-w by linarith),mul_nonneg hw he.le]

theorem closed_rect_boundary_null (x y w h : ℝ) :
    volume (rect x y w h \ interior (rect x y w h)) = 0 := by
  have H : rect x y w h \ interior (rect x y w h) ⊆
      ({x}×ˢ univ) ∪ ({x+w}×ˢ univ) ∪ (univ ×ˢ {y}) ∪ (univ ×ˢ {y+h}) := by
    intro p
    simp only [rect,interior_prod_eq,interior_Icc,mem_diff,mem_prod,mem_Icc,mem_Ioo,
      mem_union,mem_singleton_iff,mem_univ,and_true,true_and]
    rintro ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,H⟩
    by_cases h₁ : p.1=x
    · exact Or.inl (Or.inl (Or.inl h₁))
    by_cases h₂ : p.1=x+w
    · exact Or.inl (Or.inl (Or.inr h₂))
    by_cases h₃ : p.2=y
    · exact Or.inl (Or.inr h₃)
    right
    by_contra h₄
    exact H ⟨⟨lt_of_le_of_ne a (Ne.symm h₁),lt_of_le_of_ne b h₂⟩,
      ⟨lt_of_le_of_ne c (Ne.symm h₃),lt_of_le_of_ne d h₄⟩⟩
  apply measure_mono_null H
  apply measure_union_null (measure_union_null (measure_union_null ?_ ?_) ?_) ?_
  all_goals simp [Measure.volume_eq_prod,Measure.prod_prod]

theorem closed_rect_inner_eq (x y w h : ℝ) : interior (rect x y w h)=openRect x y w h := by
  simp only [rect,openRect,interior_prod_eq,interior_Icc]

/-- The missing closed sides contribute no area even when a window is open in the joined body. -/
theorem tube_cover_by_open_tiles {ι : Type*} [Countable ι] (p : Plane)
    (x y w h : ι → ℝ) {U : Set Plane} (hbody : U ⊆ {p}∪ ⋃ i,rect (x i) (y i) (w i) (h i))
    (htile : ∀ i, openRect (x i) (y i) (w i) (h i)⊆U) (ε : ℝ) :
    volume (innerTube U ε) ≤ volume (⋃ i, innerTube (openRect (x i) (y i) (w i) (h i)) ε) := by
  let E : Set Plane := {p}∪ ⋃ i, rect (x i) (y i) (w i) (h i) \ interior (rect (x i) (y i) (w i) (h i))
  let T := ⋃ i, innerTube (openRect (x i) (y i) (w i) (h i)) ε
  have he : volume E = 0 := by
    apply measure_union_null (measure_singleton _)
    exact measure_iUnion_null fun i => closed_rect_boundary_null _ _ _ _
  have H : innerTube U ε ⊆ T ∪ E := by
    intro z hz
    rcases hbody hz.1 with hp|hz'
    · exact Or.inr (Or.inl hp)
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hz'
      by_cases h : z∈interior (rect (x i) (y i) (w i) (h i))
      · left
        apply mem_iUnion.mpr
        refine ⟨i,innerTube_mono_inside (htile i) ε ⟨?_,hz⟩⟩
        simpa only [closed_rect_inner_eq] using h
      · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨i,⟨hi,h⟩⟩))
  calc
    _ ≤ volume (T∪E) := measure_mono H
    _ ≤ volume T + volume E := measure_union_le _ _
    _ = volume T := by rw [he,add_zero]

#print axioms tube_cover_by_open_tiles
end EndoJordan
