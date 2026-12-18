import EndoOpenTileUpper
noncomputable section
namespace EndoJordan
open Set MeasureTheory
open scoped ENNReal

def expandRect (x y w h ε : ℝ) : Set Plane :=
  Icc (x-ε) (x+w+ε) ×ˢ Icc (y-ε) (y+h+ε)
def shrinkRect (x y w h ε : ℝ) : Set Plane :=
  Ioo (x+ε) (x+w-ε) ×ˢ Ioo (y+ε) (y+h-ε)
def symmetricBoxCollar (x y w h ε : ℝ) : Set Plane :=
  expandRect x y w h ε \ shrinkRect x y w h ε

theorem metric_near_rect_outside_bbox {x y w h ε : ℝ} {p q : Plane}
    (hp : p∉openRect x y w h) (hq : q∈rect x y w h) (he : euclidDistance p q < ε) :
    p∈symmetricBoxCollar x y w h ε := by
  have Hx := abs_lt.mp ((abs_first_le_distance p q).trans_lt he)
  have Hy := abs_lt.mp ((abs_second_le_distance p q).trans_lt he)
  change (x≤q.1 ∧ q.1≤x+w) ∧ (y≤q.2 ∧ q.2≤y+h) at hq
  change ((x-ε≤p.1 ∧ p.1≤x+w+ε) ∧ (y-ε≤p.2 ∧ p.2≤y+h+ε)) ∧
    ¬ ((x+ε<p.1 ∧ p.1<x+w-ε) ∧ (y+ε<p.2 ∧ p.2<y+h-ε))
  have hP : 0<ε := (Real.sqrt_nonneg _).trans_lt he
  refine ⟨⟨⟨by linarith [Hx.1,hq.1.1],by linarith [Hx.2,hq.1.2]⟩,
      ⟨by linarith [Hy.1,hq.2.1],by linarith [Hy.2,hq.2.2]⟩⟩,?_⟩
  rintro ⟨⟨a,b⟩,⟨c,d⟩⟩
  exact hp ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem metric_inside_rect_near_outside {x y w h ε : ℝ} {p q : Plane}
    (hp : p∈rect x y w h) (hq : q∉openRect x y w h) (he : euclidDistance p q < ε) :
    p∈symmetricBoxCollar x y w h ε := by
  have Hx := abs_lt.mp ((abs_first_le_distance p q).trans_lt he)
  have Hy := abs_lt.mp ((abs_second_le_distance p q).trans_lt he)
  change (x≤p.1 ∧ p.1≤x+w) ∧ (y≤p.2 ∧ p.2≤y+h) at hp
  change ((x-ε≤p.1 ∧ p.1≤x+w+ε) ∧ (y-ε≤p.2 ∧ p.2≤y+h+ε)) ∧
    ¬ ((x+ε<p.1 ∧ p.1<x+w-ε) ∧ (y+ε<p.2 ∧ p.2<y+h-ε))
  have hP : 0<ε := (Real.sqrt_nonneg _).trans_lt he
  refine ⟨⟨⟨by linarith [hp.1.1],by linarith [hp.1.2]⟩,
      ⟨by linarith [hp.2.1],by linarith [hp.2.2]⟩⟩,?_⟩
  rintro ⟨⟨a,b⟩,⟨c,d⟩⟩
  exact hq ⟨⟨by linarith [Hx.2],by linarith [Hx.1]⟩,
    ⟨by linarith [Hy.2],by linarith [Hy.1]⟩⟩

theorem boxCollar_bound (x y w h : ℝ) (hw : 0≤w) (hh : 0≤h) {ε : ℝ} (he : 0≤ε) :
    volume (symmetricBoxCollar x y w h ε) ≤ ENNReal.ofReal (4*ε*(w+h)+4*ε^2) := by
  let U := expandRect x y w h ε
  let V := shrinkRect x y w h ε
  have hU : volume U = ENNReal.ofReal (w+2*ε) * ENNReal.ofReal (h+2*ε) := by
    simp only [U,expandRect,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc]
    congr 2 <;> ring
  have hV : volume V = ENNReal.ofReal (w-2*ε) * ENNReal.ofReal (h-2*ε) := by
    simp only [V,shrinkRect,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioo]
    congr 2 <;> ring
  have hVm : MeasurableSet V := (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  have hsub : V⊆U := by
    rintro z ⟨⟨a,b⟩,⟨c,d⟩⟩
    change ((x-ε≤z.1 ∧ z.1≤x+w+ε) ∧ (y-ε≤z.2 ∧ z.2≤y+h+ε))
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  have hfin : volume U ≠ ⊤ := by
    rw [hU]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hfinV : volume V ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono hsub)
  have hfinDiff : volume (U \ V) ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono diff_subset)
  have H := tsub_add_cancel_of_le (measure_mono (μ:=volume) hsub)
  rw [← measure_diff hsub hVm.nullMeasurableSet hfinV] at H
  apply_fun ENNReal.toReal at H
  rw [ENNReal.toReal_add hfinDiff hfinV,hU,hV] at H
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal'] at H
  rw [max_eq_left (by positivity : 0≤w+2*ε),max_eq_left (by positivity : 0≤h+2*ε)] at H
  apply (ENNReal.toReal_le_toReal hfinDiff ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal (by positivity)]
  by_cases hw' : 2*ε≤w
  · by_cases hh' : 2*ε≤h
    · rw [max_eq_left (sub_nonneg.mpr hw'),max_eq_left (sub_nonneg.mpr hh')] at H
      nlinarith [sq_nonneg ε]
    · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge hh')),mul_zero] at H
      nlinarith [mul_nonneg hw (show 0≤2*ε-h by linarith),mul_nonneg hh he]
  · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge hw')),zero_mul] at H
    nlinarith [mul_nonneg hh (show 0≤2*ε-w by linarith),mul_nonneg hw he]

#print axioms boxCollar_bound
end EndoJordan
