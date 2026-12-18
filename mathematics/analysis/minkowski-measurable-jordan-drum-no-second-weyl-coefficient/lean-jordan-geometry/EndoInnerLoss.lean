import EndoTubeRectangle
noncomputable section
namespace EndoJordan
open Set MeasureTheory
open scoped ENNReal

def faceProjections (x y w h : ℝ) (p : Plane) : Set Plane :=
   {(x,p.2),(x+w,p.2),(p.1,y),(p.1,y+h)}

theorem rect_face_attained (x y w h : ℝ) (p : Plane)
    (hp : p∈openRect x y w h) :
    ∃ q∈faceProjections x y w h p, q∉openRect x y w h ∧
      euclidDistance p q=innerDepth x y w h p := by
  have hm := hp
  simp only [openRect,mem_prod,mem_Ioo] at hm
  unfold innerDepth
  rcases min_cases (min (p.1-x) (x+w-p.1)) (min (p.2-y) (y+h-p.2)) with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rw [h₁]
    rcases min_cases (p.1-x) (x+w-p.1) with ⟨h₃,h₄⟩|⟨h₃,h₄⟩
    · rw [h₃]
      refine ⟨(x,p.2),by simp [faceProjections],by simp [openRect],?_⟩
      simp [euclidDistance,Real.sqrt_sq_eq_abs,abs_of_pos (sub_pos.mpr hm.1.1)]
    · rw [h₃]
      refine ⟨(x+w,p.2),by simp [faceProjections],by simp [openRect],?_⟩
      simp [euclidDistance,Real.sqrt_sq_eq_abs,abs_of_neg (sub_neg.mpr hm.1.2)]
  · rw [h₁]
    rcases min_cases (p.2-y) (y+h-p.2) with ⟨h₃,h₄⟩|⟨h₃,h₄⟩
    · rw [h₃]
      refine ⟨(p.1,y),by simp [faceProjections],by simp [openRect],?_⟩
      simp [euclidDistance,Real.sqrt_sq_eq_abs,abs_of_pos (sub_pos.mpr hm.2.1)]
    · rw [h₃]
      refine ⟨(p.1,y+h),by simp [faceProjections],by simp [openRect],?_⟩
      simp [euclidDistance,Real.sqrt_sq_eq_abs,abs_of_neg (sub_neg.mpr hm.2.2)]

def inwardWindowStrips (x y w h ε : ℝ) (L R B T : Set ℝ) : Set Plane :=
    (Icc x (x+ε) ×ˢ L) ∪ (Icc (x+w-ε) (x+w) ×ˢ R) ∪
    (B ×ˢ Icc y (y+ε)) ∪ (T ×ˢ Icc (y+h-ε) (y+h))

theorem lost_room_tube_subset_window_strips (x y w h ε : ℝ) (Ω : Set Plane)
    (hO : openRect x y w h ⊆ Ω) (L R B T : Set ℝ)
    (hL : ∀ t∈Ioo y (y+h), (x,t)∈Ω → t∈L)
    (hR : ∀ t∈Ioo y (y+h), (x+w,t)∈Ω → t∈R)
    (hB : ∀ t∈Ioo x (x+w), (t,y)∈Ω → t∈B)
    (hT : ∀ t∈Ioo x (x+w), (t,y+h)∈Ω → t∈T) :
    innerTube (openRect x y w h) ε \ innerTube Ω ε ⊆
      inwardWindowStrips x y w h ε L R B T := by
  intro p hp
  rw [open_rect_inner_tube_eq] at hp
  have hP := hp.1.1
  have he := hp.1.2
  have hQ := hp.2
  obtain ⟨q,hproj,hq,e⟩ := rect_face_attained x y w h p hP
  have hqO : q∈Ω := by by_contra H; exact hQ ⟨hO hP,q,H,e.trans_lt he⟩
  have hY := abs_second_le_distance p q
  have hX := abs_first_le_distance p q
  rw [e] at hY hX
  simp only [openRect,mem_prod,mem_Ioo] at hP
  simp only [faceProjections,mem_insert_iff,mem_singleton_iff] at hproj
  rcases hproj with rfl|rfl|rfl|rfl
  · exact Or.inl (Or.inl (Or.inl (show p∈Icc x (x+ε) ×ˢ L from
      ⟨⟨hP.1.1.le,by
        have H := (le_abs_self (p.1-x)).trans hX
        linarith⟩,hL p.2 hP.2 hqO⟩)))
  · exact Or.inl (Or.inl (Or.inr (show p∈Icc (x+w-ε) (x+w) ×ˢ R from
      ⟨⟨by have H := (neg_le_abs (p.1-(x+w))).trans hX; linarith, hP.1.2.le⟩,
        hR p.2 hP.2 hqO⟩)))
  · exact Or.inl (Or.inr (show p∈B ×ˢ Icc y (y+ε) from
      ⟨hB p.1 hP.1 hqO,⟨hP.2.1.le,by
        have H := (le_abs_self (p.2-y)).trans hY
        linarith⟩⟩))
  · exact Or.inr (show p∈T ×ˢ Icc (y+h-ε) (y+h) from
      ⟨hT p.1 hP.1 hqO,⟨by have H := (neg_le_abs (p.2-(y+h))).trans hY; linarith,hP.2.2.le⟩⟩)

theorem inward_strips_area_bound (x y w h ε : ℝ) (L R B T : Set ℝ)
    (hLm : MeasurableSet L) (hRm : MeasurableSet R) (hBm : MeasurableSet B) (hTm : MeasurableSet T) :
    volume (inwardWindowStrips x y w h ε L R B T) ≤ ENNReal.ofReal ε *
      (volume L + volume R + volume B + volume T) := by
  unfold inwardWindowStrips
  calc
    _ ≤ volume (Icc x (x+ε) ×ˢ L) + volume (Icc (x+w-ε) (x+w) ×ˢ R) +
          volume (B ×ˢ Icc y (y+ε)) + volume (T ×ˢ Icc (y+h-ε) (y+h)) :=
      (measure_union_le _ _).trans (add_le_add_right
        ((measure_union_le _ _).trans (add_le_add_right (measure_union_le _ _) _)) _)
    _ = _ := by
      simp only [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
      rw [show x+ε-x=ε by ring,show x+w-(x+w-ε)=ε by ring,
        show y+ε-y=ε by ring,show y+h-(y+h-ε)=ε by ring]
      ring

#print axioms lost_room_tube_subset_window_strips
#print axioms inward_strips_area_bound
end EndoJordan
