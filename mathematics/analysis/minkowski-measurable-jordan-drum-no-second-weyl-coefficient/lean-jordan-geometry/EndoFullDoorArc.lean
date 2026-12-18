import EndoLeftDoorRange
noncomputable section
namespace EndoJordan
open Set
open scoped Topology
def fullDoorArc (w h : ℝ) := leftDoorArc w h (h/3) (2*h/3)
def fullDoorTrace (w h : ℝ) : Set Plane :=
    (Icc 0 w ×ˢ {0}) ∪ ({w} ×ˢ Icc 0 h) ∪ (Icc 0 w ×ˢ {h})

theorem fullDoorArc_continuous (w h : ℝ) : ContinuousOn (fullDoorArc w h) (Icc 1 4) :=
  (leftDoorArc_continuous w h (h/3) (2*h/3)).mono (Icc_subset_Icc (by norm_num) (by norm_num))
theorem fullDoorArc_inj {w h : ℝ} (hw : 0<w) (hh : 0<h) : InjOn (fullDoorArc w h) (Icc 1 4) :=
  (leftDoorArc_inj hw (by linarith : 0<h/3) (by linarith : h/3<2*h/3)
    (by linarith : 2*h/3<h)).mono (Icc_subset_Icc (by norm_num) (by norm_num))
theorem fullDoor_endpoint_zero (w h : ℝ) : fullDoorArc w h 1=(0,0) := by
  have H : (1:ℝ)∈timeCell 1 := by norm_num [timeCell]
  unfold fullDoorArc leftDoorArc
  rw [gluedRay_eq _ (leftDoorPiece_endpoints _ _ _ _) 1 H]
  norm_num [leftDoorPiece]
theorem fullDoor_endpoint_one (w h : ℝ) : fullDoorArc w h 4=(0,h) := by
  have H : (4:ℝ)∈timeCell 3 := by norm_num [timeCell]
  unfold fullDoorArc leftDoorArc
  rw [gluedRay_eq _ (leftDoorPiece_endpoints _ _ _ _) 3 H]
  norm_num [leftDoorPiece]

theorem fullDoorArc_range {w h : ℝ} (hw : 0<w) (hh : 0<h) :
    fullDoorArc w h '' Icc 1 4=fullDoorTrace w h := by
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    have hn : ⌊t⌋₊≤4 := by simpa using Nat.floor_mono ht.2
    have hmin : 1≤⌊t⌋₊ := by simpa using Nat.floor_mono ht.1
    have ht₀ : (⌊t⌋₊:ℝ)≤t := Nat.floor_le (by linarith [ht.1])
    have ht₁ := Nat.lt_floor_add_one t
    have ht' : t≤4 := ht.2
    interval_cases hn' : ⌊t⌋₊
    all_goals norm_num [hn'] at ht₀ ht₁
    · refine Or.inl (Or.inl ?_)
      simp only [fullDoorArc,leftDoorArc,gluedRay,hn',leftDoorPiece,mem_prod,mem_singleton_iff,and_true,mem_Icc]
      exact ⟨mul_nonneg hw.le (sub_nonneg.mpr ht₀),
        by nlinarith [mul_pos hw (sub_pos.mpr ht₁)]⟩
    · refine Or.inl (Or.inr ?_)
      simp only [fullDoorArc,leftDoorArc,gluedRay,hn',leftDoorPiece,mem_prod,mem_singleton_iff,true_and,mem_Icc]
      exact ⟨mul_nonneg hh.le (sub_nonneg.mpr ht₀),
        by nlinarith [mul_pos hh (sub_pos.mpr ht₁)]⟩
    · refine Or.inr ?_
      simp only [fullDoorArc,leftDoorArc,gluedRay,hn',leftDoorPiece,mem_prod,mem_singleton_iff,and_true,mem_Icc]
      exact ⟨mul_nonneg hw.le (sub_nonneg.mpr ht₁.le),
        by nlinarith [mul_nonneg hw.le (sub_nonneg.mpr ht₀)]⟩
    · have e : t=4 := le_antisymm ht' ht₀
      subst t
      exact Or.inr (by rw [fullDoor_endpoint_one]; exact ⟨⟨le_rfl,hw.le⟩,rfl⟩)
  · rintro ((⟨hx,hy⟩|⟨hx,hy⟩)|⟨hx,hy⟩)
    · let t := 1+z.1/w
      have ht : t∈timeCell 1 := by
        norm_num [timeCell]
        dsimp [t]
        have K := (div_le_iff₀ hw).mpr (show z.1≤1*w by simpa using hx.2)
        exact ⟨by linarith [div_nonneg hx.1 hw.le],by linarith⟩
      have a := ht.1
      have b := ht.2
      norm_num [timeCell] at a b
      refine ⟨t,⟨a,by linarith⟩,?_⟩
      unfold fullDoorArc leftDoorArc
      rw [gluedRay_eq _ (leftDoorPiece_endpoints _ _ _ _) 1 ht]
      apply Prod.ext
      · dsimp [leftDoorPiece,t]; field_simp <;> ring
      · exact hy.symm
    · let t := 2+z.2/h
      have ht : t∈timeCell 2 := by
        norm_num [timeCell]
        dsimp [t]
        have K := (div_le_iff₀ hh).mpr (show z.2≤1*h by simpa using hy.2)
        exact ⟨by linarith [div_nonneg hy.1 hh.le],by linarith⟩
      have a := ht.1
      have b := ht.2
      norm_num [timeCell] at a b
      refine ⟨t,⟨by linarith,by linarith⟩,?_⟩
      unfold fullDoorArc leftDoorArc
      rw [gluedRay_eq _ (leftDoorPiece_endpoints _ _ _ _) 2 ht]
      apply Prod.ext
      · exact hx.symm
      · dsimp [leftDoorPiece,t]; field_simp <;> ring
    · let t := 4-z.1/w
      have ht : t∈timeCell 3 := by
        norm_num [timeCell]
        dsimp [t]
        have K := (div_le_iff₀ hw).mpr (show z.1≤1*w by simpa using hx.2)
        exact ⟨by linarith,by linarith [div_nonneg hx.1 hw.le]⟩
      have a := ht.1
      have b := ht.2
      norm_num [timeCell] at a b
      refine ⟨t,⟨by linarith,b⟩,?_⟩
      unfold fullDoorArc leftDoorArc
      rw [gluedRay_eq _ (leftDoorPiece_endpoints _ _ _ _) 3 ht]
      apply Prod.ext
      · dsimp [leftDoorPiece,t]; field_simp <;> ring
      · exact hy.symm

#print axioms fullDoorArc_range
end EndoJordan
