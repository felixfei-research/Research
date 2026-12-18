import EndoLeftDoorArc
noncomputable section
namespace EndoJordan
open Set
set_option maxHeartbeats 1200000

theorem leftDoorArc_range {w h c d : ℝ} (hw : 0<w) (hc : 0<c) (hd : c<d) (hh : d<h) :
    leftDoorArc w h c d '' Icc 0 5 = doorTrace w h c d := by
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    have hn : ⌊t⌋₊≤5 := by simpa using Nat.floor_mono ht.2
    have ht₀ : (⌊t⌋₊:ℝ)≤t := Nat.floor_le ht.1
    have ht₁ := Nat.lt_floor_add_one t
    have Hh : 0<h := by linarith
    have h5 : t≤5 := ht.2
    interval_cases hn' : ⌊t⌋₊
    all_goals norm_num [hn'] at ht₀ ht₁
    · refine Or.inl (Or.inl (Or.inl (Or.inl ?_)))
      simp only [leftDoorArc,gluedRay,hn',leftDoorPiece,mem_prod,mem_singleton_iff,mem_Icc,true_and]
      constructor <;> nlinarith [mul_pos hc (sub_pos.mpr ht₁),mul_nonneg hc.le ht₀]
    · refine Or.inl (Or.inl (Or.inl (Or.inr ?_)))
      simp only [leftDoorArc,gluedRay,hn',leftDoorPiece,mem_prod,mem_singleton_iff,mem_Icc,and_true]
      constructor <;> nlinarith [mul_nonneg hw.le (sub_nonneg.mpr ht₀),mul_pos hw (sub_pos.mpr ht₁)]
    · refine Or.inl (Or.inl (Or.inr ?_))
      simp only [leftDoorArc,gluedRay,hn',leftDoorPiece,mem_prod,mem_singleton_iff,mem_Icc,true_and]
      constructor <;> nlinarith [mul_nonneg Hh.le (sub_nonneg.mpr ht₀),mul_pos Hh (sub_pos.mpr ht₁)]
    · refine Or.inl (Or.inr ?_)
      simp only [leftDoorArc,gluedRay,hn',leftDoorPiece,mem_prod,mem_singleton_iff,mem_Icc,and_true]
      constructor <;> nlinarith [mul_nonneg hw.le (sub_nonneg.mpr ht₀),mul_pos hw (sub_pos.mpr ht₁)]
    · refine Or.inr ?_
      simp only [leftDoorArc,gluedRay,hn',leftDoorPiece,mem_prod,mem_singleton_iff,mem_Icc,true_and]
      constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hh.le) (sub_nonneg.mpr ht₀),
        mul_pos (sub_pos.mpr hh) (sub_pos.mpr ht₁)]
    · exact Or.inr (by simp [leftDoorArc,gluedRay,hn',leftDoorPiece,hh.le])
  · intro hz
    have Hh : 0<h := by linarith
    have H (n : ℕ) (t : ℝ) (ht : t∈timeCell n) :
        leftDoorArc w h c d t = leftDoorPiece w h c d n t :=
      gluedRay_eq _ (leftDoorPiece_endpoints _ _ _ _) n ht
    rcases hz with (((⟨hx,hy⟩|⟨hx,hy⟩)|⟨hx,hy⟩)|⟨hx,hy⟩)|⟨hx,hy⟩
    · let t := 1-z.2/c
      have ht : t∈timeCell 0 := by
        simp only [timeCell,Nat.cast_zero,zero_add]
        exact ⟨by dsimp [t]; rw [sub_nonneg,div_le_iff₀ hc]; linarith [hy.2],
          by dsimp [t]; linarith [div_nonneg hy.1 hc.le]⟩
      refine ⟨t,⟨by simpa using ht.1,by have K := ht.2; norm_num [timeCell] at K; linarith⟩,?_⟩
      rw [H 0 t ht]
      apply Prod.ext
      · exact hx.symm
      · dsimp [leftDoorPiece,t]
        field_simp <;> ring
    · let t := 1+z.1/w
      have ht : t∈timeCell 1 := by
        simp only [timeCell,Nat.cast_one]
        exact ⟨by dsimp [t]; linarith [div_nonneg hx.1 hw.le],by
          dsimp [t]; have K := (div_le_iff₀ hw).mpr (show z.1≤1*w by simpa using hx.2); linarith⟩
      refine ⟨t,⟨by have K := ht.1; norm_num [timeCell] at K; linarith,by have K := ht.2; norm_num [timeCell] at K; linarith⟩,?_⟩
      rw [H 1 t ht]
      apply Prod.ext
      · dsimp [leftDoorPiece,t]; field_simp <;> ring
      · exact hy.symm
    · let t := 2+z.2/h
      have ht : t∈timeCell 2 := by
        norm_num [timeCell]
        exact ⟨by dsimp [t]; linarith [div_nonneg hy.1 Hh.le],by
          dsimp [t]; have K := (div_le_iff₀ Hh).mpr (show z.2≤1*h by simpa using hy.2); linarith⟩
      refine ⟨t,⟨by have K := ht.1; norm_num [timeCell] at K; linarith,by have K := ht.2; norm_num [timeCell] at K; linarith⟩,?_⟩
      rw [H 2 t ht]
      apply Prod.ext
      · exact hx.symm
      · dsimp [leftDoorPiece,t]; field_simp <;> ring
    · let t := 4-z.1/w
      have ht : t∈timeCell 3 := by
        norm_num [timeCell]
        exact ⟨by dsimp [t]; have K := (div_le_iff₀ hw).mpr (show z.1≤1*w by simpa using hx.2); linarith,
          by dsimp [t]; linarith [div_nonneg hx.1 hw.le]⟩
      refine ⟨t,⟨by have K := ht.1; norm_num [timeCell] at K; linarith,by have K := ht.2; norm_num [timeCell] at K; linarith⟩,?_⟩
      rw [H 3 t ht]
      apply Prod.ext
      · dsimp [leftDoorPiece,t]; field_simp <;> ring
      · exact hy.symm
    · let t := 4+(h-z.2)/(h-d)
      have Hd : 0<h-d := sub_pos.mpr hh
      have ht : t∈timeCell 4 := by
        norm_num [timeCell]
        exact ⟨by dsimp [t]; linarith [div_nonneg (sub_nonneg.mpr hy.2) Hd.le],
          by dsimp [t]; have K := (div_le_iff₀ Hd).mpr (show h-z.2≤1*(h-d) by linarith [hy.1]); linarith⟩
      refine ⟨t,⟨by have K := ht.1; norm_num [timeCell] at K; linarith,by have K := ht.2; norm_num [timeCell] at K; linarith⟩,?_⟩
      rw [H 4 t ht]
      apply Prod.ext
      · exact hx.symm
      · dsimp [leftDoorPiece,t]; field_simp <;> ring

theorem doorTrace_frontier {w h c d : ℝ} (hw : 0<w) (hc : 0≤c)
    (hd : c≤d) (hh : d≤h) :
    doorTrace w h c d = frontier (rect 0 0 w h) \ ({0} ×ˢ Ioo c d) := by
  have hcl : IsClosed (rect 0 0 w h) := isClosed_Icc.prod isClosed_Icc
  rw [frontier,hcl.closure_eq]
  ext z
  rcases z with ⟨x,y⟩
  simp only [doorTrace,rect,zero_add,interior_prod_eq,interior_Icc,mem_diff,mem_prod,
    mem_Icc,mem_Ioo,mem_singleton_iff,mem_union,Prod.fst,Prod.snd]
  constructor
  · rintro ((((a|b)|c')|d')|e)
    · rcases a with ⟨rfl,ha,hb⟩
      refine ⟨⟨⟨⟨le_rfl,hw.le⟩,ha,by linarith⟩,?_⟩,?_⟩
      · rintro ⟨k,_⟩; exact (lt_irrefl _) k.1
      · rintro ⟨_,k,_⟩; exact (not_lt_of_ge hb) k
    · rcases b with ⟨hab,rfl⟩
      refine ⟨⟨⟨hab,le_rfl,by linarith⟩,?_⟩,?_⟩
      · rintro ⟨_,k⟩; exact (lt_irrefl _) k.1
      · rintro ⟨_,k,_⟩; linarith
    · rcases c' with ⟨rfl,hab⟩
      refine ⟨⟨⟨⟨hw.le,le_rfl⟩,hab⟩,?_⟩,?_⟩
      · rintro ⟨k,_⟩; exact (lt_irrefl _) k.2
      · rintro ⟨k,_,_⟩; linarith
    · rcases d' with ⟨hab,rfl⟩
      refine ⟨⟨⟨hab,by linarith,le_rfl⟩,?_⟩,?_⟩
      · rintro ⟨_,k⟩; exact (lt_irrefl _) k.2
      · rintro ⟨_,_,k⟩; exact (not_lt_of_ge hh) k
    · rcases e with ⟨rfl,ha,hb⟩
      refine ⟨⟨⟨⟨le_rfl,hw.le⟩,by linarith,hb⟩,?_⟩,?_⟩
      · rintro ⟨k,_⟩; exact (lt_irrefl _) k.1
      · rintro ⟨_,_,k⟩; exact (not_lt_of_ge ha) k
  · rintro ⟨⟨⟨⟨hx₀,hx₁⟩,⟨hy₀,hy₁⟩⟩,hn⟩,hd'⟩
    by_cases hx : x=0
    · by_cases hy : y≤c
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hx,hy₀,hy⟩)))
      · exact Or.inr ⟨hx,le_of_not_gt fun H => hd' ⟨hx,lt_of_not_ge hy,H⟩,hy₁⟩
    · by_cases hx' : x=w
      · exact Or.inl (Or.inl (Or.inr ⟨hx',hy₀,hy₁⟩))
      · by_cases hy : y=0
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨hx₀,hx₁⟩,hy⟩)))
        · have ey : y=h := by
            by_contra e
            exact hn ⟨⟨lt_of_le_of_ne hx₀ (Ne.symm hx),lt_of_le_of_ne hx₁ hx'⟩,
              ⟨lt_of_le_of_ne hy₀ (Ne.symm hy),lt_of_le_of_ne hy₁ e⟩⟩
          exact Or.inl (Or.inr ⟨⟨hx₀,hx₁⟩,ey⟩)

#print axioms leftDoorArc_range
end EndoJordan
