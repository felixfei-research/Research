import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic

open Set
namespace SylvesterTriangle
abbrev P2 := ℝ × ℝ
private theorem pAddF (p q : P2) : (p+q).1 = p.1+q.1 := rfl
private theorem pAddS (p q : P2) : (p+q).2 = p.2+q.2 := rfl

theorem line_glue {L R : Set P2} (s b z : ℝ)
    (hL : Convex ℝ L) (hR : Convex ℝ R)
    (hLl : ∀ p ∈ L, p.1 - s*p.2 ≤ b) (hRr : ∀ p ∈ R, b ≤ p.1-s*p.2)
    (hLh : ∀ p ∈ L, p.2 ∈ Icc 0 z) (hRh : ∀ p ∈ R, p.2 ∈ Icc 0 z)
    (hGlue : ∀ y ∈ Icc 0 z, (b+s*y,y) ∈ L ∩ R) :
    Convex ℝ (L ∪ R) := by
  have cross (p q : P2) (hp : p ∈ L) (hq : q ∈ R) :
      segment ℝ p q ⊆ L ∪ R := by
    let l := p.1-s*p.2
    let r := q.1-s*q.2
    have hl : l ≤ b := hLl p hp
    have hr : b ≤ r := hRr q hq
    by_cases heq : l = r
    · have e : r = b := le_antisymm (heq ▸ hl) hr
      have hqr : q = (b+s*q.2,q.2) := Prod.ext (by dsimp [r] at e; linarith) rfl
      have hqL : q ∈ L := by rw [hqr]; exact (hGlue q.2 (hRh q hq)).1
      exact fun x hx => Or.inl (hL.segment_subset hp hqL hx)
    · have D : 0 < r-l := sub_pos.mpr (lt_of_le_of_ne (hl.trans hr) heq)
      let u₀ := (b-l)/(r-l)
      have hu₀ : u₀ ∈ Icc (0:ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.mpr hl) D.le, (div_le_one D).mpr (by linarith)⟩
      let c := AffineMap.lineMap p q u₀
      have hcseg : c ∈ segment ℝ p q :=
        (segment_eq_image_lineMap ℝ p q).symm ▸ mem_image_of_mem _ hu₀
      have hcy : c.2 ∈ Icc (0:ℝ) z := by
        simp only [c, AffineMap.lineMap_apply_module, Prod.smul_snd, smul_eq_mul, pAddS]
        have hpz := hLh p hp
        have hqz := hRh q hq
        constructor
        · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hu₀.2) hpz.1) (mul_nonneg hu₀.1 hqz.1)
        · calc
            _ ≤ (1-u₀)*z+u₀*z := add_le_add
                (mul_le_mul_of_nonneg_left hpz.2 (sub_nonneg.mpr hu₀.2))
                (mul_le_mul_of_nonneg_left hqz.2 hu₀.1)
            _ = _ := by ring
      have hlin : c.1 - s*c.2 = b := by
        have e : u₀*(r-l)=b-l := div_mul_cancel₀ _ D.ne'
        dsimp [l,r] at e
        simp only [c, AffineMap.lineMap_apply_module, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, pAddF, pAddS]
        linear_combination e
      have heqC : c = (b+s*c.2,c.2) := Prod.ext (by linarith) rfl
      have hcc : c ∈ L ∩ R := by
        have h := hGlue c.2 hcy
        exact heqC.symm ▸ h
      intro x h
      rw [segment_eq_image_lineMap] at h
      rcases h with ⟨t,ht,rfl⟩
      rcases lt_trichotomy t u₀ with hlt|he|hgt
      · have hpos : 0 < u₀ := ht.1.trans_lt hlt
        have hin : t/u₀ ∈ Icc (0:ℝ) 1 :=
          ⟨div_nonneg ht.1 hpos.le, (div_le_one hpos).2 hlt.le⟩
        apply Or.inl
        have hC := hL.segment_subset hp hcc.1
        rw [segment_eq_image_lineMap] at hC
        apply hC
        refine ⟨t/u₀,hin,?_⟩
        apply Prod.ext <;>
          simp only [c, AffineMap.lineMap_apply_module, Prod.smul_fst, Prod.smul_snd, pAddF,
            pAddS, smul_eq_mul] <;> field_simp [hpos.ne'] <;> ring
      · rw [he]; exact Or.inl hcc.1
      · have hpos : 0 < 1-u₀ := sub_pos.mpr (hgt.trans_le ht.2)
        have hin : (t-u₀)/(1-u₀) ∈ Icc (0:ℝ) 1 :=
          ⟨div_nonneg (sub_nonneg.mpr hgt.le) hpos.le, (div_le_one hpos).2 (by linarith [ht.2])⟩
        apply Or.inr
        have hC := hR.segment_subset hcc.2 hq
        rw [segment_eq_image_lineMap] at hC
        apply hC
        refine ⟨(t-u₀)/(1-u₀),hin,?_⟩
        apply Prod.ext <;>
          simp only [c, AffineMap.lineMap_apply_module, Prod.smul_fst, Prod.smul_snd, pAddF,
            pAddS, smul_eq_mul] <;> field_simp [hpos.ne'] <;> ring
  apply convex_iff_segment_subset.mpr
  rintro p (hp|hp) q (hq|hq)
  · exact fun x hx => Or.inl (hL.segment_subset hp hq hx)
  · exact cross p q hp hq
  · rw [segment_symm]; exact cross q p hq hp
  · exact fun x hx => Or.inr (hR.segment_subset hp hq hx)

def cylinder (z : ℝ) : Set P2 := {p | p.2 ∈ Icc 0 z}
def halfLow (b a : ℝ) : Set P2 := {p | p.1-a*p.2 ≤ b}
def halfHigh (b a : ℝ) : Set P2 := {p | b ≤ p.1-a*p.2}

theorem cylinder_convex (z : ℝ) : Convex ℝ (cylinder z) := by
  rintro p hp q hq a b ha hb hab
  change p.2 ∈ Icc 0 z at hp
  change q.2 ∈ Icc 0 z at hq
  change a*p.2+b*q.2 ∈ Icc 0 z
  exact (convex_Icc 0 z) hp hq ha hb hab

theorem halfLow_convex (b a : ℝ) : Convex ℝ (halfLow b a) := by
  rintro p hp q hq d e hd he hde
  change p.1-a*p.2 ≤ b at hp
  change q.1-a*q.2 ≤ b at hq
  change d*p.1+e*q.1-a*(d*p.2+e*q.2) ≤ b
  have h₁ := mul_le_mul_of_nonneg_left hp hd
  have h₂ := mul_le_mul_of_nonneg_left hq he
  nlinarith [congrArg (fun x : ℝ => x*b) hde]

theorem halfHigh_convex (b a : ℝ) : Convex ℝ (halfHigh b a) := by
  rintro p hp q hq d e hd he hde
  change b ≤ p.1-a*p.2 at hp
  change b ≤ q.1-a*q.2 at hq
  change b ≤ d*p.1+e*q.1-a*(d*p.2+e*q.2)
  have h₁ := mul_le_mul_of_nonneg_left hp hd
  have h₂ := mul_le_mul_of_nonneg_left hq he
  nlinarith [congrArg (fun x : ℝ => x*b) hde]

def middle (a z : ℝ) : Set P2 :=
  (cylinder z ∩ halfHigh 0 a) ∩ halfLow 1 (a-1/z)

theorem middle_convex (a z : ℝ) : Convex ℝ (middle a z) :=
  ((cylinder_convex z).inter (halfHigh_convex 0 a)).inter (halfLow_convex 1 (a-1/z))

theorem middle_eq_hull (a z : ℝ) (hz : 0 < z) :
    middle a z = convexHull ℝ ({(0,0),(1,0),(a*z,z)} : Set P2) := by
  have hratio : (1/z)*z=1 := by field_simp
  have hvertices : ({(0,0),(1,0),(a*z,z)} : Set P2) ⊆ middle a z := by
    intro p hp
    rcases (by simpa only [mem_insert_iff,mem_singleton_iff] using hp :
      p=(0,0) ∨ p=(1,0) ∨ p=(a*z,z)) with rfl|rfl|rfl
    · simp [middle,cylinder,halfHigh,halfLow,hz.le]
    · simp [middle,cylinder,halfHigh,halfLow,hz.le]
    · change ((0 ≤ z ∧ z ≤ z) ∧ 0 ≤ a*z-a*z) ∧ a*z-(a-1/z)*z ≤ 1
      refine ⟨⟨⟨hz.le,le_rfl⟩,by simp⟩,?_⟩
      nlinarith [hratio]
  refine Subset.antisymm (fun p hp => ?_) (convexHull_min hvertices (middle_convex _ _))
  have hg : p.2 ∈ Icc 0 z := hp.1.1
  have hl : 0 ≤ p.1-a*p.2 := hp.1.2
  have hr : p.1-(a-1/z)*p.2 ≤ 1 := hp.2
  let d := p.2/z
  let b := p.1-a*p.2
  have hd : 0 ≤ d := div_nonneg hg.1 hz.le
  have hrat : (1/z)*p.2 = d := by dsimp [d]; ring
  have hb : 0 ≤ 1-b-d := by dsimp [b]; linarith [show p.1-(a-1/z)*p.2 = p.1-a*p.2+d by rw [← hrat]; ring]
  have hdZ : d*z=p.2 := div_mul_cancel₀ _ hz.ne'
  have hA : ((0,0):P2) ∈ convexHull ℝ ({(0,0),(1,0),(a*z,z)} : Set P2) := subset_convexHull ℝ _ (by simp)
  have hB : ((1,0):P2) ∈ convexHull ℝ ({(0,0),(1,0),(a*z,z)} : Set P2) := subset_convexHull ℝ _ (by simp)
  have hP : ((a*z,z):P2) ∈ convexHull ℝ ({(0,0),(1,0),(a*z,z)} : Set P2) := subset_convexHull ℝ _ (by simp)
  let W : Fin 3 → ℝ := ![1-b-d,b,d]
  let V : Fin 3 → P2 := ![(0,0),(1,0),(a*z,z)]
  refine mem_convexHull_of_exists_fintype W V (fun i => ?_) ?_ (fun i => ?_) ?_
  · fin_cases i <;> simp only [W, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons] <;> assumption
  · simp [W, Fin.sum_univ_succ]
  · fin_cases i <;> simp [V]
  · apply Prod.ext
    · simp [W,V,Fin.sum_univ_succ, pAddF]
      change b + d*(a*z) = p.1
      calc
        _ = b+a*(d*z) := by ring
        _ = _ := by rw [hdZ]; dsimp [b]; ring
    · simp [W,V,Fin.sum_univ_succ,pAddS]
      exact hdZ

def leftHull (a z : ℝ) (U : Set P2) :=
  convexHull ℝ (U ∪ {(0,0),(a*z,z)})
def rightHull (a z : ℝ) (V : Set P2) :=
  convexHull ℝ (V ∪ {(1,0),(a*z,z)})

theorem sample_hull_ap_bp (a z : ℝ) (hz : 0 < z) (U V : Set P2)
    (hU : U ⊆ cylinder z ∩ halfLow 0 a)
    (hV : V ⊆ cylinder z ∩ halfHigh 1 (a-1/z)) :
    convexHull ℝ ((U ∪ V) ∪ {(0,0),(1,0),(a*z,z)}) =
      (leftHull a z U ∪ middle a z) ∪ rightHull a z V := by
  let L := leftHull a z U
  let R := rightHull a z V
  let M := middle a z
  have zz : (1/z)*z=1 := by field_simp
  have hU' : L ⊆ cylinder z ∩ halfLow 0 a := by
    apply convexHull_min _ ((cylinder_convex z).inter (halfLow_convex 0 a))
    rintro p (hp|hp)
    · exact hU hp
    · rcases (show p=(0,0) ∨ p=(a*z,z) by simpa only [mem_insert_iff,mem_singleton_iff] using hp) with rfl|rfl
      · exact ⟨⟨le_rfl,hz.le⟩, by change (0:ℝ)-a*0 ≤ 0; simp⟩
      · exact ⟨⟨hz.le,le_rfl⟩, by change a*z-a*z ≤ 0; simp⟩
  have hV' : R ⊆ cylinder z ∩ halfHigh 1 (a-1/z) := by
    apply convexHull_min _ ((cylinder_convex z).inter (halfHigh_convex 1 (a-1/z)))
    rintro p (hp|hp)
    · exact hV hp
    · rcases (show p=(1,0) ∨ p=(a*z,z) by simpa only [mem_insert_iff,mem_singleton_iff] using hp) with rfl|rfl
      · exact ⟨⟨le_rfl,hz.le⟩, by change (1:ℝ) ≤ 1-(a-1/z)*0; simp⟩
      · exact ⟨⟨hz.le,le_rfl⟩,by change 1 ≤ a*z-(a-1/z)*z; nlinarith⟩
  have hd (y : ℝ) (hy : y ∈ Icc 0 z) : (1/z)*y ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hy.2 (show 0 ≤ 1/z by positivity)
    rwa [zz] at this
  have hAP (y : ℝ) (hy : y ∈ Icc 0 z) : (a*y,y) ∈ L ∩ M := by
    constructor
    · have ha : (a*y,y) = AffineMap.lineMap ((0,0):P2) (a*z,z) (y/z) := by
        have hk := div_mul_cancel₀ y hz.ne'
        apply Prod.ext <;> simp [AffineMap.lineMap_apply_module, pAddF, pAddS] <;>
          nlinarith [congrArg (fun x : ℝ => a*x) hk]
      rw [ha]
      have hA : ((0,0):P2) ∈ L := subset_convexHull ℝ _ (Or.inr (by simp))
      have hP : ((a*z,z):P2) ∈ L := subset_convexHull ℝ _ (Or.inr (by simp))
      apply (convex_convexHull ℝ _).segment_subset hA hP
      rw [segment_eq_image_lineMap]
      exact mem_image_of_mem _ ⟨div_nonneg hy.1 hz.le,(div_le_one hz).2 hy.2⟩
    · exact ⟨⟨hy,by change 0 ≤ a*y-a*y; simp⟩,by change a*y-(a-1/z)*y ≤ 1; nlinarith [hd y hy]⟩
  have hBP (y : ℝ) (hy : y ∈ Icc 0 z) : (1+(a-1/z)*y,y) ∈ (L ∪ M) ∩ R := by
    constructor
    · apply Or.inr
      exact ⟨⟨hy,by change 0 ≤ (1+(a-1/z)*y)-a*y; nlinarith [hd y hy]⟩,
        by change 1+(a-1/z)*y-(a-1/z)*y ≤ 1; linarith⟩
    · have ha : (1+(a-1/z)*y,y) = AffineMap.lineMap ((1,0):P2) (a*z,z) (y/z) := by
        have hk := div_mul_cancel₀ y hz.ne'
        have hq : (1/z)*y=y/z := by ring
        apply Prod.ext <;> simp [AffineMap.lineMap_apply_module, pAddF, pAddS] <;>
          field_simp [hz.ne'] <;> ring
      rw [ha]
      have hB : ((1,0):P2) ∈ R := subset_convexHull ℝ _ (Or.inr (by simp))
      have hP : ((a*z,z):P2) ∈ R := subset_convexHull ℝ _ (Or.inr (by simp))
      apply (convex_convexHull ℝ _).segment_subset hB hP
      rw [segment_eq_image_lineMap]
      exact mem_image_of_mem _ ⟨div_nonneg hy.1 hz.le,(div_le_one hz).2 hy.2⟩
  have hLM : Convex ℝ (L ∪ M) := line_glue a 0 z (convex_convexHull ℝ _)
    (middle_convex _ _) (fun p hp => (hU' hp).2) (fun p hp => hp.1.2)
    (fun p hp => (hU' hp).1) (fun p hp => hp.1.1) (by simpa using hAP)
  have huv : Convex ℝ ((L ∪ M) ∪ R) :=
    line_glue (a-1/z) 1 z hLM (convex_convexHull ℝ _)
      (fun p hp => hp.elim
        (fun h => by have hh := (hU' h).2; change p.1-a*p.2 ≤ 0 at hh
                     nlinarith [hd p.2 (hU' h).1])
        (fun h => h.2)) (fun p hp => (hV' hp).2)
      (fun p hp => hp.elim (fun h => (hU' h).1) (fun h => h.1.1))
      (fun p hp => (hV' hp).1) hBP
  refine Subset.antisymm (convexHull_min ?_ huv) ?_
  · rintro p ((hp|hp)|hp)
    · exact Or.inl (Or.inl (subset_convexHull ℝ _ (Or.inl hp)))
    · exact Or.inr (subset_convexHull ℝ _ (Or.inl hp))
    · exact Or.inl (Or.inr ((middle_eq_hull a z hz).symm ▸ subset_convexHull ℝ _ hp))
  · apply union_subset (union_subset ?_ ?_) ?_
    · exact convexHull_mono (fun p h => h.elim (fun q => Or.inl (Or.inl q))
        (fun q => Or.inr (by simp_all only [mem_insert_iff,mem_singleton_iff]; tauto)))
    · rw [middle_eq_hull _ _ hz]
      exact convexHull_mono fun p hp => Or.inr hp
    · exact convexHull_mono (fun p h => h.elim (fun q => Or.inl (Or.inr q))
        (fun q => Or.inr (by simp_all only [mem_insert_iff,mem_singleton_iff]; tauto)))

end SylvesterTriangle
