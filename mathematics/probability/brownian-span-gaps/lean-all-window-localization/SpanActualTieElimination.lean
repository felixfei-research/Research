import SpanRationalTieBoxes
import Mathlib.MeasureTheory.Measure.Prod
open Set Filter MeasureTheory
namespace BrownianSpanGlobal

def cutSet (left : Bool) (q : ℝ) := if left then Iic q else Ici q

def Extremal (W : ℝ → ℝ) (left : Bool) (q l : ℝ) : Prop :=
  if left then IsGreatest (spans W ∩ Iic q) l else IsLeast (spans W ∩ Ici q) l

def rivalLags (W : ℝ → ℝ) (I : TieBoxes) (left : Bool) (q : ℝ) :=
  lag '' ((pairs W ∩ (box I.otherFirst ×ˢ box I.otherEnd)) ∩ lag ⁻¹' cutSet left q)

noncomputable def rivalExtremum (W : ℝ → ℝ) (I : TieBoxes) (left : Bool) (q : ℝ) :=
  if left then sSup (rivalLags W I left q) else sInf (rivalLags W I left q)

def increments (W : ℝ → ℝ) (z : ℝ × ℝ) := W z.2-W z.1

def tieRegion (W : ℝ → ℝ) (I : TieBoxes) (left : Bool) (q : ℝ) :=
  let D := rivalExtremum W I left q
  strip (box I.first ×ˢ box I.laterEnd) (min D q) (max D q)

theorem rival_of_tie_extreme {W U : ℝ → ℝ} {I : TieBoxes} {q l : ℝ} {left : Bool}
    {y : ℝ × ℝ} (hy : y∈pairs W) (hl : lag y=l)
    (hyB : y∈box I.otherFirst ×ˢ box I.otherEnd)
    (hSame : ∀ z ∈ box I.otherFirst ×ˢ box I.otherEnd, W z.1=U z.1 ∧ W z.2=U z.2)
    (hX : Extremal W left q l) :
    rivalExtremum U I left q = l := by
  have heq (z : ℝ × ℝ) (hz : z∈box I.otherFirst ×ˢ box I.otherEnd) :
      z∈pairs W ↔ z∈pairs U := by
    rcases hSame z hz with ⟨hx,hy⟩
    unfold pairs
    simp only [mem_inter_iff,mem_setOf_eq]
    rw [←hx,←hy]
  have he : rivalLags U I left q = rivalLags W I left q := by
    ext r
    constructor <;> rintro ⟨z,⟨⟨hz,hzB⟩,hzQ⟩,rfl⟩
    · exact ⟨z,⟨⟨(heq _ hzB).mpr hz,hzB⟩,hzQ⟩,rfl⟩
    · exact ⟨z,⟨⟨(heq _ hzB).mp hz,hzB⟩,hzQ⟩,rfl⟩
  unfold rivalExtremum
  rw [he]
  cases left
  · simp only [Bool.false_eq_true,if_false,Extremal] at hX ⊢
    apply IsLeast.csInf_eq
    refine ⟨⟨y,⟨⟨hy,hyB⟩,?_⟩,hl⟩,?_⟩
    · change lag y∈Ici q
      rw [hl]; exact hX.1.2
    · rintro _ ⟨z,⟨⟨hz,_⟩,hzQ⟩,rfl⟩
      exact hX.2 ⟨⟨z,hz,rfl⟩,hzQ⟩
  · simp only [if_true,Extremal] at hX ⊢
    apply IsGreatest.csSup_eq
    refine ⟨⟨y,⟨⟨hy,hyB⟩,?_⟩,hl⟩,?_⟩
    · change lag y∈Iic q
      rw [hl]; exact hX.1.2
    · rintro _ ⟨z,⟨⟨hz,_⟩,hzQ⟩,rfl⟩
      exact hX.2 ⟨⟨z,hz,rfl⟩,hzQ⟩

theorem actual_ramp_tie_in_exceptional_pair {U : ℝ → ℝ} (hU : Continuous U)
    {I : TieBoxes} (hI : I.valid) {ξ l q : ℝ} {left : Bool} {x y : ℝ × ℝ}
    (hx : x∈pairs (fun t=>U t+ξ*I.ramp t)) (hy : y∈pairs (fun t=>U t+ξ*I.ramp t))
    (hlx : lag x=l) (hly : lag y=l) (hL : l∈Ioo (0:ℝ) 1) (hlq : l≠q)
    (hBox : I.atPairs x y) (hX : Extremal (fun t=>U t+ξ*I.ramp t) left q l) :
    ξ ∈ ({-sInf (increments U '' tieRegion U I left q), -sSup (increments U '' tieRegion U I left q)} : Set ℝ) := by
  let W := fun t=>U t+ξ*I.ramp t
  rcases I.ramp_on_boxes hI with ⟨h1,h2,h3,h4⟩
  have hSame : ∀ z ∈ box I.otherFirst ×ˢ box I.otherEnd, W z.1=U z.1 ∧ W z.2=U z.2 :=
    fun z hz => ⟨by simp [W,h3 _ hz.1],by simp [W,h4 _ hz.2]⟩
  have hRival := rival_of_tie_extreme (W:=W) (U:=U) hy hly ⟨hBox.2.2.1.box,hBox.2.2.2.box⟩ hSame hX
  have hRegion : tieRegion U I left q =
    strip (box I.first ×ˢ box I.laterEnd) (min l q) (max l q) := by
    unfold tieRegion
    rw [hRival]
  have hStrip := box_strict_strips hBox.1 hBox.2.1 hlx hL.1 hL.2 hlq
  have hPre : IsPreconnected (tieRegion U I left q) := by
    rw [hRegion]
    exact (convex_strip ((convex_Icc _ _).prod (convex_Icc _ _)) _ _).isPreconnected
  have hInc : Continuous (increments U) := (hU.comp continuous_snd).sub (hU.comp continuous_fst)
  apply tyingShift_subset_pair hInc hPre (hRegion ▸ hStrip.1)
  refine ⟨?_,x,hRegion ▸ hStrip.2,?_⟩
  · intro z hz hzero
    rw [hRegion] at hz
    have hSrc := hz.1.1
    have hEnd := hz.1.2
    have hu : z∈Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 :=
      ⟨⟨hI.1.1.trans hSrc.1,hSrc.2.trans hI.1.2⟩,
        ⟨hI.2.1.1.trans hEnd.1,hEnd.2.trans hI.2.1.2⟩⟩
    have hord : z.1≤z.2 := hSrc.2.trans (hI.2.2.2.2.1.le.trans hEnd.1)
    have hEq : W z.1=W z.2 := by
      unfold increments at hzero
      simp only [W,h1 _ hSrc,h2 _ hEnd,mul_zero,mul_one,add_zero]
      linarith
    have hzLag : lag z∈spans W := ⟨z,⟨⟨hu,hord⟩,hEq⟩,rfl⟩
    have hzBetween : lag z∈Ioo (min l q) (max l q) := hz.2
    cases left
    · have hh : IsLeast (spans W ∩ Ici q) l := hX
      rw [min_eq_right hh.1.2,max_eq_left hh.1.2] at hzBetween
      exact (not_lt_of_ge (hh.2 ⟨hzLag,hzBetween.1.le⟩)) hzBetween.2
    · have hh : IsGreatest (spans W ∩ Iic q) l := hX
      rw [min_eq_left hh.1.2,max_eq_right hh.1.2] at hzBetween
      exact (not_lt_of_ge (hh.2 ⟨hzLag,hzBetween.2.le⟩)) hzBetween.1
  · have he : W x.1=W x.2 := hx.2
    simp only [W,h1 _ hBox.1.box,h2 _ hBox.2.1.box,mul_zero,mul_one,add_zero] at he
    unfold increments
    linarith

end BrownianSpanGlobal
