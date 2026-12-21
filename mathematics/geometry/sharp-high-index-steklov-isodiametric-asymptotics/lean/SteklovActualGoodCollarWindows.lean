import SteklovActualCollarRotation

/-!
A uniform *literal boundary* length budget in the normalized body.
For the roof and reflected floor separately, select the nontiny
rotated chart intervals on which surrounding secants bracket all
middle slopes. No dimension or frequency enumeration: the
one-million-cell fixed mesh is handled by the telescoping cardinal
inequality. The aggregate retained projected length is at least
3/4 on each side; a common positive physical depth is a later step.
-/
noncomputable section
open Set Finset
open scoped BigOperators NNReal
namespace SharpSteklov

def goodCollarTrim : ℝ := 1/100
def goodCollarSlopeWidth : ℝ := 1/100
def goodCollarCellCount : ℕ := 1000000

def goodCollarStep : ℝ := (1-2*goodCollarTrim)/((goodCollarCellCount : ℝ)+2)

def goodCollarCenterSlope (f : ℝ → ℝ) (i : ℕ) : ℝ :=
  collarGridSlope f goodCollarTrim goodCollarCellCount (i+1)

def goodCollarLeft (i : ℕ) : ℝ :=
  collarGridPoint goodCollarTrim goodCollarCellCount (i+1)+goodCollarStep/16

def goodCollarRight (i : ℕ) : ℝ :=
  collarGridPoint goodCollarTrim goodCollarCellCount (i+2)-goodCollarStep/16

def goodCollarWindows (f : ℝ → ℝ) : Finset ℕ :=
  (Finset.range goodCollarCellCount).filter fun i =>
    ¬ goodCollarSlopeWidth < collarGridSpread f goodCollarTrim goodCollarCellCount i

private theorem retained_window_count_arithmetic {bad good : ℝ}
    (hTotal : bad+good=1000000) (hBad : bad*goodCollarSlopeWidth≤8/goodCollarTrim) :
    920000≤good := by
  norm_num [goodCollarSlopeWidth,goodCollarTrim] at hBad
  linarith only [hTotal,hBad]

namespace DiameterAlignedBody

def actualCollarSideGraph (K : DiameterAlignedBody) (bottom : Bool) : ℝ → ℝ :=
  if bottom then fun x => -K.floor x else K.roof

theorem actualCollarSideGraph_concave (K : DiameterAlignedBody) (bottom : Bool) :
    ConcaveOn ℝ (Icc (0:ℝ) 1) (K.actualCollarSideGraph bottom) := by
  cases bottom
  · simpa only [actualCollarSideGraph,Bool.false_eq_true,if_false] using K.roof_concave
  · simpa only [actualCollarSideGraph,if_true] using K.floor_convex.neg

theorem actual_good_collar_window_count_lower (K : DiameterAlignedBody) (bottom : Bool) :
    920000 ≤ ((goodCollarWindows (K.actualCollarSideGraph bottom)).card : ℝ) := by
  classical
  let f := K.actualCollarSideGraph bottom
  let Bad := (Finset.range goodCollarCellCount).filter fun i =>
    goodCollarSlopeWidth < collarGridSpread f goodCollarTrim goodCollarCellCount i
  have he : 0<goodCollarTrim := by norm_num [goodCollarTrim]
  have he' : goodCollarTrim<1/2 := by norm_num [goodCollarTrim]
  have h := K.actual_boundary_both_bad_windows_uniform he he' (η := goodCollarSlopeWidth) goodCollarCellCount
  have hBad : (Bad.card : ℝ)*goodCollarSlopeWidth ≤ 8/goodCollarTrim := by
    cases bottom
    · exact h.1
    · exact h.2
  have hPart : Bad.card+(goodCollarWindows f).card=goodCollarCellCount := by
    simpa only [Bad,goodCollarWindows,Finset.card_range] using
      Finset.filter_card_add_filter_neg_card_eq_card (s := Finset.range goodCollarCellCount)
        (fun i => goodCollarSlopeWidth < collarGridSpread f goodCollarTrim goodCollarCellCount i)
  have hR : (Bad.card : ℝ)+((goodCollarWindows f).card : ℝ)=(goodCollarCellCount : ℝ) := by
    exact_mod_cast hPart
  have hmR : (goodCollarCellCount:ℝ)=1000000 := by norm_num [goodCollarCellCount]
  rw [hmR] at hR
  exact retained_window_count_arithmetic hR hBad

end DiameterAlignedBody

private theorem goodCollarStep_positive : 0<goodCollarStep := by
  norm_num [goodCollarStep,goodCollarTrim,goodCollarCellCount]

private theorem goodCollarGridDiff (i : ℕ) :
    collarGridPoint goodCollarTrim goodCollarCellCount (i+2) -
    collarGridPoint goodCollarTrim goodCollarCellCount (i+1) = goodCollarStep := by
  simp only [collarGridPoint,Nat.cast_add,Nat.cast_ofNat,goodCollarStep]
  ring

theorem goodCollarWindow_strict_and_shrunk (i : ℕ) :
    goodCollarLeft i < goodCollarRight i ∧
      Icc (goodCollarLeft i) (goodCollarRight i) ⊆
      Icc (collarGridPoint goodCollarTrim goodCollarCellCount (i+1))
          (collarGridPoint goodCollarTrim goodCollarCellCount (i+2)) := by
  have hs := goodCollarStep_positive
  have hEq := goodCollarGridDiff i
  constructor
  · unfold goodCollarLeft goodCollarRight
    linarith only [hs,hEq]
  · intro x hx
    unfold goodCollarLeft goodCollarRight at hx
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩

theorem goodCollarWindow_all_secants {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Icc (0:ℝ) 1) f)
    {i : ℕ} (hi : i ∈ goodCollarWindows f)
    {x y : ℝ}
    (hx : x ∈ Icc (collarGridPoint goodCollarTrim goodCollarCellCount (i+1))
        (collarGridPoint goodCollarTrim goodCollarCellCount (i+2)))
    (hy : y ∈ Icc (collarGridPoint goodCollarTrim goodCollarCellCount (i+1))
        (collarGridPoint goodCollarTrim goodCollarCellCount (i+2))) (hxy : x<y) :
    |collarSecant f x y-goodCollarCenterSlope f i|≤goodCollarSlopeWidth := by
  have he : 0<goodCollarTrim := by norm_num [goodCollarTrim]
  have he' : goodCollarTrim<1/2 := by norm_num [goodCollarTrim]
  have hMi := Finset.mem_filter.mp hi
  have hN := Finset.mem_range.mp hMi.1
  have hGood : collarGridSpread f goodCollarTrim goodCollarCellCount i≤goodCollarSlopeWidth :=
    le_of_not_gt hMi.2
  have hXY := collarGrid_window_brackets_actual_secants hf he he' hN hx hy hxy
  let a := collarGridPoint goodCollarTrim goodCollarCellCount (i+1)
  let b := collarGridPoint goodCollarTrim goodCollarCellCount (i+2)
  have hab : a<b := by
    apply sub_pos.mp
    rw [goodCollarGridDiff i]
    exact goodCollarStep_positive
  have hAB := collarGrid_window_brackets_actual_secants hf he he' hN
    (show a ∈ Icc a b from ⟨le_rfl,hab.le⟩) (show b ∈ Icc a b from ⟨hab.le,le_rfl⟩) hab
  change _ ≤ goodCollarCenterSlope f i ∧ goodCollarCenterSlope f i ≤ _ at hAB
  unfold collarGridSpread at hGood
  apply abs_le.mpr
  exact ⟨by linarith only [hGood,hXY.1,hAB.2],by linarith only [hGood,hXY.2,hAB.1]⟩

def goodCollarRotatedLength (f : ℝ → ℝ) (i : ℕ) : ℝ :=
  collarLongitudinal (goodCollarCenterSlope f i) (goodCollarRight i) (f (goodCollarRight i)) -
    collarLongitudinal (goodCollarCenterSlope f i) (goodCollarLeft i) (f (goodCollarLeft i))

private theorem goodCollar_window_projected_length_lower {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Icc (0:ℝ) 1) f) {i : ℕ} (hi : i ∈ goodCollarWindows f) :
    (1-goodCollarSlopeWidth/2)*(7/8)*goodCollarStep ≤ goodCollarRotatedLength f i := by
  let l := goodCollarLeft i
  let r := goodCollarRight i
  let s := goodCollarCenterSlope f i
  have hW := goodCollarWindow_strict_and_shrunk i
  have hL₁ : l ∈ Icc l r := ⟨le_rfl,hW.1.le⟩
  have hR₁ : r ∈ Icc l r := ⟨hW.1.le,le_rfl⟩
  have hη : 0≤goodCollarSlopeWidth := by norm_num [goodCollarSlopeWidth]
  have hη₁ : goodCollarSlopeWidth≤1 := by norm_num [goodCollarSlopeWidth]
  have h := (actual_rotated_boundary_secant_controls hη hη₁ hW.1
    (goodCollarWindow_all_secants hf hi (hW.2 hL₁) (hW.2 hR₁) hW.1)).1
  let R := Real.sqrt (1+s^2)
  change (1-goodCollarSlopeWidth/2)*R*(r-l) ≤ goodCollarRotatedLength f i at h
  have hR : (1 : ℝ) ≤ R := by
    simpa only [R,Real.sqrt_one] using Real.sqrt_le_sqrt
      (le_add_of_nonneg_right (sq_nonneg s) : (1:ℝ)≤1+s^2)
  have hDiff : r-l=(7/8)*goodCollarStep := by
    dsimp only [r,l,goodCollarRight,goodCollarLeft]
    linarith only [goodCollarGridDiff i]
  have hNN : 0≤1-goodCollarSlopeWidth/2 := by norm_num [goodCollarSlopeWidth]
  have hLower := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hR hNN) (sub_nonneg.mpr hW.1.le)
  calc
    _ = (1-goodCollarSlopeWidth/2)*1*(r-l) := by rw [hDiff]; ring
    _ ≤ _ := hLower.trans h

theorem DiameterAlignedBody.actual_good_collars_projected_length (K : DiameterAlignedBody) (bottom : Bool) :
    (3/4 : ℝ) ≤ ∑ i ∈ goodCollarWindows (K.actualCollarSideGraph bottom),
      goodCollarRotatedLength (K.actualCollarSideGraph bottom) i := by
  let f := K.actualCollarSideGraph bottom
  let C := (1-goodCollarSlopeWidth/2)*(7/8)*goodCollarStep
  have hC : 0≤C := by norm_num [C,goodCollarSlopeWidth,goodCollarStep,goodCollarTrim,goodCollarCellCount]
  have hNum : (3/4 : ℝ) ≤ 920000*C := by
    norm_num [C,goodCollarSlopeWidth,goodCollarStep,goodCollarTrim,goodCollarCellCount]
  calc
    _ ≤ 920000*C := hNum
    _ ≤ ((goodCollarWindows f).card : ℝ)*C :=
      mul_le_mul_of_nonneg_right (K.actual_good_collar_window_count_lower bottom) hC
    _ = ∑ _i ∈ goodCollarWindows f,C := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum fun i hi =>
      goodCollar_window_projected_length_lower (K.actualCollarSideGraph_concave bottom) hi

#print axioms DiameterAlignedBody.actual_good_collars_projected_length
end SharpSteklov
