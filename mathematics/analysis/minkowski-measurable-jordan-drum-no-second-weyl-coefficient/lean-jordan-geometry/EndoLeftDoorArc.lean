import EndoInfiniteArc
import EndoJordanBoundarySet
noncomputable section
set_option maxHeartbeats 1800000
namespace EndoJordan
open Set Filter

/-- Complementary boundary arc of a room with a left-hand door (c,d).
The five pieces are the lower left wall, bottom, right wall, top,
and upper left wall. -/
def leftDoorPiece (w h c d : ℝ) (n : ℕ) (t : ℝ) : Plane :=
  match n with
  | 0 => (0,c*(1-t))
  | 1 => (w*(t-1),0)
  | 2 => (w,h*(t-2))
  | 3 => (w*(4-t),h)
  | 4 => (0,h-(h-d)*(t-4))
  | _+5 => (0,d)
def leftDoorArc (w h c d : ℝ) (t : ℝ) : Plane := gluedRay (leftDoorPiece w h c d) t

theorem leftDoorPiece_endpoints (w h c d : ℝ) (n : ℕ) :
    leftDoorPiece w h c d n ((n:ℝ)+1)=leftDoorPiece w h c d (n+1) ((n:ℝ)+1) := by
  rcases n with (_|_|_|_|_|n) <;> simp [leftDoorPiece] <;> norm_num

theorem leftDoorArc_continuous (w h c d : ℝ) :
    ContinuousOn (leftDoorArc w h c d) (Icc 0 5) := by
  apply (gluedRay_continuous (leftDoorPiece w h c d) (leftDoorPiece_endpoints _ _ _ _) ?_).mono
    (fun t ht => ht.1)
  intro n
  rcases n with (_|_|_|_|_|n) <;> unfold leftDoorPiece <;> fun_prop

theorem leftDoorArc_start (w h c d : ℝ) : leftDoorArc w h c d 0=(0,c) := by
  simp [leftDoorArc,gluedRay,leftDoorPiece]
theorem leftDoorArc_end (w h c d : ℝ) : leftDoorArc w h c d 5=(0,d) := by
  have H : ⌊(5:ℝ)⌋₊=5 := by exact_mod_cast Nat.floor_natCast (R:=ℝ) 5
  simp [leftDoorArc,gluedRay,H,leftDoorPiece]

def doorTrace (w h c d : ℝ) : Set Plane :=
    ({0} ×ˢ Icc 0 c) ∪ (Icc 0 w ×ˢ {0}) ∪ ({w} ×ˢ Icc 0 h) ∪
      (Icc 0 w ×ˢ {h}) ∪ ({0} ×ˢ Icc d h)

theorem leftDoorArc_inj {w h c d : ℝ} (hw : 0<w) (hc : 0<c) (hd : c<d) (hh : d<h) :
    InjOn (leftDoorArc w h c d) (Icc 0 5) := by
  intro t ht s hs H
  have ht5 : t≤5 := ht.2
  have hs5 : s≤5 := hs.2
  have Hh : 0<h := by linarith
  have hn : ⌊t⌋₊≤5 := by simpa using Nat.floor_mono ht.2
  have hm : ⌊s⌋₊≤5 := by simpa using Nat.floor_mono hs.2
  have ht₀ : (⌊t⌋₊:ℝ)≤t := Nat.floor_le ht.1
  have ht₁ := Nat.lt_floor_add_one t
  have hs₀ : (⌊s⌋₊:ℝ)≤s := Nat.floor_le hs.1
  have hs₁ := Nat.lt_floor_add_one s
  interval_cases hn' : ⌊t⌋₊ <;> interval_cases hm' : ⌊s⌋₊ <;>
    simp only [leftDoorArc,gluedRay,hn',hm',leftDoorPiece,Prod.mk.injEq] at H <;>
    norm_num [hn',hm'] at ht₀ ht₁ hs₀ hs₁ <;>
    rcases H with ⟨Hx,Hy⟩ <;>
    nlinarith [mul_nonneg hw.le (sub_nonneg.mpr ht₀),mul_nonneg hw.le (sub_nonneg.mpr hs₀),
      mul_pos hw (sub_pos.mpr ht₁),mul_pos hw (sub_pos.mpr hs₁),
      mul_nonneg Hh.le (sub_nonneg.mpr ht₀),mul_nonneg Hh.le (sub_nonneg.mpr hs₀),
      mul_pos Hh (sub_pos.mpr ht₁),mul_pos Hh (sub_pos.mpr hs₁),
      mul_nonneg hc.le (sub_nonneg.mpr ht₀),mul_nonneg hc.le (sub_nonneg.mpr hs₀),
      mul_pos hc (sub_pos.mpr ht₁),mul_pos hc (sub_pos.mpr hs₁),
      mul_nonneg (sub_nonneg.mpr hh.le) (sub_nonneg.mpr ht₀),
      mul_nonneg (sub_nonneg.mpr hh.le) (sub_nonneg.mpr hs₀),
      mul_pos (sub_pos.mpr hh) (sub_pos.mpr ht₁),mul_pos (sub_pos.mpr hh) (sub_pos.mpr hs₁)]

#print axioms leftDoorArc_inj
end EndoJordan
