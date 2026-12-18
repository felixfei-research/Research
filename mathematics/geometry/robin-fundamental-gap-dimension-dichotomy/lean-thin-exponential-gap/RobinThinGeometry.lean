import RobinRatio
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Basic
import Mathlib.Algebra.BigOperators.Fin

open Set
open scoped Topology BigOperators
namespace RobinThin

noncomputable def shape (D x : ℝ) : ℝ := (1/5)*|x|/D
noncomputable def transversePotential (d D b ε C x : ℝ) : ℝ :=
  (b/ε)*RobinGap.ratio d (shape D x)-C

theorem shape_bounds {D x : ℝ} (hD : 0<D) (hx : |x|≤D/2) :
    shape D x∈Icc 0 (1/10) := by
  constructor
  · unfold shape; positivity
  · unfold shape
    apply (div_le_iff₀ hD).mpr
    linarith only [hx]

theorem shape_barrier {D x : ℝ} (hD : 0<D) (hx : |x|≤D/4) :
    shape D x≤1/20 := by
  unfold shape
  apply (div_le_iff₀ hD).mpr
  linarith only [hx]

theorem shape_trial {D x : ℝ} (hD : 0<D) (hx : 3*D/8≤x) :
    3/40≤shape D x := by
  unfold shape
  have hx' : 0≤x := by linarith
  rw [abs_of_nonneg hx']
  apply (le_div_iff₀ hD).mpr
  linarith only [hx]

theorem raw_pressure_step (d : ℝ) :
    0<RobinGap.ratio d (1/20)-RobinGap.ratio d (3/40) :=
  sub_pos.mpr (RobinGap.ratio_strictAntiOn d (by constructor <;> norm_num)
    (by constructor <;> norm_num) (by norm_num))

theorem raw_transverse_barrier {d D b β ε C E : ℝ}
    (hD : 0<D) (hβ : 0<β) (hb : β/2≤b) (hε : 0<ε) (hC : 0≤C)
    (hUpper : E≤(b/ε)*RobinGap.ratio d (3/40)+C)
    (hsmall : 8*C*ε≤β*(RobinGap.ratio d (1/20)-RobinGap.ratio d (3/40)))
    {x : ℝ} (hx : |x|≤D/4) :
    β*(RobinGap.ratio d (1/20)-RobinGap.ratio d (3/40))/(4*ε) ≤
      transversePotential d D b ε C x-E := by
  have hbx : 0<b := (show 0<β/2 by positivity).trans_le hb
  have hp := raw_pressure_step d
  have hA : shape D x∈Icc 0 (1/10) := shape_bounds hD (by linarith)
  have hB : (1/20:ℝ)∈Icc 0 (1/10) := by constructor <;> norm_num
  have hs := (RobinGap.ratio_strictAntiOn d).antitoneOn hA hB (shape_barrier hD hx)
  have hS := mul_le_mul_of_nonneg_left hs (div_nonneg hbx.le hε.le)
  have hC' : 2*C≤β*(RobinGap.ratio d (1/20)-RobinGap.ratio d (3/40))/(4*ε) :=
    (le_div_iff₀ (by positivity)).mpr (by convert hsmall using 1 <;> ring)
  have hD' := mul_le_mul_of_nonneg_right hb hp.le
  have hD'' := div_le_div_of_nonneg_right hD' hε.le
  unfold transversePotential
  have hmul : (b/ε)*(RobinGap.ratio d (1/20)-RobinGap.ratio d (3/40)) =
      (b*(RobinGap.ratio d (1/20)-RobinGap.ratio d (3/40)))/ε := by ring
  rw [←hmul] at hD''
  have hh : (β/2)*(RobinGap.ratio d (1/20)-RobinGap.ratio d (3/40))/ε =
       2*(β*(RobinGap.ratio d (1/20)-RobinGap.ratio d (3/40))/(4*ε)) := by ring
  rw [hh] at hD''
  linarith only [hUpper,hS,hD'',hC']

theorem raw_transverse_floor {d D b β ε C E : ℝ}
    (hD : 0<D) (hβ : 0<β) (hb : β/2≤b) (hb' : b≤2*β)
    (hε : 0<ε) (hε₁ : ε≤1) (hC : 0≤C)
    (hUpper : E≤(b/ε)*RobinGap.ratio d (3/40)+C)
    {x : ℝ} (hx : |x|≤D/2) :
    -(2*β*(RobinGap.ratio d (3/40)-RobinGap.ratio d (1/10))+2*C)/ε ≤
      transversePotential d D b ε C x-E := by
  have hbx : 0<b := (show 0<β/2 by positivity).trans_le hb
  have hA := shape_bounds hD hx
  have hB : (1/10:ℝ)∈Icc 0 (1/10) := by constructor <;> norm_num
  have hT : (3/40:ℝ)∈Icc 0 (1/10) := by constructor <;> norm_num
  have hR := (RobinGap.ratio_strictAntiOn d).antitoneOn hA hB hA.2
  have hR' := (RobinGap.ratio_strictAntiOn d).antitoneOn hT hB (by norm_num)
  have hS := mul_le_mul_of_nonneg_left hR (div_nonneg hbx.le hε.le)
  have hPr := mul_le_mul_of_nonneg_right hb' (sub_nonneg.mpr hR')
  have hD' := div_le_div_of_nonneg_right hPr hε.le
  have hCC := (le_div_iff₀ hε).mpr (by nlinarith only [mul_nonneg hC (sub_nonneg.mpr hε₁)])
  unfold transversePotential
  ring_nf at hS hD' hCC hUpper ⊢
  linarith only [hS,hD',hCC,hUpper]

abbrev ThinPoint (k : ℕ) := ℝ × EuclideanSpace ℝ (Fin (k+2))

def thinCutCube (k : ℕ) (D ε : ℝ) : Set (ThinPoint k) :=
  { z | |z.1|<D/2 ∧ (∀ j : Fin (k+2), |z.2 j|<ε) ∧
    |z.2 0+z.2 1|<ε*(2-shape D z.1) ∧
    |z.2 0-z.2 1|<ε*(2-shape D z.1) }

theorem thinCutCube_origin (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε) :
    (0 : ThinPoint k)∈thinCutCube k D ε := by
  change |(0:ℝ)|<D/2 ∧ _ ∧ _ ∧ _
  simp only [thinCutCube,Set.mem_setOf_eq,Prod.fst_zero,Prod.snd_zero,PiLp.zero_apply,abs_zero,
    add_zero,sub_zero,shape,zero_div,mul_zero,sub_zero]
  exact ⟨by positivity,fun _ => hε,by positivity,by positivity⟩

theorem thinCutCube_axial_reflection (k : ℕ) {D ε : ℝ} (z : ThinPoint k) :
    (-z.1,z.2)∈thinCutCube k D ε ↔ z∈thinCutCube k D ε := by
  simp [thinCutCube,shape,abs_neg]

end RobinThin
