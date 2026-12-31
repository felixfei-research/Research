import BaurKummerChord
import BaurGeneralCompactBranchBounds
import BaurGeneralSmallHoleAsymptotics
noncomputable section
open Real Set Filter MeasureTheory intervalIntegral
open scoped Topology
namespace BaurAnnulus
set_option maxHeartbeats 1200000

theorem baur_kummer_positive_literal (m : ℕ) {β : ℝ} (hβ : (m:ℝ)+1≤β) :
    ∃ ν : ℝ, ν≤1 ∧ ∃ E:ActualPositiveRadialEigen m β ν,E.v=baurKummer m ν := by
  obtain ⟨ν,hν0,hν1,hE,hpos⟩ := baur_kummer_first_positive_root m hβ
  refine ⟨ν,hν1,{
    v:=baurKummer m ν
    dv:=baurKummerDx m ν
    ddv:=baurKummerDxx m ν
    deriv_v:=fun x _=>baur_kummer_hasDerivAt m hν0.le hν1 x
    deriv_dv:=fun x _=>baur_kummer_Dx_hasDerivAt m hν0.le hν1 x
    ode:=fun x _=>baur_kummer_divergence_ODE m hν0.le hν1 x
    cont_v:=(baur_kummer_contDiff_two m hν0.le hν1).continuous.continuousOn
    cont_dv:=(continuous_iff_continuousAt.mpr fun x=>(baur_kummer_Dx_hasDerivAt m hν0.le hν1 x).continuousAt).continuousOn
    outer:=hE
    nu_pos:=hν0
    origin:=baur_kummer_at_origin m ν
    positive:=hpos },rfl⟩

structure BaurLiteralModes (n : ℕ) (b : ℝ) where
  value : Fin n→ℝ
  upper : ∀ m,value m≤1
  mode : ∀ m:Fin n,ActualPositiveRadialEigen m.val b (value m)
  literal : ∀ m,(mode m).v=baurKummer m.val (value m)

def baurLiteralModes (n : ℕ) {b : ℝ} (hb : (n:ℝ)≤b) : BaurLiteralModes n b := by
  have H (m : Fin n) : ∃ ν : ℝ,ν≤1 ∧ ∃ E:ActualPositiveRadialEigen m.val b ν,E.v=baurKummer m.val ν := by
    apply baur_kummer_positive_literal
    have h : (m.val:ℝ)+1≤(n:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt m.isLt)
    exact h.trans hb
  choose ν h using H
  exact ⟨ν,fun m=>(h m).1,fun m=>Classical.choose ((h m).2),fun m=>Classical.choose_spec ((h m).2)⟩

theorem baur_literal_modes_strict (n : ℕ) {b : ℝ} (hb : 0<b) (E : BaurLiteralModes n b) :
    StrictMono E.value := by
  cases n with
  | zero => exact fun i => Fin.elim0 i
  | succ n =>

    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    exact actual_positive_sector_order i.val b _ _ hb (E.mode i.castSucc) (E.mode i.succ)

theorem baur_literal_middle_bound (m : ℕ) {b ν : ℝ} (hb : 3≤b)
    (E : ActualPositiveRadialEigen m b ν) (hν : ν≤1) (hE : E.v=baurKummer m ν) :
    (∀ x∈Icc (1:ℝ) (3/2),1/2≤E.v x) ∧ (∀ x∈Icc 0 b,‖E.v x‖≤1) := by
  have hb0 : 0<b := by linarith
  constructor
  · intro x hx
    have H := baur_kummer_chord_bound m E.nu_pos.le hν hb0 (by rw [←hE];exact E.outer)
      (show x∈Icc 0 b from ⟨by linarith [hx.1],by linarith [hx.2]⟩)
    have hq : x/b≤1/2 := (div_le_iff₀ hb0).mpr (by linarith [hx.2])
    rw [hE]
    linarith
  · intro x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (actual_positive_radial_nonneg m b ν E x hx)]
    exact baur_positive_radial_le_one m hb0 E x hx

#print axioms baur_kummer_positive_literal
#print axioms baurLiteralModes
#print axioms baur_literal_modes_strict
#print axioms baur_literal_middle_bound
end BaurAnnulus
