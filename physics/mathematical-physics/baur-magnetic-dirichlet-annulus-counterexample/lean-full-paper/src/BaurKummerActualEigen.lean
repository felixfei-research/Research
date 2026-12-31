import BaurKummerShooting
import BaurGeneralSectorOrdering
noncomputable section
open Real Set Filter
open scoped Topology
namespace BaurAnnulus
set_option maxHeartbeats 800000

theorem baur_kummer_divergence_ODE (m : ℕ) {ν : ℝ} (h0 : 0≤ν) (h1 : ν≤1) (x : ℝ) :
    ActualRadialEigenODE m ν (baurKummer m ν) (baurKummerDx m ν) (baurKummerDxx m ν) x := by
  unfold ActualRadialEigenODE pprime
  rw [actual_p_eq_xw]
  have H := baur_kummer_ODE m h0 h1 x
  calc
    _ = w m x * (x*baurKummerDxx m ν x+((m:ℝ)+1-x)*baurKummerDx m ν x+ν*baurKummer m ν x) -
      ν*w m x*baurKummer m ν x := by ring
    _ = _ := by rw [H]; ring

theorem baur_kummer_actual_positive_eigen (m : ℕ) {β : ℝ} (hβ : (m:ℝ)+1≤β) :
    ∃ ν : ℝ, ν≤1 ∧ Nonempty (ActualPositiveRadialEigen m β ν) := by
  obtain ⟨ν,hν0,hν1,hE,hpos⟩ := baur_kummer_first_positive_root m hβ
  refine ⟨ν,hν1,⟨{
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
    positive:=hpos }⟩⟩

structure BaurFiniteRegularModes (n : ℕ) (β : ℝ) where
  value : Fin n → ℝ
  upper : ∀ m,value m≤1
  mode : ∀ m : Fin n,ActualPositiveRadialEigen m.val β (value m)

theorem baur_finite_regular_modes (n : ℕ) {β : ℝ} (hβ : (n:ℝ)≤β) :
    Nonempty (BaurFiniteRegularModes n β) := by
  have H (m : Fin n) : ∃ ν : ℝ,ν≤1 ∧ Nonempty (ActualPositiveRadialEigen m.val β ν) := by
    apply baur_kummer_actual_positive_eigen
    have h : (m.val:ℝ)+1≤(n:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt m.isLt)
    exact h.trans hβ
  choose ν h using H
  exact ⟨⟨ν,fun m=>(h m).1,fun m=>Classical.choice (h m).2⟩⟩

#print axioms baur_kummer_divergence_ODE
#print axioms baur_kummer_actual_positive_eigen
#print axioms baur_finite_regular_modes
end BaurAnnulus
