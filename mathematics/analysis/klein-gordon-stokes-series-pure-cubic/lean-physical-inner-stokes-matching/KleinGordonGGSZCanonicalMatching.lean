import KleinGordonPhysicalComplexTailMatching
import KleinGordonInfiniteRaySectorGlue
import KleinGordonGGSZBankContinuation

open Set Filter MeasureTheory
open scoped ENNReal NNReal BigOperators
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 2500000

/-- Explicit external GGSZ profile interface in the r=i z coordinate.
The original theorem supplies holomorphy on the bank, the normalized
sine equation on the physical axis z=±x, and O(x⁻³)/O(x⁻⁴)
bounds from its (3.12) sine-weighted estimates. No existence or
analyticity of GGSZ's named profile is asserted by this definition. -/
def GGSZProfile (d : ℕ→ℂ) (G : ℂ→Wiener) (e : ℂ) (T κ : ℝ) : Prop :=
  AnalyticOnNhd ℂ G (ggszBankDomain e T κ) ∧
  ∃ R L : ℝ,1≤R ∧ 0≤L ∧ ∀ x : ℝ,R<x→
    let W := fun z=>G (e*z)
    DifferentiableAt ℂ W (x:ℂ) ∧ DifferentiableAt ℂ (deriv W) (x:ℂ) ∧
    (∀ n : ℤ,deriv (deriv W) (x:ℂ) n+((n:ℂ)^2-1)*W (x:ℂ) n= -innerNonlinear d (W (x:ℂ)) n) ∧
    ‖W (x:ℂ)-(e⁻¹*(x:ℂ)⁻¹) • leadWiener‖≤L/x^3 ∧
    ‖deriv W (x:ℂ)- (-(e⁻¹*((x:ℂ)^2)⁻¹)) • leadWiener‖≤L/x^4 ∧
    (∀ n : ℤ,n%2≠1→W (x:ℂ) n=0) ∧ (∀ n : ℤ,W (x:ℂ) (-n)= -W (x:ℂ) n)

/-- Actual canonical Borel-Laplace solution equals any external
GGSZ-normalized profile, first on the physical real axis by exact
decay uniqueness and then on the physical negative imaginary axis
by same-bank ray gluing and analytic identity. The pre-existing
GGSZ theorem enters only through the explicit profile interface. -/
theorem actual_canonical_matches_ggsz_profile (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j)
    (G : ℂ→Wiener) (e p : ℂ) (T κ : ℝ)
    (he : e=Complex.I ∨ e= -Complex.I) (hT : 0<T) (hκ : 0≤κ)
    (hp : ‖p‖=1) (hpr : 0<p.re) (hep : 0<(e*p).re)
    (hG : GGSZProfile (shiftedOddCoefficient c) G e T κ) :
    let U := diskExtendedBorel c C q hc3 hC hq hc
    ∃ R : ℝ,0<R ∧ ∀ r : ℝ,R<r→actualBorelLaplaceRay U p (r:ℂ)=G (r:ℂ) := by
  let U := diskExtendedBorel c C q hc3 hC hq hc
  let d := shiftedOddCoefficient c
  let V := physicalAxisBorel U e
  let W := fun z:ℂ=>G (e*z)
  obtain ⟨hGa,Rg,Lg,hRg,hLg,hW⟩ := hG
  obtain ⟨Rv,Lv,hRv,hLv,hV⟩ := actual_physical_axis_borel_solutions c C q hc3 hC hq hc
  obtain ⟨Rp,hRp,hVp⟩ := actual_physical_axis_parity c C q hc3 hC hq hc
  obtain ⟨A,hA,hcoef⟩ := shiftedOddCoefficient_growth c C q hq hc
  have h0 : d 0=1/3 := by unfold d shiftedOddCoefficient;rw [if_pos (by decide : Odd (0+3)),hc3]
  have h1 : d 1=0 := by unfold d shiftedOddCoefficient;rw [if_neg (by decide : ¬Odd (1+3))]
  let L := max Lg Lv
  let R0 := max 1 (max Rg (max Rv Rp))
  have hR0 : 1≤R0 := le_max_left _ _
  have hRg0 : Rg≤R0 := (le_max_left _ _).trans (le_max_right _ _)
  have hRv0 : Rv≤R0 := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hRp0 : Rp≤R0 := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hV' (x : ℝ) (hx : R0<x) :
      DifferentiableAt ℂ V (x:ℂ) ∧ DifferentiableAt ℂ (deriv V) (x:ℂ) ∧
      (∀ n : ℤ,deriv (deriv V) (x:ℂ) n+((n:ℂ)^2-1)*V (x:ℂ) n= -innerNonlinear d (V (x:ℂ)) n) ∧
      ‖V (x:ℂ)-(e⁻¹*(x:ℂ)⁻¹) • leadWiener‖≤L/x^3 ∧
      ‖deriv V (x:ℂ)- (-(e⁻¹*((x:ℂ)^2)⁻¹)) • leadWiener‖≤L/x^4 := by
    have h := hV e he x (hRv0.trans_lt hx)
    have hx0 := zero_lt_one.trans (hR0.trans_lt hx)
    exact ⟨h.1,h.2.1,h.2.2.1,
      h.2.2.2.1.trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)),
      h.2.2.2.2.trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))⟩
  have hW' (x : ℝ) (hx : R0<x) :
      DifferentiableAt ℂ W (x:ℂ) ∧ DifferentiableAt ℂ (deriv W) (x:ℂ) ∧
      (∀ n : ℤ,deriv (deriv W) (x:ℂ) n+((n:ℂ)^2-1)*W (x:ℂ) n= -innerNonlinear d (W (x:ℂ)) n) ∧
      ‖W (x:ℂ)-(e⁻¹*(x:ℂ)⁻¹) • leadWiener‖≤L/x^3 ∧
      ‖deriv W (x:ℂ)- (-(e⁻¹*((x:ℂ)^2)⁻¹)) • leadWiener‖≤L/x^4 := by
    have h := hW x (hRg0.trans_lt hx)
    have hx0 := zero_lt_one.trans (hR0.trans_lt hx)
    exact ⟨h.1,h.2.1,h.2.2.1,
      h.2.2.2.1.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)),
      h.2.2.2.2.1.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))⟩
  have hWpar (x : ℝ) (hx : R0<x) :
      (∀ n : ℤ,n%2≠1→W (x:ℂ) n=0) ∧ (∀ n : ℤ,W (x:ℂ) (-n)= -W (x:ℂ) n) :=
    (hW x (hRg0.trans_lt hx)).2.2.2.2.2
  obtain ⟨Re,hRe,hEq⟩ := physical_complex_tail_matching d V W e A L R0
    (zero_le_one.trans hA) (hLg.trans (le_max_left _ _)) hR0 he hcoef h0 h1 hV' hW'
    (fun x hx=>hVp e he x (hRp0.trans_lt hx)) hWpar
  let η := min 1 (e*p).re
  have hη : 0<η := lt_min zero_lt_one hep
  have hη1 : η≤1 := min_le_left _ _
  have hηp : η≤(e*p).re := min_le_right _ _
  have hηim : η≤|p.im| := by
    rcases he with rfl|rfl <;> simp [Complex.mul_re] at hηp <;>
      exact hηp.trans (by first | exact neg_le_abs _ | exact le_abs_self _)
  have hp0 : ‖-e‖=1 := by rcases he with rfl|rfl <;> simp
  have hb : (η≤(-e).im ∧ η≤p.im) ∨ ((-e).im≤ -η ∧ p.im≤ -η) := by
    rcases he with rfl|rfl
    · right
      simp [Complex.mul_re] at hηp
      simp;constructor <;> linarith
    · left
      simp [Complex.mul_re] at hηp
      simp;exact ⟨hη1,hηp⟩
  obtain ⟨N,hN,hglue⟩ := actual_borel_laplace_same_bank_glue c C q hc3 hC hq hc η hη
  obtain ⟨N',hN',hODE⟩ := actual_laplace_inner_equation c C q hc3 hC hq hc η hη
  let R1 := max Re (max N (N/(e*p).re))
  have hEqP (x : ℝ) (hx : R1<x) : actualBorelLaplaceRay U p (e*(x:ℂ))=G (e*(x:ℂ)) := by
    have hE := hEq x ((le_max_left _ _).trans_lt hx)
    have hw : (e*(x:ℂ))*(-e)=(x:ℂ) := by
      have he2 : e^2= -1 := by rcases he with rfl|rfl <;> simp [Complex.I_sq]
      rw [show e*(x:ℂ)*(-e)= -(e^2)*(x:ℂ) by ring,he2]
      simp
    have hpR : ((e*(x:ℂ))*p).re=x*(e*p).re := by
      rw [show e*(x:ℂ)*p=(e*p)*(x:ℂ) by ring]
      simp [Complex.mul_re,mul_comm]
    have hhN : N<x := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hx
    have hhP : N/(e*p).re<x := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hx
    have hmin : N<min ((e*(x:ℂ))*(-e)).re ((e*(x:ℂ))*p).re := by
      rw [hw,Complex.ofReal_re,hpR]
      exact lt_min hhN ((div_lt_iff₀ hep).1 hhP)
    have hg := hglue (-e) p (e*(x:ℂ)) hp0 hp hb hmin
    change actualBorelLaplaceRay U (-e) (e*(x:ℂ))=G (e*(x:ℂ)) at hE
    exact hg.symm.trans hE
  have hAn : AnalyticOnNhd ℂ (fun z=>actualBorelLaplaceRay U p z) (inwardLaplaceDomain p N') := by
    apply DifferentiableOn.analyticOnNhd _ (inwardLaplaceDomain_open_convex p N').1
    intro z hz
    exact (hODE p z hp hηim hz).1.differentiableWithinAt
  exact ggsz_bank_analytic_matching (fun z=>actualBorelLaplaceRay U p z) G e p T κ N' R1
    he hT hκ hN'.le hpr hep hAn hGa hEqP

end KGActual
#print axioms KGActual.actual_canonical_matches_ggsz_profile
