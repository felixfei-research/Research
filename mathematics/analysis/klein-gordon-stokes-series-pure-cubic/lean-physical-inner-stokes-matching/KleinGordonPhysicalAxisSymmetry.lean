import KleinGordonPhysicalAxisBorelSolution

open Set Filter MeasureTheory
open scoped ENNReal NNReal BigOperators
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 1800000

theorem actual_imaginary_axis_sine (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j)
    (e : ℂ) (he : e=Complex.I ∨ e= -Complex.I) (t : ℝ) (ht : 0<t) :
    let U := diskExtendedBorel c C q hc3 hC hq hc
    let p := (t:ℂ)*(-e)
    (∀ n : ℤ,n%2≠1→U p n=0) ∧ (∀ n : ℤ,U p (-n)= -U p n) := by
  let U := diskExtendedBorel c C q hc3 hC hq hc
  let p := (t:ℂ)*(-e)
  have hpim : p.im≠0 := by
    unfold p
    rcases he with rfl|rfl <;> simp [Complex.mul_im,ht.ne',neg_ne_zero]
  have hp : p∈FirstOpenDomain := Or.inl hpim
  have hp0 : p≠0 := by intro h;apply hpim;rw [h];rfl
  have hpar := actual_domain_field_odd c C q hc3 hC hq hc p hp hp0
  refine ⟨hpar,?_⟩
  intro n
  by_cases hn : n%2=1
  · have hp2 : p^2= -((t:ℂ)^2) := by
      unfold p
      rw [mul_pow,neg_sq]
      rcases he with rfl|rfl <;> simp [Complex.I_sq]
    have hnq : (1:ℝ)≤(n:ℝ)^2 := by
      have h : n≤ -1 ∨ 1≤n := by omega
      rcases h with h|h
      · have h' : (n:ℝ)≤ -1 := by exact_mod_cast h
        nlinarith
      · have h' : (1:ℝ)≤n := by exact_mod_cast h
        nlinarith
    have hden : p^2-((n:ℂ)^2-1)≠0 := by
      rw [hp2]
      intro hz
      have hreal : -(t^2)-((n:ℝ)^2-1)=0 := by
        have hh := congrArg Complex.re hz
        simpa [pow_two,Complex.mul_re] using hh
      nlinarith
    have he1 := actual_domain_mode_eq c C q hc3 hC hq hc p hp hp0 n
    have he2 := actual_domain_mode_eq c C q hc3 hC hq hc p hp hp0 (-n)
    have hs := (actual_source_sine_and_even c C q hc3 hC hq hc p hp).1 n
    dsimp only at he1 he2 hs
    push_cast at he2
    rw [neg_sq,hs,←he1,←mul_neg] at he2
    exact mul_left_cancel₀ hden he2
  · rw [hpar n hn,hpar (-n) (by omega),neg_zero]

theorem wiener_integral_sine_parity (g : ℝ→Wiener) (hi : IntegrableOn g (Ioi (0:ℝ)))
    (hg : ∀ t>0,(∀ n : ℤ,n%2≠1→g t n=0) ∧ (∀ n : ℤ,g t (-n)= -g t n)) :
    let V := ∫ t in Ioi (0:ℝ),g t
    (∀ n : ℤ,n%2≠1→V n=0) ∧ (∀ n : ℤ,V (-n)= -V n) := by
  dsimp only
  have hI (n : ℤ) : (∫ t in Ioi (0:ℝ),g t) n=∫ t in Ioi (0:ℝ),g t n := by
    change wienerCoordinate n (∫ t in Ioi (0:ℝ),g t)=_
    exact ((wienerCoordinate n).integral_comp_comm hi).symm
  constructor
  · intro n hn
    rw [hI]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
    exact (hg t ht).1 n hn
  · intro n
    rw [hI,hI,←integral_neg]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
    exact (hg t ht).2 n

/-- Actual physical real-axis Borel solution has exactly the original odd
sine Fourier symmetry, carried through the true Bochner integral. -/
theorem actual_physical_axis_parity (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) :
    let U := diskExtendedBorel c C q hc3 hC hq hc
    ∃ R : ℝ,0<R ∧ ∀ e : ℂ,e=Complex.I ∨ e= -Complex.I→∀ x : ℝ,R<x→
      let V := physicalAxisBorel U e (x:ℂ)
      (∀ n : ℤ,n%2≠1→V n=0) ∧ (∀ n : ℤ,V (-n)= -V n) := by
  let U := diskExtendedBorel c C q hc3 hC hq hc
  change ∃ R : ℝ,0<R ∧ ∀ e : ℂ,e=Complex.I ∨ e= -Complex.I→∀ x : ℝ,R<x→
      let V := physicalAxisBorel U e (x:ℂ)
      (∀ n : ℤ,n%2≠1→V n=0) ∧ (∀ n : ℤ,V (-n)= -V n)
  obtain ⟨B,R,hB,hR,htail⟩ := actual_borel_laplace_tail c C q hc3 hC hq hc 1 zero_lt_one
  refine ⟨R,hR,?_⟩
  intro e he x hx
  let p := -e
  let z := e*(x:ℂ)
  have hp : ‖p‖=1 := by unfold p;rcases he with rfl|rfl <;> simp
  have hpi : 1≤|p.im| := by unfold p;rcases he with rfl|rfl <;> simp
  have hre : (z*p).re=x := by
    unfold z p
    have he2 : e^2= -1 := by rcases he with rfl|rfl <;> simp [Complex.I_sq]
    rw [show e*(x:ℂ)*(-e)= -(e^2)*(x:ℂ) by ring,he2]
    simp
  have hi : IntegrableOn (rayLaplaceIntegrand U p z) (Ioi (0:ℝ)) :=
    (htail p z hp hpi (by rw [hre];exact hx)).1
  dsimp only [physicalAxisBorel,actualBorelLaplaceRay]
  refine wiener_integral_sine_parity (rayLaplaceIntegrand U p z) hi ?_
  intro t ht
  have hpv : (∀ n : ℤ,n%2≠1→U ((t:ℂ)*p) n=0) ∧
      (∀ n : ℤ,U ((t:ℂ)*p) (-n)= -U ((t:ℂ)*p) n) :=
    actual_imaginary_axis_sine c C q hc3 hC hq hc e he t ht
  constructor
  · intro n hn
    change Complex.exp (-z*((t:ℂ)*p))*(p*U ((t:ℂ)*p) n)=0
    rw [hpv.1 n hn,mul_zero,mul_zero]
  · intro n
    change Complex.exp (-z*((t:ℂ)*p))*(p*U ((t:ℂ)*p) (-n))=
      -(Complex.exp (-z*((t:ℂ)*p))*(p*U ((t:ℂ)*p) n))
    rw [hpv.2 n]
    ring

end KGActual
#print axioms KGActual.actual_imaginary_axis_sine
#print axioms KGActual.actual_physical_axis_parity
