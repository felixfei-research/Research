import KleinGordonLaplaceLaurentBounds

open scoped ENNReal NNReal
open Set Filter MeasureTheory
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 1600000

noncomputable def physicalAxisBorel (U : ℂ→Wiener) (e : ℂ) (w : ℂ) : Wiener :=
  actualBorelLaplaceRay U (-e) (e*w)

/-- On the positive real parameter x, the two canonical Borel solutions in
the original physical inner coordinate are the stable-axis branch e=i
and unstable-axis branch e=−i (physical point −x). They solve the original
oscillatory inner equation and possess the prescribed leading term and its
derivative with rigorous error bounds. These are not yet the named GGSZ
solutions; the decay uniqueness argument is separate. -/
theorem actual_physical_axis_borel_solutions (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) :
    let U := diskExtendedBorel c C q hc3 hC hq hc
    ∃ R L : ℝ,0<R ∧ 0≤L ∧ ∀ e : ℂ,e=Complex.I ∨ e= -Complex.I→∀ x : ℝ,R<x→
      let Φ := physicalAxisBorel U e
      DifferentiableAt ℂ Φ (x:ℂ) ∧ DifferentiableAt ℂ (deriv Φ) (x:ℂ) ∧
      (∀ n : ℤ,deriv (deriv Φ) (x:ℂ) n+((n:ℂ)^2-1)*Φ (x:ℂ) n=
        -innerNonlinear (shiftedOddCoefficient c) (Φ (x:ℂ)) n) ∧
      ‖Φ (x:ℂ)-(e⁻¹*(x:ℂ)⁻¹) • leadWiener‖≤L/x^3 ∧
      ‖deriv Φ (x:ℂ)- (-(e⁻¹*((x:ℂ)^2)⁻¹)) • leadWiener‖≤L/x^4 := by
  let U := diskExtendedBorel c C q hc3 hC hq hc
  obtain ⟨N,hN,hODE⟩ := actual_laplace_inner_equation c C q hc3 hC hq hc 1 zero_lt_one
  obtain ⟨L,N',hL,hN',hAsym⟩ := actual_laplace_laurent_bounds c C q hc3 hC hq hc 1 zero_lt_one
  let R := max N N'
  refine ⟨R,L,hN.trans_le (le_max_left _ _),hL,?_⟩
  intro e he x hx
  let Φ := physicalAxisBorel U e
  let V := fun z=>actualBorelLaplaceRay U (-e) z
  have he2 : e^2= -1 := by rcases he with rfl|rfl <;> simp [Complex.I_sq]
  have heNorm : ‖e‖=1 := by rcases he with rfl|rfl <;> simp
  have hp : ‖-e‖=1 := by rw [norm_neg,heNorm]
  have hpi : 1≤|(-e).im| := by rcases he with rfl|rfl <;> simp
  have he0 : e≠0 := norm_ne_zero_iff.mp (by rw [heNorm];norm_num)
  have hx0 : 0<x := (hN.trans_le (le_max_left _ _)).trans hx
  have hxne : (x:ℂ)≠0 := by exact_mod_cast hx0.ne'
  have hexp (w : ℂ) : (e*w)*(-e)=w := by
    rw [show e*w*(-e)=-(e^2)*w by ring,he2]
    simp
  have hRe : ((e*(x:ℂ))*(-e)).re=x := by rw [hexp,Complex.ofReal_re]
  have hz : N<((e*(x:ℂ))*(-e)).re := by rw [hRe];exact (le_max_left _ _).trans_lt hx
  have hz' : N'<((e*(x:ℂ))*(-e)).re := by rw [hRe];exact (le_max_right _ _).trans_lt hx
  obtain ⟨hV,hV',hSeq⟩ := hODE (-e) (e*(x:ℂ)) hp hpi hz
  have hmul (w:ℂ) : HasDerivAt (fun y:ℂ=>e*y) e w := by simpa using (hasDerivAt_id w).const_mul e
  have hΦ : HasDerivAt Φ (e • deriv V (e*(x:ℂ))) (x:ℂ) :=
    hV.hasDerivAt.scomp (x:ℂ) (hmul (x:ℂ))
  have hEv : (fun w:ℂ=> e • deriv V (e*w))=ᶠ[nhds (x:ℂ)] deriv Φ := by
    have hnear : ∀ᶠ w : ℂ in nhds (x:ℂ),N< w.re := 
      Complex.continuous_re.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds (by simpa using (le_max_left N N').trans_lt hx))
    filter_upwards [hnear] with w hw
    have hVw := (hODE (-e) (e*w) hp hpi (by rw [hexp];exact hw)).1
    have hD : HasDerivAt Φ (e • deriv V (e*w)) w :=
      hVw.hasDerivAt.scomp w (hmul w)
    exact hD.deriv.symm
  have hΦ2 : HasDerivAt (deriv Φ) ((e^2) • deriv (deriv V) (e*(x:ℂ))) (x:ℂ) := by
    have h := (hV'.hasDerivAt.scomp (x:ℂ) (hmul (x:ℂ))).const_smul e
    have hh : HasDerivAt (fun w:ℂ=>e • deriv V (e*w)) ((e^2) • deriv (deriv V) (e*(x:ℂ))) (x:ℂ) := by
      simpa only [smul_smul,pow_two] using h
    exact hh.congr_of_eventuallyEq hEv.symm
  refine ⟨hΦ.differentiableAt,hΦ2.differentiableAt,?_,?_⟩
  · intro n
    rw [hΦ2.deriv,he2]
    change (-1:ℂ)*deriv (deriv V) (e*(x:ℂ)) n+((n:ℂ)^2-1)*V (e*(x:ℂ)) n=
      -innerNonlinear (shiftedOddCoefficient c) (V (e*(x:ℂ))) n
    linear_combination -(hSeq n)
  · obtain ⟨hA,hB⟩ := hAsym (-e) (e*(x:ℂ)) hp hpi hz'
    constructor
    · change ‖V (e*(x:ℂ))-(e⁻¹*(x:ℂ)⁻¹) • leadWiener‖≤L/x^3
      simpa only [mul_inv_rev,mul_comm, hRe] using hA
    · rw [hΦ.deriv]
      have hh : e • deriv V (e*(x:ℂ))-(-(e⁻¹*((x:ℂ)^2)⁻¹)) • leadWiener=
        e • (deriv V (e*(x:ℂ))-(-((e*(x:ℂ))^2)⁻¹) • leadWiener) := by
        rw [smul_sub,smul_smul]
        congr 1
        congr 1
        field_simp [he0,hxne]
      rw [hh,norm_smul,heNorm,one_mul]
      simpa only [hRe] using hB

end KGActual
#print axioms KGActual.actual_physical_axis_borel_solutions
