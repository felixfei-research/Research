import KleinGordonAbsoluteStokesSeries
import KleinGordonThirdSineJump

open scoped ENNReal NNReal
open Set Filter Finset
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 1200000

/-- The coefficient of the full third sine forcing F₃=−N(φ) in the
original inverse-z normalization φ(z)=v(iz), formed from the exact unique
formal normalized inverse Borel series. -/
noncomputable def physicalBetaThird (c : ℕ→ℂ) (l : ℕ) : ℂ :=
  -((Complex.I^l)⁻¹ * ((2*Complex.I)*
    (Formal.sourceCoeff (fun j=>scalarFourier (c j)) (inverseBorel (constructedBorel c)) l) 3))

noncomputable def actualSourceThirdCoeff (c : ℕ→ℂ) (m : ℕ) : ℂ :=
  (2*Complex.I)*borelSource c (constructedBorel c) m 3

theorem actual_source_third_factorial (c : ℕ→ℂ) (m : ℕ) :
    actualSourceThirdCoeff c m=
      (2*Complex.I)*(1/(m.factorial:ℂ))*
      (Formal.sourceCoeff (fun j=>scalarFourier (c j)) (inverseBorel (constructedBorel c)) (m+1)) 3 := by
  unfold actualSourceThirdCoeff
  have h := borelSource_exact c (inverseBorel (constructedBorel c))
    (inverseBorel_zero (constructedBorel c)) m
  rw [borel_inverseBorel] at h
  rw [h,scalarFourier_apply_mul]
  ring

/-- Exact termwise sign, factorial and sine normalization of the manuscript
Stokes series. Index m is the Borel Taylor degree, l=m+1. -/
theorem stokes_third_term_exact (c : ℕ→ℂ) (m : ℕ) (hm : 1≤m) :
    -(Real.pi:ℂ)*(Complex.I^m) * (firstOddResonance:ℂ)^(m-1) /
        (m.factorial:ℂ)*physicalBetaThird c (m+1) =
      (-(Real.pi:ℂ)*Complex.I)/(firstOddResonance:ℂ)*
        ((firstOddResonance:ℂ)^m*actualSourceThirdCoeff c m) := by
  let μ : ℂ := (firstOddResonance:ℂ)
  have hμ : μ≠0 := by unfold μ;exact_mod_cast (show firstOddResonance≠0 by linarith [firstOddResonance_range.1])
  have hm0 : (m.factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hi : Complex.I^m≠0 := pow_ne_zero _ Complex.I_ne_zero
  have hI : Complex.I*Complex.I= -1 := Complex.I_mul_I
  have he : μ^m=μ^(m-1)*μ := by rw [←pow_succ,show m-1+1=m by omega]
  unfold physicalBetaThird
  rw [actual_source_third_factorial,pow_succ,show (firstOddResonance:ℂ)^m=μ^m by rfl,he]
  change -↑Real.pi * Complex.I^m * μ^(m-1) / ↑m.factorial *
    -( (Complex.I^m*Complex.I)⁻¹ * ((2*Complex.I)*
      (Formal.sourceCoeff (fun j=>scalarFourier (c j)) (inverseBorel (constructedBorel c)) (m+1)) 3)) =
    -↑Real.pi*Complex.I/μ*(μ^(m-1)*μ*((2*Complex.I)*(1/↑m.factorial)*
      (Formal.sourceCoeff (fun j=>scalarFourier (c j)) (inverseBorel (constructedBorel c)) (m+1)) 3))
  field_simp [hμ,hm0,hi,Complex.I_ne_zero]
  ring_nf
  rw [Complex.I_sq]
  ring

noncomputable def stokesThirdSeriesTerm (c : ℕ→ℂ) (k : ℕ) : ℂ :=
  -(Real.pi:ℂ)*(Complex.I^(k+2))*(firstOddResonance:ℂ)^(k+1)/
    ((k+2).factorial:ℂ)*physicalBetaThird c (k+3)

/-- The conjectured coefficient series with original inverse-z forcing,
sign, sine and factorial conventions converges absolutely to the actual
infinite lateral Borel-Laplace jump coefficient. The identification of
these lateral Borel solutions with the external named physical inner
solutions of GGSZ remains separate. -/
theorem actual_stokes_coefficient_series (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j)
    (Gμ : Wiener) (hG : Tendsto (nonlinearAnalyticSource c (diskExtendedBorel c C q hc3 hC hq hc))
      (nhdsWithin (firstOddResonance:ℂ) {p:ℂ | (firstOddResonance:ℂ)-p∈Complex.slitPlane}) (nhds Gμ)) :
    Summable (fun k=>‖stokesThirdSeriesTerm c k‖) ∧
    HasSum (stokesThirdSeriesTerm c)
      (((-(Real.pi:ℂ)*Complex.I)/(firstOddResonance:ℂ))*thirdSineCoefficient Gμ) := by
  let μ : ℂ := (firstOddResonance:ℂ)
  let S := fun m : ℕ=>μ^m*borelSource c (constructedBorel c) m 3
  let K := ((-(Real.pi:ℂ)*Complex.I)/μ)*(2*Complex.I)
  obtain ⟨hN,hS⟩ := actual_source_endpoint_absolute_series c C q hc3 hC hq hc 3 Gμ hG
  have h0 : S 0=0 := by simp [S,borelSource_initial_zero c _ 0 (by omega)]
  have h1 : S 1=0 := by simp [S,borelSource_initial_zero c _ 1 (by omega)]
  have ht : ∀ k,stokesThirdSeriesTerm c k=K*S (k+2) := by
    intro k
    unfold stokesThirdSeriesTerm
    rw [show k+3=k+2+1 by omega,show k+1=k+2-1 by omega,stokes_third_term_exact c (k+2) (by omega)]
    unfold K S actualSourceThirdCoeff
    ring
  have hs : Summable (fun k=>‖S (k+2)‖) := (summable_nat_add_iff 2).2 hN
  refine ⟨?_,?_⟩
  · simp_rw [ht,norm_mul]
    exact hs.mul_left _
  · have he := hS.summable.sum_add_tsum_nat_add 2
    rw [hS.tsum_eq] at he
    have hSum0 : (∑ k ∈ range 2,S k)=0 := by rw [sum_range_succ,sum_range_succ,sum_range_zero,h0,h1];ring
    rw [hSum0,zero_add] at he
    have h := hs.of_norm.hasSum.mul_left K
    rw [he] at h
    simp_rw [←ht] at h
    simpa only [K,thirdSineCoefficient,mul_assoc] using h

/-- The actual infinite lateral Borel-Laplace jump equals the absolutely
convergent, originally normalized Stokes coefficient series in the third
sine mode. This is the Borel-solution formula, not a theorem identifying
the external named inner solutions of GGSZ. -/
theorem actual_borel_lateral_stokes_series_formula (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) :
    let U := diskExtendedBorel c C q hc3 hC hq hc
    let μ : ℂ := (firstOddResonance:ℂ)
    Summable (fun k=>‖stokesThirdSeriesTerm c k‖) ∧
    ∃ r0 : ℝ,0<r0 ∧ r0<1/2 ∧ ∀ x Y : ℝ,0<x→0<Y→x+Y<r0→
      let wPlus := μ+(x:ℂ)+Complex.I*(Y:ℂ)
      let wMinus := μ+(x:ℂ)-Complex.I*(Y:ℂ)
      let T := ‖wPlus‖
      let pPlus := (T:ℂ)⁻¹*wPlus
      let pMinus := (T:ℂ)⁻¹*wMinus
      Tendsto (fun r:ℝ=>Complex.exp ((r:ℂ)*μ) •
        (actualBorelLaplaceRay U pPlus (r:ℂ)-actualBorelLaplaceRay U pMinus (r:ℂ)))
        atTop (nhds ((∑' k,stokesThirdSeriesTerm c k) • thirdSineVector)) := by
  obtain ⟨Gμ,hG,r0,hr0,hr01,H⟩ := actual_lateral_jump_third_sine c C q hc3 hC hq hc
  obtain ⟨hs,hEq⟩ := actual_stokes_coefficient_series c C q hc3 hC hq hc Gμ hG
  refine ⟨hs,r0,hr0,hr01,?_⟩
  intro x Y hx hY hxy
  rw [hEq.tsum_eq]
  exact H x Y hx hY hxy

end KGActual
#print axioms KGActual.stokes_third_term_exact
#print axioms KGActual.actual_stokes_coefficient_series

#print axioms KGActual.actual_borel_lateral_stokes_series_formula
