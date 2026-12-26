import KleinGordonSineSourceSymmetry

open scoped ENNReal NNReal
open Set Filter
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 1500000

noncomputable def thirdSineVector : Wiener :=
  toWiener (AddMonoidAlgebra.single 3 (-Complex.I/2) + AddMonoidAlgebra.single (-3) (Complex.I/2))

noncomputable def thirdSineCoefficient (v : Wiener) : ℂ := (2*Complex.I)*v 3

theorem third_projection_is_sine (v : Wiener) (hv : v (-3)= -v 3) :
    thirdResonantProjection v=thirdSineCoefficient v • thirdSineVector := by
  apply Subtype.ext
  funext n
  change thirdResonantProjection v n=(thirdSineCoefficient v • thirdSineVector) n
  rw [thirdResonantProjection_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  unfold thirdSineCoefficient thirdSineVector
  rw [toWiener_apply]
  by_cases h : n=3
  · subst n
    simp [AddMonoidAlgebra.single_apply]
    calc
      v 3 = ((2*Complex.I)*v 3)*(-Complex.I/2) := by
        ring_nf
        rw [Complex.I_sq]
        ring
      _ = _ := by ring
  · by_cases hn : n= -3
    · subst n
      rw [hv]
      simp [AddMonoidAlgebra.single_apply]
      calc
        -v 3 = ((2*Complex.I)*v 3)*(Complex.I/2) := by
          ring_nf
          rw [Complex.I_sq]
          ring
        _ = _ := by ring
    · simp [h,hn,AddMonoidAlgebra.single_apply,Ne.symm h,Ne.symm hn]

theorem actual_common_limit_sine (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j)
    (Gμ : Wiener) (hG : Tendsto (nonlinearAnalyticSource c (diskExtendedBorel c C q hc3 hC hq hc))
      (nhdsWithin (firstOddResonance:ℂ) {p:ℂ | (firstOddResonance:ℂ)-p∈Complex.slitPlane}) (nhds Gμ)) :
    ∀ n:ℤ,Gμ (-n)= -Gμ n := by
  let G := nonlinearAnalyticSource c (diskExtendedBorel c C q hc3 hC hq hc)
  let μ : ℂ := (firstOddResonance:ℂ)
  let p : ℝ→ℂ := fun x=>((firstOddResonance-Real.exp x:ℝ):ℂ)
  have hp : Tendsto p atBot (nhdsWithin μ {z:ℂ | μ-z∈Complex.slitPlane}) := by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨Complex.continuous_ofReal.continuousAt.tendsto.comp (by simpa using Real.tendsto_exp_atBot.const_sub firstOddResonance),?_⟩
    filter_upwards with x
    change μ-((firstOddResonance-Real.exp x:ℝ):ℂ)∈Complex.slitPlane
    rw [Complex.ofReal_sub,show μ-(μ-(Real.exp x:ℂ))=(Real.exp x:ℂ) by ring]
    exact Complex.ofReal_mem_slitPlane.mpr (Real.exp_pos _)
  have hpD : ∀ᶠ x in atBot,p x∈FirstOpenDomain := by
    filter_upwards [eventually_le_atBot (0:ℝ)] with x hx
    right
    change ‖((firstOddResonance-Real.exp x:ℝ):ℂ)‖<firstOddResonance
    have he : Real.exp x≤1 := by simpa using Real.exp_le_exp.mpr hx
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith [firstOddResonance_range.1])]
    linarith [Real.exp_pos x]
  have hT := hG.comp hp
  intro n
  have h1 : Tendsto (fun x=>G (p x) (-n)) atBot (nhds (Gμ (-n))) :=
    (wienerCoordinate (-n)).continuous.continuousAt.tendsto.comp hT
  have h2 : Tendsto (fun x=> -G (p x) n) atBot (nhds (-Gμ n)) :=
    ((wienerCoordinate n).continuous.continuousAt.tendsto.comp hT).neg
  have he : (fun x=>G (p x) (-n)) =ᶠ[atBot] (fun x=> -G (p x) n) := by
    filter_upwards [hpD] with x hx
    exact (actual_source_sine_and_even c C q hc3 hC hq hc (p x) hx).1 n
  exact tendsto_nhds_unique h1 (h2.congr' he.symm)

theorem actual_lateral_jump_third_sine (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) :
    let U := diskExtendedBorel c C q hc3 hC hq hc
    let G := nonlinearAnalyticSource c U
    let μ : ℂ := (firstOddResonance:ℂ)
    ∃ Gμ : Wiener, Tendsto G (nhdsWithin μ {p:ℂ | μ-p∈Complex.slitPlane}) (nhds Gμ) ∧
      ∃ r0 : ℝ,0<r0 ∧ r0<1/2 ∧ ∀ x Y : ℝ,0<x→0<Y→x+Y<r0→
        let wPlus := μ+(x:ℂ)+Complex.I*(Y:ℂ)
        let wMinus := μ+(x:ℂ)-Complex.I*(Y:ℂ)
        let T := ‖wPlus‖
        let pPlus := (T:ℂ)⁻¹*wPlus
        let pMinus := (T:ℂ)⁻¹*wMinus
        Tendsto (fun r:ℝ=>Complex.exp ((r:ℂ)*μ) •
          (actualBorelLaplaceRay U pPlus (r:ℂ)-actualBorelLaplaceRay U pMinus (r:ℂ)))
          atTop (nhds (((-(Real.pi:ℂ)*Complex.I)/μ*thirdSineCoefficient Gμ) • thirdSineVector)) := by
  let μ : ℂ := (firstOddResonance:ℂ)
  obtain ⟨Gμ,hG,r0,hr0,hr01,H⟩ := actual_infinite_lateral_borel_jump c C q hc3 hC hq hc
  have hS := third_projection_is_sine Gμ (actual_common_limit_sine c C q hc3 hC hq hc Gμ hG 3)
  refine ⟨Gμ,hG,r0,hr0,hr01,?_⟩
  intro x Y hx hY hxy
  have h := H x Y hx hY hxy
  rw [hS,smul_smul,smul_smul] at h
  have hμ : μ≠0 := by unfold μ; exact_mod_cast (show firstOddResonance≠0 by linarith [firstOddResonance_range.1])
  have he : ((-(2*Real.pi:ℝ):ℂ)*Complex.I)*(2*μ)⁻¹*thirdSineCoefficient Gμ=
      (-(Real.pi:ℂ)*Complex.I)/μ*thirdSineCoefficient Gμ := by
    push_cast
    field_simp [hμ] <;> ring
  dsimp [μ] at he
  rw [he] at h
  exact h

end KGActual
#print axioms KGActual.third_projection_is_sine
#print axioms KGActual.actual_lateral_jump_third_sine
