import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Set Filter
open scoped Topology
namespace MZResidue

/-- A nonzero scalar coefficient of an accretive principal part on the
right half-plane can only have order one and is strictly positive real. -/
theorem angular_positive_pole {m : ℕ} (hm : 1≤m) (b : ℂ) (hb : b≠0)
    (h : ∀ θ : ℝ, θ ∈ Ioo (-(Real.pi/2)) (Real.pi/2) →
      0 ≤ b.re*Real.cos ((m:ℝ)*θ) + b.im*Real.sin ((m:ℝ)*θ)) :
    m=1 ∧ b.im=0 ∧ 0<b.re := by
  let F (θ : ℝ) := b.re*Real.cos ((m:ℝ)*θ) + b.im*Real.sin ((m:ℝ)*θ)
  have hF : Continuous F := by unfold F; fun_prop
  have hclosed : IsClosed {θ : ℝ | 0≤F θ} := isClosed_le continuous_const hF
  have hc : Icc (-(Real.pi/2)) (Real.pi/2) ⊆ {θ : ℝ | 0≤F θ} := by
    rw [←closure_Ioo (ne_of_lt (by linarith [Real.pi_pos] : -(Real.pi/2)<Real.pi/2))]
    exact closure_minimal h hclosed
  have hm' : (1:ℝ)≤m := by exact_mod_cast hm
  have hmp : (0:ℝ)<m := by linarith
  have hre : 0≤b.re := by
    simpa [F] using (hc (show (0:ℝ) ∈ Icc (-(Real.pi/2)) (Real.pi/2) from
      ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩))
  let θ : ℝ := (Real.pi/2)/(m:ℝ)
  have hθ0 : 0≤θ := by dsimp [θ]; positivity
  have hθ : θ≤Real.pi/2 := by
    apply (div_le_iff₀ hmp).mpr
    nlinarith [Real.pi_pos]
  have harg : (m:ℝ)*θ = Real.pi/2 := by dsimp [θ]; field_simp
  have hi₁ := hc (show θ ∈ Icc (-(Real.pi/2)) (Real.pi/2) from
    ⟨by linarith [Real.pi_pos], hθ⟩)
  have hi₂ := hc (show -θ ∈ Icc (-(Real.pi/2)) (Real.pi/2) from
    ⟨by linarith,by linarith [Real.pi_pos]⟩)
  change 0≤F θ at hi₁
  change 0≤F (-θ) at hi₂
  simp only [F,harg,Real.cos_pi_div_two,Real.sin_pi_div_two,mul_zero,mul_one,zero_add] at hi₁
  simp only [F,mul_neg,harg,Real.cos_neg,Real.sin_neg,Real.cos_pi_div_two,Real.sin_pi_div_two,
    mul_zero,mul_neg,mul_one,zero_add] at hi₂
  have him : b.im=0 := by linarith
  have hpos : 0<b.re := lt_of_le_of_ne hre (fun hz => hb (Complex.ext hz.symm him))
  refine ⟨?_,him,hpos⟩
  by_contra! hne
  have h₂ : (2:ℝ)≤m := by exact_mod_cast (show 2≤m by omega)
  let ϕ := Real.pi/(m:ℝ)
  have hϕ : ϕ∈Icc (-(Real.pi/2)) (Real.pi/2) := by
    constructor
    · have hp : 0<ϕ := by dsimp [ϕ]; positivity
      linarith [Real.pi_pos]
    · apply (div_le_iff₀ hmp).mpr
      nlinarith [Real.pi_pos]
  have hp := hc hϕ
  change 0≤F ϕ at hp
  have harg' : (m:ℝ)*ϕ = Real.pi := by dsimp [ϕ]; field_simp
  simp only [F,harg',Real.cos_pi,Real.sin_pi,mul_neg,mul_one,mul_zero,add_zero] at hp
  linarith

/-- Apply the angular test to a scalar pairing of the actual principal
part of an accretive symbol, using its stated punctured identity. -/
theorem scalar_principal_order {m : ℕ} (hm : 1≤m) (F B : ℂ → ℂ)
    (hB : ContinuousAt B 0) (hb : B 0≠0)
    (hF : ∀ z, 0<z.re → 0≤(F z).re)
    (hfac : ∀ᶠ z : ℂ in 𝓝[≠] 0, F z = z^(-(m:ℤ))*B z) :
    m=1 ∧ (B 0).im=0 ∧ 0<(B 0).re := by
  apply angular_positive_pole hm (B 0) hb
  intro θ hθ
  let ξ := Complex.exp ((θ:ℂ)*Complex.I)
  have hξcos : ξ.re=Real.cos θ := by simp [ξ,Complex.exp_mul_I,Complex.cos_ofReal_re]
  have hξ : 0<ξ.re := by rw [hξcos]; exact Real.cos_pos_of_mem_Ioo hθ
  have hnξ : ξ≠0 := fun h => by simp [h] at hξ
  let Z := fun t : ℝ => (t:ℂ)*ξ
  have hZ : Tendsto Z (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hc : Continuous Z := Complex.continuous_ofReal.mul continuous_const
    have hh := (hc.continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)).tendsto
    simpa [Z] using hh
  have hZne : Tendsto Z (𝓝[>] (0:ℝ)) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨hZ,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0<t := ht
    exact mul_ne_zero (by exact_mod_cast ht'.ne') hnξ
  have hbLim : Tendsto (fun t => (ξ^(-(m:ℤ))*B (Z t)).re) (𝓝[>] (0:ℝ))
      (𝓝 ((ξ^(-(m:ℤ))*B 0).re)) :=
    Complex.continuous_re.continuousAt.tendsto.comp (tendsto_const_nhds.mul (hB.tendsto.comp hZ))
  have nonneg : 0≤(ξ^(-(m:ℤ))*B 0).re := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hbLim
    filter_upwards [hZne.eventually hfac,self_mem_nhdsWithin] with t hFt ht
    have ht' : 0<t := ht
    have hZre : (Z t).re=t*ξ.re := by simp [Z,Complex.mul_re]
    have hZpos : 0<(Z t).re := by rw [hZre]; exact mul_pos ht' hξ
    have ht0 : (t:ℂ)≠0 := by exact_mod_cast ht'.ne'
    have hc : ((t:ℂ)^m)*(F (Z t)) = ξ^(-(m:ℤ))*B (Z t) := by
      rw [hFt]
      simp only [Z,mul_zpow,zpow_neg,zpow_natCast,mul_pow]
      rw [mul_inv_rev]
      field_simp
    rw [←hc,←Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,zero_mul,sub_zero]
    exact mul_nonneg (pow_nonneg ht'.le _) (hF _ hZpos)
  let u : ℝ := (m:ℝ)*θ
  have htform : ξ^(-(m:ℤ)) = Complex.exp (((-u:ℝ):ℂ)*Complex.I) := by
    unfold ξ u
    rw [← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  rw [htform,Complex.exp_mul_I] at nonneg
  simp only [Complex.mul_re,Complex.add_re,Complex.add_im,Complex.mul_im,Complex.I_re,Complex.I_im,
    Complex.cos_ofReal_re,Complex.cos_ofReal_im,Complex.sin_ofReal_re,Complex.sin_ofReal_im,
    Real.cos_neg,Real.sin_neg,mul_zero,zero_mul,mul_one,zero_sub,zero_add,sub_zero,add_zero] at nonneg
  change 0 ≤ (B 0).re * Real.cos u + (B 0).im * Real.sin u
  convert nonneg using 1 <;> ring

end MZResidue
