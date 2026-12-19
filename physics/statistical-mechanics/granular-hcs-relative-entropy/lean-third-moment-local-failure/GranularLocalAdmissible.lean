import GranularLocalSeed
open Filter Set MeasureTheory
open scoped Topology
namespace GranularLocal

theorem compact_seed_repaired_bounds (R : ℕ→ℝ) (hR : ∀ j,1≤R j) (hRt : Tendsto R atTop atTop)
    {g χ ρ₀ ρ₁ η : Vel→ℝ}
    {Qχ Q₀ Q₁ U_g U_η M ε : ℝ}
    (hG : ∀ v,0<g v) (hQχ : 0≤Qχ) (hQ₀ : 0≤Q₀) (hQ₁ : 0≤Q₁)
    (hg : ∀ v, g v≤U_g) (hUg : 0<U_g) (hUη : 0≤U_η)
    (hχ : ∀ v, |χ v|≤Qχ*g v)
    (h₀ : ∀ v, |ρ₀ v|≤Q₀*g v) (h₁ : ∀ v, |ρ₁ v|≤Q₁*g v)
    (hη : ∀ v, 0≤η v ∧ η v≤U_η)
    (hM : 0≤M) (hε : 0≤ε) (hsmall : ε*Qχ ≤ 1/4) :
    let U := 2*U_g+M*ε*U_η+1
    0<U ∧ (∀ v, (3/4)*g v ≤ (g+ε•χ) v ∧ (g+ε•χ) v≤U) ∧
    ∀ᶠ j in atTop, ∀ v, (1/2)*g v≤repairedTrial (g+ε•χ) ρ₀ ρ₁ η (R j) (M*ε) v ∧
      repairedTrial (g+ε•χ) ρ₀ ρ₁ η (R j) (M*ε) v≤U := by
  let U := 2*U_g+M*ε*U_η+1
  change 0<U ∧ _
  have hU : 0 < U := by dsimp [U]; positivity
  have hSeed v : (3/4)*g v ≤ (g+ε•χ) v ∧ (g+ε•χ) v≤(5/4)*g v := by
    have hp : |ε*χ v|≤(1/4)*g v := by
      rw [abs_mul,abs_of_nonneg hε]
      have hh := mul_le_mul_of_nonneg_left (hχ v) hε
      have hc := mul_le_mul_of_nonneg_right hsmall (hG v).le
      nlinarith only [hh,hc]
    rcases abs_le.mp hp with ⟨hl,hu⟩
    exact ⟨by change _ ≤ g v+ε*χ v; linarith,
      by change g v+ε*χ v ≤ _; linarith⟩
  refine ⟨hU,fun v => ⟨(hSeed v).1,(hSeed v).2.trans ?_⟩,?_⟩
  · dsimp [U]
    nlinarith only [hg v, (hG v).le, mul_nonneg (mul_nonneg hM hε) hUη]
  let a₀ j := γ₀ ρ₀ ρ₁ η (R j) (M*ε)
  let a₁ j := γ₁ ρ₀ ρ₁ η (R j) (M*ε)
  let F j := repairedTrial (g+ε•χ) ρ₀ ρ₁ η (R j) (M*ε)
  have hR0 (j) := zero_lt_one.trans_le (hR j)
  obtain ⟨ha₀,ha₁⟩ := repair_coefficients_vanish ρ₀ ρ₁ η (M*ε) R hR0 hRt
  have ht : Tendsto (fun j => |a₀ j| *Q₀+|a₁ j| *Q₁) atTop (𝓝 0) := by
    simpa using (ha₀.abs.mul_const Q₀).add (ha₁.abs.mul_const Q₁)
  filter_upwards [ht.eventually_lt_const (show (0:ℝ)<1/4 by norm_num)] with j hj
  intro v
  have hc : |a₀ j*ρ₀ v+a₁ j*ρ₁ v| ≤ (1/4)*g v := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have h₀' := mul_le_mul_of_nonneg_left (h₀ v) (abs_nonneg (a₀ j))
    have h₁' := mul_le_mul_of_nonneg_left (h₁ v) (abs_nonneg (a₁ j))
    have hh := mul_le_mul_of_nonneg_right hj.le (hG v).le
    nlinarith only [h₀',h₁',hh]
  have htη : 0 ≤ (M*ε/(R j)^3)*dilate (R j) η v ∧
      (M*ε/(R j)^3)*dilate (R j) η v ≤ M*ε*U_η := by
    let A := ((R j)^3)⁻¹
    have hA : 0≤A := inv_nonneg.mpr (pow_nonneg (hR0 j).le _)
    have hA' : A≤1 := (inv_le_one₀ (pow_pos (hR0 j) 3)).2 (one_le_pow₀ (hR j))
    have hηv := hη ((R j)⁻¹ • v)
    have hB : 0≤A*η ((R j)⁻¹ • v) ∧ A*η ((R j)⁻¹ • v)≤U_η :=
      ⟨mul_nonneg hA hηv.1,(mul_le_of_le_one_left hηv.1 hA').trans hηv.2⟩
    have hp : 0≤M*ε/(R j)^3 := div_nonneg (mul_nonneg hM hε) (pow_nonneg (hR0 j).le _)
    have hp' : M*ε/(R j)^3≤M*ε := by
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_right (mul_nonneg hM hε) hA'
    exact ⟨mul_nonneg hp hB.1,mul_le_mul hp' hB.2 hB.1 (mul_nonneg hM hε)⟩
  rw [abs_le] at hc
  have he : F j v = (g+ε•χ) v+(a₀ j*ρ₀ v+a₁ j*ρ₁ v)+(M*ε/(R j)^3)*dilate (R j) η v := by
    dsimp [F,repairedTrial,trial,core,a₀,a₁]
    ring
  change (1/2)*g v≤F j v ∧ F j v≤U
  rw [he]
  dsimp [U]
  have hs := hSeed v
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hs
  constructor <;> nlinarith only [hs.1,hs.2,hc.1,hc.2,htη.1,htη.2,hg v,hUg]
end GranularLocal
