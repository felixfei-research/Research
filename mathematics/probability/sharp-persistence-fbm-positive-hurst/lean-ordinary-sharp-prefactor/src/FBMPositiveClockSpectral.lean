import FBMClockMultiplicativeMode
import FBMPositiveCompactProjection
import FBMContinuousSpectralLift

/-!
The exact continuous-clock spectral step from a discrete rank-one
limit. The original full-state K₀ is a cutoff, not the identity.
Identify powers with K_{na} only for n≥1 and use an eventual equality.
-/

noncomputable section
open Set Filter
open scoped Topology

namespace PositiveHurstFBM

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "End" => (E →L[ℝ] E)

theorem realTime_rankOne_from_true_semigroup
    (K : ℝ → End) (φ : E →L[ℝ] ℝ) (ψ : E)
    {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hψNorm : φ ψ = 1) (hRight : K a ψ = r • ψ)
    (hContract : ∀ t ≥ 0, ‖K t‖ ≤ 1)
    (hSemi : ∀ s t, 0 ≤ s → 0 ≤ t → K (s+t) = (K s).comp (K t))
    (hPower : Tendsto (fun n : ℕ ↦ (((r⁻¹ : ℝ) • K a)^n : End)) atTop
      (𝓝 (positiveModeProjection φ ψ))) :
    let θ := -Real.log r/a
    0 ≤ θ ∧
      (∀ t ≥ 0, K t ψ = Real.exp (-θ*t) • ψ) ∧
      Tendsto (fun t : ℝ ↦ Real.exp (θ*t) • K t) atTop (𝓝 (positiveModeProjection φ ψ)) := by
  let S := (r⁻¹ : ℝ) • K a
  let P := positiveModeProjection φ ψ
  let c (t : ℝ) := φ (K t ψ)
  have hψ : ψ ≠ 0 := by
    intro hx
    rw [hx,map_zero] at hψNorm
    exact zero_ne_one hψNorm
  have hSF : S ψ = ψ := by
    change r⁻¹ • K a ψ = ψ
    rw [hRight,smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
  have hVec (t : ℝ) (ht : 0 ≤ t) : K t ψ = c t • ψ := by
    apply positiveCompact_right_fixed_span S φ ψ hPower
    have hCom : K a (K t ψ) = K t (K a ψ) := by
      have he := (hSemi a t ha.le ht).symm.trans
        (show K (a+t) = (K t).comp (K a) by rw [add_comm]; exact hSemi _ _ ht ha.le)
      exact congrArg (fun A : End ↦ A ψ) he
    change r⁻¹ • K a (K t ψ) = K t ψ
    rw [hCom,hRight,map_smul,smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
  have hcMul (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) : c (s+t) = c s*c t := by
    change φ (K (s+t) ψ) = φ (K s ψ)*c t
    rw [hSemi s t hs ht,ContinuousLinearMap.comp_apply,hVec t ht,map_smul,map_smul,smul_eq_mul,mul_comm]
  have hcNonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ c t := by
    have ht2 : 0 ≤ t/2 := div_nonneg ht (by norm_num)
    have he := hcMul (t/2) (t/2) ht2 ht2
    rw [show t/2+t/2=t by ring] at he
    rw [he]
    exact mul_self_nonneg _
  have hcA : c a = r := by
    change φ (K a ψ) = r
    rw [hRight,map_smul,hψNorm,smul_eq_mul,mul_one]
  have hc0 : c 0 = 1 := by
    have h := hcMul 0 a le_rfl ha.le
    rw [zero_add,hcA] at h
    exact (mul_right_cancel₀ hr.ne' (h.symm.trans (one_mul r).symm))
  have hcNat (n : ℕ) : c ((n : ℝ)*a) = r^n := by
    induction n with
    | zero => simpa using hc0
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,hcMul _ _ (mul_nonneg (Nat.cast_nonneg _) ha.le) ha.le,
        ih,hcA,pow_succ]
  have hcPos (t : ℝ) (ht : 0 ≤ t) : 0 < c t := by
    obtain ⟨n,hn⟩ := exists_nat_gt (t/a)
    have hNa := (div_lt_iff₀ ha).mp hn
    have hT : 0 ≤ (n : ℝ)*a-t := sub_nonneg.mpr hNa.le
    have h := hcMul t ((n : ℝ)*a-t) ht hT
    rw [show t+((n : ℝ)*a-t)=(n : ℝ)*a by ring,hcNat] at h
    have hProd : 0 < c t*c ((n : ℝ)*a-t) := by
      rw [← h]
      exact pow_pos hr n
    exact pos_of_mul_pos_left hProd (hcNonneg _ hT)
  have hcUpper (t : ℝ) (ht : 0 ≤ t) : c t ≤ 1 := by
    have h := (K t).le_opNorm_of_le (show ‖ψ‖ ≤ ‖ψ‖ from le_rfl)
    rw [hVec t ht,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hcNonneg t ht)] at h
    have h' := h.trans (mul_le_mul_of_nonneg_right (hContract t ht) (norm_nonneg ψ))
    exact (mul_le_mul_iff_of_pos_right (norm_pos_iff.mpr hψ)).mp (by simpa only [one_mul] using h')
  let θ := -Real.log r/a
  have hExp0 := positive_contracting_multiplicative_clock_exp c ha hcPos hcUpper hcMul
  change 0 ≤ -Real.log (c a)/a ∧ ∀ t ≥ 0, c t = Real.exp (-(-Real.log (c a)/a)*t) at hExp0
  rw [hcA] at hExp0
  have hθ : 0 ≤ θ := hExp0.1
  have hExp (t : ℝ) (ht : 0 ≤ t) : K t ψ = Real.exp (-θ*t) • ψ := by
    rw [hVec t ht,hExp0.2 t ht] <;> rfl
  have hMode (t : ℝ) (ht : 0 ≤ t) : (K t).comp P = Real.exp (-θ*t) • P := by
    apply ContinuousLinearMap.ext
    intro x
    change K t (φ x • ψ) = Real.exp (-θ*t) • (φ x • ψ)
    rw [map_smul,hExp t ht,smul_comm]
  have hStep (n : ℕ) (hn : 1 ≤ n) : K ((n : ℝ)*a) = (K a)^n := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases hz : n = 0
      · simp [hz]
      have hn' : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hz
      rw [Nat.cast_succ,add_mul,one_mul,hSemi _ _ (mul_nonneg (Nat.cast_nonneg _) ha.le) ha.le,
        ih hn',pow_succ] <;> rfl
  have hBaseExp : Real.exp (θ*a) = r⁻¹ := by
    have he : θ*a = -Real.log r := by dsimp [θ]; exact div_mul_cancel₀ _ ha.ne'
    rw [he,Real.exp_neg,Real.exp_log hr]
  have hSPow (n : ℕ) : S^n = ((r⁻¹ : ℝ)^n) • (K a)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      apply ContinuousLinearMap.ext
      intro x
      calc
        (S^(n+1)) x = S ((S^n) x) := by rw [pow_succ' S n,ContinuousLinearMap.mul_apply]
        _ = (r⁻¹ : ℝ) • K a (((r⁻¹ : ℝ)^n) • ((K a)^n) x) := by
          rw [ih] <;> rfl
        _ = ((((r⁻¹ : ℝ)^(n+1)) • (K a)^(n+1)) : End) x := by
          change (r⁻¹ : ℝ) • K a (((r⁻¹ : ℝ)^n) • ((K a)^n) x) =
            ((r⁻¹ : ℝ)^(n+1)) • ((K a)^(n+1)) x
          rw [map_smul,smul_smul,pow_succ' (r⁻¹ : ℝ) n,pow_succ' (K a) n,
            ContinuousLinearMap.mul_apply]
  have hDis : Tendsto (fun n : ℕ ↦ Real.exp (θ*((n : ℝ)*a)) • K ((n : ℝ)*a)) atTop (𝓝 P) := by
    have eq : (fun n : ℕ ↦ Real.exp (θ*((n : ℝ)*a)) • K ((n : ℝ)*a)) =ᶠ[atTop]
        (fun n : ℕ ↦ S^n) := by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      change Real.exp (θ*((n : ℝ)*a)) • K ((n : ℝ)*a) = S^n
      rw [hStep n hn,hSPow n,show θ*((n : ℝ)*a) = (n : ℝ)*(θ*a) by ring,
        Real.exp_nat_mul,hBaseExp]
    exact (tendsto_congr' eq).mpr hPower
  exact ⟨hθ,hExp,realTime_from_discrete_killed_spectral_limit K P ha hθ hContract hSemi hMode hDis⟩

#print axioms realTime_rankOne_from_true_semigroup

end PositiveHurstFBM
