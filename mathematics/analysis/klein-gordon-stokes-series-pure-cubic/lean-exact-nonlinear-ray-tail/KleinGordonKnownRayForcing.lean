import KleinGordonRayGermAlignment

open scoped ENNReal NNReal Convolution
open MeasureTheory Set Filter intervalIntegral
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩

/-- The actual bounded causal history, continued by zero only beyond the
current endpoint. No assertion of continuity at the cutoff is needed. -/
noncomputable def rayHistory (f : ℝ→Wiener) (a : ℝ) : ℝ→Wiener := (Iic a).indicator f

theorem rayHistory_BI (f : ℝ→Wiener) (hf : BoundedIntegrable f) (a : ℝ) :
    BoundedIntegrable (rayHistory f a) := by
  obtain ⟨hi,B,hB,hb⟩ := hf
  refine ⟨hi.indicator measurableSet_Iic,B,hB,?_⟩
  intro t
  by_cases h : t≤a
  · rw [rayHistory,indicator_of_mem (show t∈Iic a from h)]
    exact hb t
  · rw [rayHistory,indicator_of_notMem (show t∉Iic a from h),norm_zero]
    exact hB

theorem rayHistory_causal (f : ℝ→Wiener) (hfc : Causal f) (a : ℝ) : Causal (rayHistory f a) := by
  intro t ht
  by_cases h : t≤a
  · rw [rayHistory,indicator_of_mem (show t∈Iic a from h),hfc t ht]
  · rw [rayHistory,indicator_of_notMem (show t∉Iic a from h)]

theorem rayHistory_agree (f : ℝ→Wiener) (a : ℝ) : AgreeThrough f (rayHistory f a) a := by
  intro t ht
  exact (indicator_of_mem (show t∈Iic a from ht) f).symm

theorem rayKernel_term_linear_bound (g : ℝ→Wiener) (hg : BoundedIntegrable g) (hc : Causal g)
    (c : ℕ→ℂ) (L : ℝ) (hL : 1≤L) (hb : ∀ t∈Icc 0 L, ‖g t‖≤L)
    (hcoef : ∀ n,‖c n‖≤L^(n+1)) (t : ℝ) (ht : t∈Icc 0 L) (n : ℕ) :
    ‖(c n*((n+3:ℕ):ℂ)) • rayFold g (n+2) t‖≤t*rayEnvelope L n := by
  have hL0 : 0≤L := by linarith
  have ht0 : 0≤t := ht.1
  have h1 := rayFold_factorial_bound g hg hc L L hL0 hb (n+1) t ht
  have hfpos : 0<(n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hf1pos : 0<((n+1).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos (n+1)
  have hpow : t^(n+1)≤t*L^n := by
    rw [pow_succ,mul_comm (t^n)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 _) ht.1
  rw [norm_smul,norm_mul,Complex.norm_natCast]
  calc
    _ ≤ (L^(n+1)*(n+3:ℕ))*(L^(n+2)*t^(n+1)/((n+1).factorial:ℝ)) := by
      apply mul_le_mul _ h1 (norm_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_right (hcoef n) (by positivity)
    _ ≤ (L^(n+1)*(n+3:ℕ))*(L^(n+2)*(t*L^n)/((n+1).factorial:ℝ)) := by gcongr
    _ = t*(L^3*(L^3)^n/(n.factorial:ℝ))*(((n+3:ℕ):ℝ)/(n+1)) := by
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,←pow_mul]
      simp only [pow_add]
      rw [show 3*n=n+n+n by omega,pow_add,pow_add]
      field_simp
      push_cast
      ring
    _ ≤ t*(L^3*(L^3)^n/(n.factorial:ℝ))*3 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (div_le_iff₀ (by positivity : 0<(n:ℝ)+1)).2
      push_cast
      nlinarith
    _ ≤ t*rayEnvelope L n := by
      unfold rayEnvelope
      have hp : L^3≤L^6 := pow_le_pow_right₀ hL (by omega)
      calc
        _ = t*((3*L^3)*((L^3)^n/(n.factorial:ℝ))) := by ring
        _ ≤ _ := by gcongr

/-- The true full derivative kernel vanishes linearly at the origin, not
merely a supplied conditional bound on an unknown kernel. -/
theorem actual_ray_kernel_linear_bound (g : ℝ→Wiener) (hg : BoundedIntegrable g) (hc : Causal g)
    (c : ℕ→ℂ) (L : ℝ) (hL : 1≤L) (hb : ∀ t∈Icc 0 L, ‖g t‖≤L)
    (hcoef : ∀ n,‖c n‖≤L^(n+1)) (t : ℝ) (ht : t∈Icc 0 L) :
    ‖rayDerivativeKernel c g t‖≤t*(∑' n,rayEnvelope L n) := by
  have hs := (rayEnvelope_summable L).mul_left t
  have hbnd := rayKernel_term_linear_bound g hg hc c L hL hb hcoef t ht
  have hnorm : Summable (fun n=>‖(c n*((n+3:ℕ):ℂ)) • rayFold g (n+2) t‖) :=
    hs.of_nonneg_of_le (fun _=>norm_nonneg _) hbnd
  unfold rayDerivativeKernel
  refine (norm_tsum_le_tsum_norm hnorm).trans ?_
  rw [←Summable.tsum_mul_left t (rayEnvelope_summable L)]
  exact hnorm.tsum_le_tsum hbnd hs

/-- All unknown terms of the actual analytic source on [a,2a] are accounted
for by a linear Volterra integral against the explicit old-data kernel.
The forcing is exactly the nonlinear source of the zero-extended history. -/
theorem actual_ray_known_history_forcing (f : ℝ→Wiener) (hf : BoundedIntegrable f) (hfc : Causal f)
    (a L : ℝ) (ha : 0≤a) (hL : 1≤L) (hb : ∀ t∈Icc 0 L, ‖f t‖≤L)
    (c : ℕ→ℂ) (hcoef : ∀ n, ‖c n‖≤L^(n+1))
    (t : ℝ) (ht : t∈Icc a L) (ht2 : t≤2*a) :
    rayNonlinear c f t = rayNonlinear c (rayHistory f a) t+
      ∫ s in a..t,wienerConvolution (f s) (rayDerivativeKernel c (rayHistory f a) (t-s)) := by
  let g := rayHistory f a
  have hg := rayHistory_BI f hf a
  have hgc := rayHistory_causal f hfc a
  have he := rayHistory_agree f a
  have hc : ∀ s∈Icc 0 L, ‖g s‖≤L := by
    intro s hs
    by_cases h : s≤a
    · change ‖rayHistory f a s‖≤L
      rw [←he s h]
      exact hb s hs
    · change ‖rayHistory f a s‖≤L
      rw [rayHistory,indicator_of_notMem (show s∉Iic a from h),norm_zero]
      linarith
  have hsplit := actual_ray_nonlinear_tail_split f g hf hg hfc hgc a L ha hL he hb hc c hcoef t ht ht2
  have hi : (∫ s in a..t,wienerConvolution ((f-g) s) (rayDerivativeKernel c g (t-s))) =
      ∫ s in a..t,wienerConvolution (f s) (rayDerivativeKernel c g (t-s)) := by
    rw [intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=a) (b:=t))] with s hs
    have hgs : g s=0 := by
      change rayHistory f a s=0
      rw [rayHistory,indicator_of_notMem (show s∉Iic a from not_le.mpr hs.1)]
    simp [Pi.sub_apply,hgs]
  rw [hi] at hsplit
  exact (sub_eq_iff_eq_add.mp hsplit).trans (add_comm _ _)

end KGActual
#print axioms KGActual.actual_ray_kernel_linear_bound
#print axioms KGActual.actual_ray_known_history_forcing
