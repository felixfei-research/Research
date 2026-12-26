import KleinGordonRayFactorial

open scoped ENNReal NNReal Convolution
open MeasureTheory Set Filter intervalIntegral
namespace KGActual

local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩

/-- The index n corresponds to degree n+3; coefficients at absent degrees
are set to zero. Thus the whole analytic nonlinearity (including all higher
modes and powers) is used, not a polynomial truncation. -/
noncomputable def rayNonlinear (c : ℕ→ℂ) (f : ℝ→Wiener) (t : ℝ) : Wiener :=
  ∑' n,c n • rayFold f (n+3) t

noncomputable def rayDerivativeKernel (c : ℕ→ℂ) (g : ℝ→Wiener) (t : ℝ) : Wiener :=
  ∑' n,(c n*((n+3:ℕ):ℂ)) • rayFold g (n+2) t

noncomputable def rayEnvelope (L : ℝ) (n : ℕ) : ℝ :=
  (3*L^6)*((L^3)^n/(n.factorial:ℝ))

theorem rayEnvelope_summable (L : ℝ) : Summable (rayEnvelope L) :=
  (Real.summable_pow_div_factorial (L^3)).mul_left (3*L^6)

theorem rayEnvelope_nonnegative (L : ℝ) (hL : 1≤L) (n : ℕ) : 0≤rayEnvelope L n := by
  unfold rayEnvelope
  positivity

theorem rayNonlinear_term_bound (f : ℝ→Wiener) (hf : BoundedIntegrable f) (hc : Causal f)
    (c : ℕ→ℂ) (L : ℝ) (hL : 1≤L) (hb : ∀ t∈Icc 0 L, ‖f t‖≤L)
    (hcoef : ∀ n,‖c n‖≤L^(n+1)) (t : ℝ) (ht : t∈Icc 0 L) (n : ℕ) :
    ‖c n • rayFold f (n+3) t‖≤rayEnvelope L n := by
  have hL0 : 0≤L := by linarith
  have h1 := rayFold_factorial_bound f hf hc L L hL0 hb (n+2) t ht
  have hfpos : 0<(n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hf2pos : 0<((n+2).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos (n+2)
  have hfmono : (n.factorial:ℝ)≤((n+2).factorial:ℝ) := by
    exact_mod_cast Nat.factorial_le (show n≤n+2 by omega)
  have hpow : t^(n+2)≤L^(n+2) := pow_le_pow_left₀ ht.1 ht.2 _
  rw [norm_smul]
  calc
    ‖c n‖*‖rayFold f (n+3) t‖ ≤ L^(n+1)*(L^(n+3)*t^(n+2)/((n+2).factorial:ℝ)) :=
      mul_le_mul (hcoef n) h1 (norm_nonneg _) (by positivity)
    _ ≤ L^(n+1)*(L^(n+3)*L^(n+2)/(n.factorial:ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) hf2pos.le).trans
      exact div_le_div_of_nonneg_left (by positivity) hfpos hfmono
    _ = L^6*((L^3)^n/(n.factorial:ℝ)) := by
      rw [←pow_mul]
      simp only [pow_add]
      rw [show 3*n=n+n+n by omega,pow_add,pow_add]
      ring
    _ ≤ rayEnvelope L n := by
      unfold rayEnvelope
      nlinarith [show 0≤L^6*((L^3)^n/(n.factorial:ℝ)) by positivity]

theorem rayKernel_term_bound (g : ℝ→Wiener) (hg : BoundedIntegrable g) (hc : Causal g)
    (c : ℕ→ℂ) (L : ℝ) (hL : 1≤L) (hb : ∀ t∈Icc 0 L, ‖g t‖≤L)
    (hcoef : ∀ n,‖c n‖≤L^(n+1)) (t : ℝ) (ht : t∈Icc 0 L) (n : ℕ) :
    ‖(c n*((n+3:ℕ):ℂ)) • rayFold g (n+2) t‖≤rayEnvelope L n := by
  have hL0 : 0≤L := by linarith
  have h1 := rayFold_factorial_bound g hg hc L L hL0 hb (n+1) t ht
  have hfpos : 0<(n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hf1pos : 0<((n+1).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos (n+1)
  have hpow : t^(n+1)≤L^(n+1) := pow_le_pow_left₀ ht.1 ht.2 _
  rw [norm_smul,norm_mul,Complex.norm_natCast]
  calc
    _ ≤ (L^(n+1)*(n+3:ℕ))*(L^(n+2)*t^(n+1)/((n+1).factorial:ℝ)) := by
      apply mul_le_mul _ h1 (norm_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_right (hcoef n) (by positivity)
    _ ≤ (L^(n+1)*(n+3:ℕ))*(L^(n+2)*L^(n+1)/((n+1).factorial:ℝ)) := by
      gcongr
    _ = (L^4*(L^3)^n/(n.factorial:ℝ))*(((n+3:ℕ):ℝ)/(n+1)) := by
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,←pow_mul]
      simp only [pow_add]
      rw [show 3*n=n+n+n by omega,pow_add,pow_add]
      field_simp
      push_cast
      ring
    _ ≤ (L^4*(L^3)^n/(n.factorial:ℝ))*3 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (div_le_iff₀ (by positivity : 0<(n:ℝ)+1)).2
      push_cast
      nlinarith
    _ ≤ rayEnvelope L n := by
      unfold rayEnvelope
      have hp : L^4≤L^6 := pow_le_pow_right₀ hL (by omega)
      calc
        _ = (3*L^4)*((L^3)^n/(n.factorial:ℝ)) := by ring
        _ ≤ _ := by gcongr

theorem rayNonlinear_summable (f : ℝ→Wiener) (hf : BoundedIntegrable f) (hc : Causal f)
    (c : ℕ→ℂ) (L : ℝ) (hL : 1≤L) (hb : ∀ t∈Icc 0 L, ‖f t‖≤L)
    (hcoef : ∀ n,‖c n‖≤L^(n+1)) (t : ℝ) (ht : t∈Icc 0 L) :
    Summable (fun n=>c n • rayFold f (n+3) t) :=
  (rayEnvelope_summable L).of_norm_bounded (rayNonlinear_term_bound f hf hc c L hL hb hcoef t ht)

theorem rayKernel_summable (g : ℝ→Wiener) (hg : BoundedIntegrable g) (hc : Causal g)
    (c : ℕ→ℂ) (L : ℝ) (hL : 1≤L) (hb : ∀ t∈Icc 0 L, ‖g t‖≤L)
    (hcoef : ∀ n,‖c n‖≤L^(n+1)) (t : ℝ) (ht : t∈Icc 0 L) :
    Summable (fun n=>(c n*((n+3:ℕ):ℂ)) • rayFold g (n+2) t) :=
  (rayEnvelope_summable L).of_norm_bounded (rayKernel_term_bound g hg hc c L hL hb hcoef t ht)

end KGActual
#print axioms KGActual.rayNonlinear_summable
#print axioms KGActual.rayKernel_summable
