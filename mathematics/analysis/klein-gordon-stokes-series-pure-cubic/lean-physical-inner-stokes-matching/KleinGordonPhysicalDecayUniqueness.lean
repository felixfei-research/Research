import KleinGordonPhysicalWeightedContraction

open Set Filter MeasureTheory
open scoped ENNReal NNReal BigOperators
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 1800000

/-- Exact uniqueness of the original normalized inner equation on a physical
real-axis tail for odd sine Fourier solutions in Wiener norm. The
translation mode is excluded by true O(x⁻³)/O(x⁻⁴) matching. The radius is
chosen from the fixed bounds, not an extra smallness hypothesis. -/
theorem physical_inner_tail_uniqueness
    (d : ℕ→ℂ) (v w D1 : ℝ→Wiener) (e : ℂ) (A K L R0 M M1 : ℝ)
    (hA : 0≤A) (hK : 0≤K) (hL : 0≤L) (hR0 : 1≤R0) (hM : 0≤M) (hM1 : 0≤M1)
    (he : e^2= -1)
    (hd : ∀ n,‖d n‖≤A^(n+1)) (h0 : d 0=1/3) (h1 : d 1=0)
    (hKbound : ∀ t>R0,‖v t‖≤K/t ∧ ‖w t‖≤K/t ∧
      ‖(e⁻¹*(t:ℂ)⁻¹) • leadWiener‖≤K/t)
    (hLbound : ∀ t>R0,‖v t-(e⁻¹*(t:ℂ)⁻¹) • leadWiener‖≤L/t^3 ∧
      ‖w t-(e⁻¹*(t:ℂ)⁻¹) • leadWiener‖≤L/t^3)
    (hOdd : ∀ t>R0,∀ n : ℤ,n%2≠1→v t n-w t n=0)
    (hSine : ∀ t>R0,v t (-1)-w t (-1)= -(v t 1-w t 1))
    (hDc : ∀ n,∀ t>R0, HasDerivAt (fun t=>v t n-w t n) (D1 t n) t)
    (hD1c : ∀ n,∀ t>R0, HasDerivAt (fun t=>D1 t n)
      ((-innerNonlinear d (v t)+innerNonlinear d (w t)) n-((n:ℂ)^2-1)*(v t n-w t n)) t)
    (hFc : ContinuousOn (fun t=>-innerNonlinear d (v t)+innerNonlinear d (w t)) (Ioi R0))
    (hD : ∀ t>R0,‖v t-w t‖≤M/t^3) (hD1 : ∀ t>R0,‖D1 t‖≤M1/t^4) :
    ∃ R : ℝ,R0≤R ∧ ∀ x>R,v x=w x := by
  let C := 10*A^3*K^4+2*K*L
  let J := K^2+C
  let B := 2*(7/30)*(K^2*J/4+C)+J/4
  have hC : 0≤C := by unfold C;positivity
  have hJ : 0≤J := by unfold J;positivity
  have hB : 0≤B := by unfold B;positivity
  let R := max R0 (max (4*A*K+1) (2*B+1))
  have hRR0 : R0≤R := le_max_left _ _
  have hR : 1≤R := hR0.trans hRR0
  have hRp : 0<R := zero_lt_one.trans_le hR
  have hR4 : 4*A*K+1≤R := (le_max_left _ _).trans (le_max_right _ _)
  have hR2 : 2*B+1≤R := (le_max_right _ _).trans (le_max_right _ _)
  have hsmall : A*(K/R)≤1/4 := by
    rw [←mul_div_assoc]
    apply (div_le_iff₀ hRp).2
    linarith
  have htcoef : 2*(7/30)*(K^2*J/(4*R)+C/R^2)+J/(4*R)≤1/2 := by
    have hpow : R≤R^2 := by nlinarith
    have hh : C/R^2≤C/R := div_le_div_of_nonneg_left hC hRp hpow
    calc
      _ ≤ 2*(7/30)*(K^2*J/(4*R)+C/R)+J/(4*R) := by linarith
      _ = B/R := by unfold B;ring
      _ ≤ _ := (div_le_iff₀ hRp).2 (by linarith)
  have hiterate (n : ℕ) : ∀ x>R,‖v x-w x‖≤((1/2:ℝ)^n*M)/x^3 := by
    induction n with
    | zero => intro x hx;simpa using hD x (hRR0.trans_lt hx)
    | succ n ih =>
      intro x hx
      have hMn : 0≤(1/2:ℝ)^n*M := by positivity
      have hs := physical_weighted_difference_step d v w D1 e A K L R ((1/2:ℝ)^n*M) M1 hA hK hL hR hMn hM1
        he hsmall hd h0 h1 (fun t ht=>hKbound t (hRR0.trans_lt ht)) (fun t ht=>hLbound t (hRR0.trans_lt ht))
        (fun t ht=>hOdd t (hRR0.trans_lt ht)) (fun t ht=>hSine t (hRR0.trans_lt ht))
        (fun n t ht=>hDc n t (hRR0.trans_lt ht)) (fun n t ht=>hD1c n t (hRR0.trans_lt ht))
        (hFc.mono (fun t ht=>hRR0.trans_lt ht)) ih (fun t ht=>hD1 t (hRR0.trans_lt ht)) x hx
      change ‖v x-w x‖≤(2*(7/30)*(K^2*J/(4*R)+C/R^2)+J/(4*R))*((1/2:ℝ)^n*M)/x^3 at hs
      refine hs.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right htcoef hMn) (pow_nonneg (hRp.trans hx).le _)).trans_eq ?_)
      rw [pow_succ];ring
  refine ⟨R,hRR0,?_⟩
  intro x hx
  have hT : Tendsto (fun n : ℕ=>((1/2:ℝ)^n*M)/x^3) atTop (nhds 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num)).mul_const M
    simpa using h.div_const (x^3)
  have hb : ‖v x-w x‖≤0 := le_of_tendsto_of_tendsto tendsto_const_nhds hT
    (Eventually.of_forall (fun n=>hiterate n x hx))
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hb (norm_nonneg _)))

end KGActual
#print axioms KGActual.physical_inner_tail_uniqueness
