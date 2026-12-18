import FA1FInteriorOnlyPowers
import Mathlib.Analysis.Normed.Group.FunctionSeries
open scoped BigOperators Topology
open Filter
noncomputable section
namespace FA1FFront
lemma interiorMatrixGenerator_bound (N : ℕ) (q : ℝ) (f : FiniteState N→ℝ) {C : ℝ}
    (hq : 0≤q) (hQ : q≤1) (hC : 0≤C) (hf : ∀ u,|f u|≤C) (x : FiniteState N) :
    |interiorMatrixGenerator N q f x|≤2*C*(N+1:ℝ) :=
  interiorGenerator_bound N q (f ∘ restrictState N) hq hQ hC (fun _=>hf _) (extendState N x)

/-- Uniform small-time Taylor majorant, even for powers whose support reaches the far end.
The finite core agrees exactly until the truncation appears; after that, the total
finite rate is no larger than the cylinder's naive growing-prefix bound. -/
lemma interiorMatrixGenerator_iterate_factorial_bound (m N k : ℕ) (q : ℝ) (f : State→ℝ) {C : ℝ}
    (hq : 0≤q) (hQ : q≤1) (hC : 0≤C) (hf : ∀ x,|f x|≤C)
    (hm : prefixObservable m f) (u : FiniteState N) :
    |(interiorMatrixGenerator N q)^[k] (f ∘ extendState N) u| ≤ C*2^k*((m+k).factorial:ℝ)/(m.factorial:ℝ) := by
  induction k generalizing u with
  | zero =>
    simp only [Function.iterate_zero,id_eq,Function.comp_apply,pow_zero,Nat.add_zero,mul_one]
    rw [mul_div_cancel_right₀ _ (by positivity : (m.factorial:ℝ)≠0)]
    exact hf _
  | succ k ih =>
    by_cases HN : m+(k+1)≤N
    · rw [← restrict_extend N u,interiorMatrixGenerator_iterate_exact m N (k+1) HN q f hm]
      exact interiorCylinderPower_factorial_bound q m (k+1) f hq hQ hC hf _
    · rw [Function.iterate_succ_apply']
      let K := C*2^k*((m+k).factorial:ℝ)/(m.factorial:ℝ)
      have hK : 0≤K := by unfold K; positivity
      have HN' : N≤m+k := by omega
      have H := interiorMatrixGenerator_bound N q ((interiorMatrixGenerator N q)^[k] (f ∘ extendState N)) hq hQ hK ih u
      apply H.trans
      have H' : (N+1:ℝ)≤(m+k+1:ℕ) := by exact_mod_cast Nat.succ_le_succ HN'
      apply (mul_le_mul_of_nonneg_left H' (by positivity : 0≤2*K)).trans_eq
      unfold K
      simp only [Nat.add_succ,Nat.factorial_succ,pow_succ]
      push_cast
      ring

def finiteInteriorTerm (N : ℕ) (q t : ℝ) (f : State→ℝ) (k : ℕ) (x : State) : ℝ :=
  (t^k/(k.factorial:ℝ))* (interiorMatrixGenerator N q)^[k] (f ∘ extendState N) (restrictState N x)

def fullInteriorTerm (m : ℕ) (q t : ℝ) (f : State→ℝ) (k : ℕ) (x : State) : ℝ :=
  (t^k/(k.factorial:ℝ))*interiorCylinderPower q m f k x

def finiteInteriorTaylor (N : ℕ) (q t : ℝ) (f : State→ℝ) (x : State) : ℝ :=
  ∑' k,finiteInteriorTerm N q t f k x

def fullInteriorTaylor (m : ℕ) (q t : ℝ) (f : State→ℝ) (x : State) : ℝ :=
  ∑' k,fullInteriorTerm m q t f k x

private lemma interior_term_bound {m k : ℕ} {t x C : ℝ}
    (h : |x|≤C*2^k*((m+k).factorial:ℝ)/(m.factorial:ℝ)) :
    ‖t^k/(k.factorial:ℝ)*x‖ ≤ frontCoefficientMajorant m C t k := by
  rw [Real.norm_eq_abs,abs_mul,abs_div,abs_pow,abs_of_nonneg (by positivity : 0≤(k.factorial:ℝ))]
  apply (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq
  unfold frontCoefficientMajorant
  ring

theorem interior_finite_taylor_uniform_limit (m : ℕ) (q t : ℝ) (f : State→ℝ) {C : ℝ}
    (hq : 0≤q) (hQ : q≤1) (hC : 0≤C) (hf : ∀ x,|f x|≤C)
    (hm : prefixObservable m f) (ht : |t|<1/2) :
    TendstoUniformly (fun N=>finiteInteriorTaylor N q t f) (fullInteriorTaylor m q t f) atTop := by
  let u := frontCoefficientMajorant m C t
  have hu : Summable u := frontMajorant_summable m hC ht
  let a (k : ℕ) (x : ℕ × State) := finiteInteriorTerm x.1 q t f k x.2
  let b (k : ℕ) (x : State) := fullInteriorTerm m q t f k x
  have ha (k : ℕ) (x : ℕ×State) : ‖a k x‖≤u k :=
    interior_term_bound (interiorMatrixGenerator_iterate_factorial_bound m x.1 k q f hq hQ hC hf hm _)
  have hb (k : ℕ) (x : State) : ‖b k x‖≤u k :=
    interior_term_bound (interiorCylinderPower_factorial_bound q m k f hq hQ hC hf x)
  have SA := Metric.tendstoUniformly_iff.mp (tendstoUniformly_tsum_nat hu ha)
  have SB := Metric.tendstoUniformly_iff.mp (tendstoUniformly_tsum_nat hu hb)
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  have hp : 0<ε/2 := by positivity
  obtain ⟨n,hn⟩ := ((SA (ε/2) hp).and (SB (ε/2) hp)).exists
  filter_upwards [eventually_ge_atTop (m+n)] with N hN
  intro x
  have HA := hn.1 (N,x)
  have HB := hn.2 x
  have E : ∑ k ∈ Finset.range n,a k (N,x)=∑ k ∈ Finset.range n,b k x := by
    apply Finset.sum_congr rfl
    intro k hk
    have H : m+k≤N := by have hh := Finset.mem_range.mp hk; omega
    unfold a b finiteInteriorTerm fullInteriorTerm
    rw [interiorMatrixGenerator_iterate_exact m N k H q f hm]
  change dist (fullInteriorTaylor m q t f x) (finiteInteriorTaylor N q t f x)<ε
  change dist (finiteInteriorTaylor N q t f x) (∑ k ∈ Finset.range n,a k (N,x))<ε/2 at HA
  change dist (fullInteriorTaylor m q t f x) (∑ k ∈ Finset.range n,b k x)<ε/2 at HB
  rw [E] at HA
  have H := dist_triangle (fullInteriorTaylor m q t f x) (∑ k ∈ Finset.range n,b k x)
    (finiteInteriorTaylor N q t f x)
  rw [dist_comm (∑ k ∈ Finset.range n,b k x) (finiteInteriorTaylor N q t f x)] at H
  linarith

end FA1FFront
