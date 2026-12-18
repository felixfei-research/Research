import FA1FFrontFiniteSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
open scoped BigOperators
open Filter
open scoped Topology
noncomputable section
namespace FA1FFront

def finiteFrontTerm (N : ℕ) (q t : ℝ) (f : State→ℝ) (k : ℕ) (x : State) : ℝ :=
  (t^k/(k.factorial:ℝ))* (matrixGenerator N q)^[k] (f ∘ extendState N) (restrictState N x)

def fullFrontTerm (m : ℕ) (q t : ℝ) (f : State→ℝ) (k : ℕ) (x : State) : ℝ :=
  (t^k/(k.factorial:ℝ))*cylinderPower q m f k x

def finiteFrontTaylor (N : ℕ) (q t : ℝ) (f : State→ℝ) (x : State) : ℝ :=
  ∑' k,finiteFrontTerm N q t f k x

def fullFrontTaylor (m : ℕ) (q t : ℝ) (f : State→ℝ) (x : State) : ℝ :=
  ∑' k,fullFrontTerm m q t f k x

private lemma front_term_bound {m k : ℕ} {t x C : ℝ}
    (h : |x|≤C*2^k*((m+k).factorial:ℝ)/(m.factorial:ℝ)) :
    ‖t^k/(k.factorial:ℝ)*x‖ ≤ frontCoefficientMajorant m C t k := by
  rw [Real.norm_eq_abs,abs_mul,abs_div,abs_pow,abs_of_nonneg (by positivity : 0≤(k.factorial:ℝ))]
  apply (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq
  unfold frontCoefficientMajorant
  ring

theorem front_finite_taylor_uniform_limit (m : ℕ) (q t : ℝ) (f : State→ℝ) {C : ℝ}
    (hq : 0≤q) (hQ : q≤1) (hC : 0≤C) (hf : ∀ x,|f x|≤C)
    (hm : prefixObservable m f) (ht : |t|<1/2) :
    TendstoUniformly (fun N=>finiteFrontTaylor N q t f) (fullFrontTaylor m q t f) atTop := by
  let u := frontCoefficientMajorant m C t
  have hu : Summable u := frontMajorant_summable m hC ht
  let a (k : ℕ) (x : ℕ × State) := finiteFrontTerm x.1 q t f k x.2
  let b (k : ℕ) (x : State) := fullFrontTerm m q t f k x
  have ha (k : ℕ) (x : ℕ×State) : ‖a k x‖≤u k :=
    front_term_bound (matrixGenerator_iterate_factorial_bound m x.1 k q f hq hQ hC hf hm _)
  have hb (k : ℕ) (x : State) : ‖b k x‖≤u k :=
    front_term_bound (cylinderPower_factorial_bound q m k f hq hQ hC hf x)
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
    unfold a b finiteFrontTerm fullFrontTerm
    rw [matrixGenerator_iterate_exact m N k H q f hm]
  change dist (fullFrontTaylor m q t f x) (finiteFrontTaylor N q t f x)<ε
  change dist (finiteFrontTaylor N q t f x) (∑ k ∈ Finset.range n,a k (N,x))<ε/2 at HA
  change dist (fullFrontTaylor m q t f x) (∑ k ∈ Finset.range n,b k x)<ε/2 at HB
  rw [E] at HA
  have H := dist_triangle (fullFrontTaylor m q t f x) (∑ k ∈ Finset.range n,b k x)
    (finiteFrontTaylor N q t f x)
  rw [dist_comm (∑ k ∈ Finset.range n,b k x) (finiteFrontTaylor N q t f x)] at H
  linarith

end FA1FFront
