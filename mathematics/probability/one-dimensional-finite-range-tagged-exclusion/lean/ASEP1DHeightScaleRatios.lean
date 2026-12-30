import ASEP1DHeightScalingAlgebra
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2000000
theorem heightScaleRatios (n:ℕ) (hn:1≤n) (ε:ℝ) (he:0<ε) :
    let x:ℝ:=n
    let δ:=ε*x^12/5
    x^24/x^18/δ^2≤25/(ε^2*x^2) ∧
    x^24*(x^8)^2/x^18/δ^2=25/(ε^2*x^2) ∧
    (x^24)^2/(x^18*x^8)/δ^2=25/(ε^2*x^2) :=by
  dsimp
  have hn1:(1:ℝ)≤n:=by exact_mod_cast hn
  have hn0:(0:ℝ)<n:=by linarith
  have h1: (n:ℝ)^24/(n:ℝ)^18/(ε*(n:ℝ)^12/5)^2=25/(ε^2*(n:ℝ)^18):=by
    field_simp [hn0.ne',he.ne']
    ring
  rw [h1]
  refine ⟨?_,?_,?_⟩
  · apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn1 (by decide)) (sq_nonneg _)
  · field_simp [hn0.ne',he.ne']
    ring
  · field_simp [hn0.ne',he.ne']
    ring
theorem heightScaleExponent (n:ℕ) (hn:1≤n) (ε:ℝ) :
    let x:ℝ:=n
    let δ:=ε*x^12/5
    let d:=x^23+1
    let l:=δ/(2*d)
    d*l^2-l*δ≤ -(ε^2/200)*x :=by
  dsimp
  have hn1:(1:ℝ)≤n:=by exact_mod_cast hn
  have hn0:(0:ℝ)<n:=by linarith
  have hd:0<(n:ℝ)^23+1:=by positivity
  have h:(n:ℝ)^23+1≤2*(n:ℝ)^23:=by linarith [one_le_pow₀ hn1 (n:=23)]
  have hEq:(n:ℝ)^23+1≠0:=hd.ne'
  rw [show ((n:ℝ)^23+1)*(ε*(n:ℝ)^12/5/(2*((n:ℝ)^23+1)))^2-
      ε*(n:ℝ)^12/5/(2*((n:ℝ)^23+1))*(ε*(n:ℝ)^12/5)=
      -(ε^2*(n:ℝ)^24)/(100*((n:ℝ)^23+1)) by field_simp [hEq];ring]
  apply (div_le_iff₀ (by positivity)).2
  have H:=mul_le_mul_of_nonneg_left h (show 0≤ε^2*(n:ℝ) by positivity)
  ring_nf at H ⊢
  linarith
#print axioms heightScaleRatios
#print axioms heightScaleExponent
end
end ASEP1D
