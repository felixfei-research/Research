import ASEP1DHeightScaleRatios
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2200000
theorem heightScaleSmoothedBound (n:ℕ) (hn:1≤n) (ε ρ C A M W:ℝ) (he:0<ε) (hρ:0≤ρ) (hC:0≤C) (hA:0≤A) (hM:0≤M) :
    let x:ℝ:=n
    let δ:=ε*x^12/5
    ρ*36*x^24*M/x^18/δ^2+A*36*(C*x^24*(ρ*(1-ρ))^2*(x^8)^2/x^18+
      (x^24)^2*heightBlockAverageVarianceBound ρ (n^18) (n^8))*(1+W)^2/δ^2
    ≤ (ρ*900*M+A*900*(C+5)*(ρ*(1-ρ))^2*(1+W)^2)/(ε^2*x^2) :=by
  dsimp
  have hn0:(0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
  have hd:0<ε*(n:ℝ)^12/5:=by positivity
  obtain ⟨h1,h2,h3⟩:=heightScaleRatios n hn ε he
  have hv:=heightBlockAverageVariance_simple ρ (n^18) (n^8) (by positivity) (by positivity)
  push_cast at hv
  have hV:=mul_le_mul_of_nonneg_left hv (sq_nonneg ((n:ℝ)^24))
  have hV':((n:ℝ)^24)^2*heightBlockAverageVarianceBound ρ (n^18) (n^8)/(ε*(n:ℝ)^12/5)^2≤
     5*(ρ*(1-ρ))^2*(25/(ε^2*(n:ℝ)^2)):=by
    -- explicitly use squared horizon
    change ((n:ℝ)^24)^2*heightBlockAverageVarianceBound ρ (n^18) (n^8)/(ε*(n:ℝ)^12/5)^2≤_
    calc
      _≤((n:ℝ)^24)^2*(5*(ρ*(1-ρ))^2/((n:ℝ)^18*(n:ℝ)^8))/(ε*(n:ℝ)^12/5)^2:=div_le_div_of_nonneg_right hV (sq_nonneg _)
      _=5*(ρ*(1-ρ))^2*(((n:ℝ)^24)^2/((n:ℝ)^18*(n:ℝ)^8)/(ε*(n:ℝ)^12/5)^2):=by ring
      _=_:=by rw [h3]
  have H1:=mul_le_mul_of_nonneg_left h1 (show 0≤ρ*36*M by positivity)
  have H2:=mul_le_mul_of_nonneg_left h2.le (show 0≤C*(ρ*(1-ρ))^2 by positivity)
  have H3:=mul_le_mul_of_nonneg_left (add_le_add H2 hV') (show 0≤A*36*(1+W)^2 by positivity)
  convert add_le_add H1 H3 using 1 <;> ring
#print axioms heightScaleSmoothedBound
end
end ASEP1D
