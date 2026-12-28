import ASEPActualBulkCutoffLogComparison
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 800000

theorem actualBulkCutoffScalarBound (χ1 χ2:ℝ→ℝ) (M1 M2 γ c C R r:ℝ)
    (hR:0<R) (hM1:0≤M1) (hM2:0≤M2) (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C) (hr:0<r)
    (hχ1:∀x,0≤χ1 x∧χ1 x≤1) (hχ2:∀x,0≤χ2 x∧χ2 x≤1)
    (hLip1:∀x y,|χ1 x-χ1 y|≤M1*|x-y|) (hLip2:∀x y,|χ2 x-χ2 y|≤M2*|x-y|) (n:ℕ) (hn:0<n):
    let L:=Real.log (C/r)/c
    let d:=actualDoubleLogCutoff χ1 χ2 γ L R (n+1)-actualDoubleLogCutoff χ1 χ2 γ L R n
    |d|^2*(((n+1:ℕ):ℝ)*Real.log (2+((n+1:ℕ):ℝ)/r))≤
      (2*(Real.log 3+1/γ+c+|Real.log C|+1))*((M1/2+M2)/R)^2:=by
  intro L d
  let b:=actualCutoffDegreeScale γ L n
  let K:=Real.log 3+1/γ+c+|Real.log C|+1
  let W:=(M1/2+M2)/R
  have hb:0<b:=actualCutoffDegreeScale_pos γ L n
  have hK:0≤K:=by unfold K; positivity
  have hW:0≤W:=by unfold W;positivity
  have hnR:0<(n:ℝ):=by exact_mod_cast hn
  have hi:((n+1:ℕ):ℝ)≤2*(n:ℝ):=by
    have hh:1≤(n:ℝ):=by exact_mod_cast hn
    push_cast;linarith
  have hl:Real.log (2+((n+1:ℕ):ℝ)/r)≤K*b:=actualBulkCutoffLogComparison γ c C r hγ hc hC hr n
  have hlog0:0≤Real.log (2+((n+1:ℕ):ℝ)/r):=Real.log_nonneg (by linarith [show 0≤((n+1:ℕ):ℝ)/r by positivity])
  have hw:Real.sqrt ((n:ℝ)*b)*|d|≤W:=actualDoubleLogCutoffWeighted χ1 χ2 M1 M2 γ L R hR hM1 hM2 hγ.le hγ1 hχ1 hχ2 hLip1 hLip2 n
  have hsq:(n:ℝ)*b*|d|^2≤W^2:=by
    have hh: (Real.sqrt ((n:ℝ)*b)*|d|)^2≤W^2:=(sq_le_sq₀ (by positivity) hW).2 hw
    rwa [mul_pow,Real.sq_sqrt (by positivity)] at hh
  have hmul:((n+1:ℕ):ℝ)*Real.log (2+((n+1:ℕ):ℝ)/r)≤2*(n:ℝ)*(K*b):=
    mul_le_mul hi hl hlog0 (by positivity)
  calc
    _≤|d|^2*(2*(n:ℝ)*(K*b)):=mul_le_mul_of_nonneg_left hmul (sq_nonneg _)
    _=2*K*((n:ℝ)*b*|d|^2):=by ring
    _≤2*K*W^2:=mul_le_mul_of_nonneg_left hsq (by positivity)

#print axioms actualBulkCutoffScalarBound
end
end ASEPTwoPin
