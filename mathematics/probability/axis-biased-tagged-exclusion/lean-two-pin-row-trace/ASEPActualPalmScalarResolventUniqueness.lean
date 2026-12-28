import ASEPActualPalmScalarAnalyticDerivative
open Filter Topology Set
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmScalarInitialExponential (F:ℝ→ℝ) (v lam:ℝ) (m:ℕ) (C K:ℝ)
    (hC:0≤C) (hK:0≤K)
    (hCoeff:∀n:ℕ,|v*lam^n/(n.factorial:ℝ)|≤K*actualPalmTaylorEnvelope m C n)
    (hTaylor:∀t>0,C*t<1→∀k,|F t-∑n∈Finset.range k,(v*lam^n/(n.factorial:ℝ))*t^n|≤
      K*actualPalmTaylorEnvelope m (C*t) k):
    ∀t>0,C*t<1→ F t=v*Real.exp (lam*t):=by
  intro t ht hCt
  have hs:=actualPalmTaylorSeriesHasSum m C K t hC hK (by simpa [abs_of_pos ht] using hCt)
    (fun n=>v*lam^n/(n.factorial:ℝ)) hCoeff (F t) (by simpa [abs_of_pos ht] using hTaylor t ht hCt)
  rw [←hs.tsum_eq,Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div,←tsum_mul_left]
  apply tsum_congr
  intro n
  rw [mul_pow]
  ring

theorem actualPalmScalarBoundedExponentialZero (F:ℝ→ℝ) (v lam r K:ℝ)
    (hlam:0<lam) (hr:0<r) (hA:AnalyticOnNhd ℝ F (Ioi 0))
    (hEq:∀t∈Ioo 0 r,F t=v*Real.exp (lam*t)) (hBound:∀t>0,|F t|≤K):v=0:=by
  let G:ℝ→ℝ:=fun t=>v*Real.exp (lam*t)
  have hG:AnalyticOnNhd ℝ G (Ioi 0):=by
    intro t _
    have h:AnalyticAt ℝ Real.exp (lam*t):=by rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.exp_analytic (lam*t)
    exact analyticAt_const.mul (h.comp (analyticAt_const.mul analyticAt_id))
  have hz:r/2∈Ioi (0:ℝ):=by change 0<r/2;linarith
  have hlocal:F=ᶠ[𝓝 (r/2)]G:=by
    filter_upwards [Ioo_mem_nhds (show 0<r/2 by linarith) (show r/2<r by linarith)] with t h
    exact hEq t h
  have hall:=hA.eqOn_of_preconnected_of_eventuallyEq hG (convex_Ioi (0:ℝ)).isPreconnected hz hlocal
  by_contra hn
  have hv:0 < |v| := abs_pos.mpr hn
  let t:ℝ:=(|K|/|v|+1)/lam
  have ht:0<t:=by unfold t;positivity
  have hh:=hBound t ht
  rw [hall (show t∈Ioi (0:ℝ) from ht)] at hh
  change |v*Real.exp (lam*t)|≤K at hh
  rw [abs_mul,abs_of_pos (Real.exp_pos _)] at hh
  have he:lam*t< Real.exp (lam*t):=by linarith [Real.add_one_le_exp (lam*t)]
  have htval:lam*t=|K|/|v|+1:=by unfold t;field_simp
  have hm:=mul_lt_mul_of_pos_left he hv
  rw [htval] at hm
  have hx:|v| *(|K|/|v|+1)=|K|+|v| :=by field_simp
  rw [hx] at hm
  rw [htval] at hh
  linarith [le_abs_self K]

#print axioms actualPalmScalarInitialExponential
#print axioms actualPalmScalarBoundedExponentialZero
end
end ASEPTwoPin
