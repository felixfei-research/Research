import ASEPActualPalmScalarTaylorTwoSidedSmooth
open Filter Topology Set
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmScalarAnalyticFromDerivativeGrowthSmooth (F:ℝ→ℝ) (m:ℕ) (C K:ℝ)
    (hC:0≤C) (hK:0≤K) (hF:∀x>0,ContDiffAt ℝ (↑(⊤ : ℕ∞)) F x)
    (hDer:∀n:ℕ,∀x>0,|iteratedDeriv n F x|≤K*C^n*((m+n).factorial:ℝ)/(m.factorial:ℝ)):
    AnalyticOnNhd ℝ F (Ioi 0):=by
  intro t ht
  have ht':0<t:=ht
  let s:ℝ:=min (t/2) (1/(2*(C+1)))
  have hs:0<s:=by
    unfold s
    apply lt_min (by linarith)
    positivity
  let r:NNReal:=⟨s,hs.le⟩
  have hr:0<r:=hs
  have hrt:(r:ℝ)<t:=(min_le_left _ _).trans_lt (by linarith)
  have hrC:C*(r:ℝ)<1:=by
    have h1:C*(r:ℝ)≤C*(1/(2*(C+1))):=mul_le_mul_of_nonneg_left (min_le_right _ _) hC
    apply h1.trans_lt
    rw [mul_one_div,div_lt_iff₀ (by positivity:0<2*(C+1))]
    linarith
  apply actualPalmScalarTaylorAnalyticAt m C K hC hK F t r hr hrC
    (fun n=>iteratedDeriv n F t/(n.factorial:ℝ))
  · intro n
    rw [abs_div,abs_of_nonneg (by positivity:0≤(n.factorial:ℝ))]
    apply (div_le_div_of_nonneg_right (hDer n t ht') (by positivity)).trans_eq
    unfold actualPalmTaylorEnvelope
    ring
  · intro y hy k
    exact actualPalmScalarTaylorRemainderTwoSidedSmooth F t y ht' (hy.trans hrt) hF m C K hC hK hDer k

#print axioms actualPalmScalarAnalyticFromDerivativeGrowthSmooth
end
end ASEPTwoPin
