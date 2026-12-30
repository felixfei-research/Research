import ASEP1DWeakEndpointInitialDual
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
theorem boundedVolterra_massEstimate (f B:ℝ→ℝ) (F M lam T:ℝ) (hF:0≤F) (hM:0≤M) (hlam:0<lam) (hT:0≤T)
    (hLam:lam*T=1/2) (hf:∀t,|f t|≤F) (hB:∀t∈Icc 0 T,|B t|≤M)
    (hI:∀t,0≤t→IntervalIntegrable f volume 0 t)
    (hE:∀t∈Icc 0 T,f t=F-B t+lam*(∫s in 0..t,f s)):
    F≤6*M:=by
  have hLower(t:ℝ)(ht:t∈Icc 0 T):F/2-M≤f t:=by
    have hB':B t≤M:=(le_abs_self _).trans (hB t ht)
    have H:-(F*t)≤∫s in 0..t,f s:=by
      have h:=intervalIntegral.integral_mono_on ht.1 intervalIntegrable_const (hI t ht.1) (fun s hs=>neg_le_of_abs_le (hf s))
      rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at h
      linarith
    have H1:=mul_le_mul_of_nonneg_left H hlam.le
    have H2:=mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hlam.le hF)
    have h2:lam*F*T=F/2:=by rw [mul_comm lam F,mul_assoc,hLam];ring
    have E:=hE t ht
    nlinarith only [H1,H2,h2,E,hB']
  have H: T*(F/2-M)≤∫s in 0..T,f s:=by
    have h:=intervalIntegral.integral_mono_on hT intervalIntegrable_const (hI T hT) hLower
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at h
    exact h
  have H1:=mul_le_mul_of_nonneg_left H hlam.le
  rw [←mul_assoc,hLam] at H1
  have E:=hE T ⟨hT,le_rfl⟩
  have hBT:B T≤M:=(le_abs_self _).trans (hB T ⟨hT,le_rfl⟩)
  have hfT:f T≤F:=(le_abs_self _).trans (hf T)
  linarith only [H1,E,hBT,hfT]
#print axioms boundedVolterra_massEstimate
end
end ASEP1D
