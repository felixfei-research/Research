import LLLShiftErrorTransfer
namespace LLLCharge

/-- Explicit absorption constants for the true comparison. E is the
residual squared detector perturbation after multiplying by M. -/
theorem coulomb_activation_absorption {M d C T E F Q : ℝ}
    (hM : 0<M) (hd : 1≤d) (hC : 0<C) (hT : 0≤T) (hQ : 0<Q)
    (hdM : d ≤ M/(8*C*(T+1))) (hE : E≤1/(8*C))
    (hLower : d ≤ 2*C*(T*d^2/M+Q*F+E)) :
    d/(4*C*Q) ≤ F := by
  have hp : 0 < 8*C*(T+1) := by positivity
  have HD := (le_div_iff₀ hp).mp hdM
  have HH : 8*C*T*d ≤ M := by
    linarith [mul_nonneg hC.le (show 0≤d by linarith)]
  have Hterm : 2*C*(T*d^2/M) ≤ d/4 := by
    have H := mul_le_mul_of_nonneg_right HH (show 0≤d by linarith)
    have K : 8*C*T*d*d/M ≤ d := (div_le_iff₀ hM).mpr (H.trans_eq (mul_comm _ _))
    linarith only [K,
      show 8*C*T*d*d/M = 4*(2*C*(T*d^2/M)) by ring]
  have HE := mul_le_mul_of_nonneg_left hE (show 0≤2*C by positivity)
  have hE' : 2*C*E≤1/4 := HE.trans_eq (by field_simp; norm_num)
  have hp' : 0 < 4*C*Q := by positivity
  apply (div_le_iff₀ hp').2
  have HL : d ≤ 2*C*(T*d^2/M) + F*(2*C*Q) + 2*C*E := hLower.trans_eq (by ring)
  nlinarith only [HL,Hterm,hE',hd,show F*(4*C*Q)=2*(F*(2*C*Q)) by ring]

#print axioms coulomb_activation_absorption
end LLLCharge
