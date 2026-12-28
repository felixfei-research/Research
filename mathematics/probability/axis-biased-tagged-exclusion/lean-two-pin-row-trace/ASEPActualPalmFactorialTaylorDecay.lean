import ASEPActualPalmGeneratorIteratedNorm
open Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualPalmTaylorEnvelope (m:ℕ) (r:ℝ) (n:ℕ):ℝ:=
  r^n*((m+n).factorial:ℝ)/((m.factorial:ℝ)*(n.factorial:ℝ))

theorem actualPalmTaylorEnvelopeNonneg (m:ℕ) (r:ℝ) (hr:0≤r) (n:ℕ):
    0≤actualPalmTaylorEnvelope m r n:=by unfold actualPalmTaylorEnvelope;positivity

theorem actualPalmTaylorEnvelopeRecurrence (m:ℕ) (r:ℝ) (n:ℕ):
    actualPalmTaylorEnvelope m r (n+1)=
      (r*(1+(m:ℝ)/((n:ℝ)+1)))*actualPalmTaylorEnvelope m r n:=by
  have hm:(m.factorial:ℝ)≠0:=by exact_mod_cast Nat.factorial_ne_zero m
  have hn:(n.factorial:ℝ)≠0:=by exact_mod_cast Nat.factorial_ne_zero n
  have hn1:(n:ℝ)+1≠0:=by positivity
  unfold actualPalmTaylorEnvelope
  rw [show m+(n+1)=m+n+1 by omega,Nat.factorial_succ,Nat.factorial_succ,pow_succ]
  push_cast
  field_simp
  ring

theorem actualPalmTaylorEnvelopeSummable (m:ℕ) (r:ℝ) (hr:0≤r) (hr1:r<1):
    Summable (actualPalmTaylorEnvelope m r):=by
  let q:ℝ:=(r+1)/2
  have hq:r<q:=by unfold q;linarith
  have hq1:q<1:=by unfold q;linarith
  have hlim:Tendsto (fun n:ℕ=>r*(1+(m:ℝ)/((n:ℝ)+1))) atTop (𝓝 r):=by
    have hT:=tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (m:ℝ)
    have hT':Tendsto (fun n:ℕ=>(m:ℝ)/((n:ℝ)+1)) atTop (𝓝 0):=by
      convert hT using 1
      · funext n;ring
      · ring
    simpa using (hT'.const_add 1).const_mul r
  have hsmall:∀ᶠ n:ℕ in atTop,r*(1+(m:ℝ)/((n:ℝ)+1))<q:=hlim.eventually (eventually_lt_nhds hq)
  apply summable_of_ratio_norm_eventually_le hq1
  filter_upwards [hsmall] with n hn
  rw [Real.norm_eq_abs,abs_of_nonneg (actualPalmTaylorEnvelopeNonneg m r hr (n+1)),Real.norm_eq_abs,abs_of_nonneg (actualPalmTaylorEnvelopeNonneg m r hr n),
    actualPalmTaylorEnvelopeRecurrence]
  exact mul_le_mul_of_nonneg_right hn.le (actualPalmTaylorEnvelopeNonneg m r hr n)

theorem actualPalmTaylorEnvelopeDecay (m:ℕ) (r:ℝ) (hr:0≤r) (hr1:r<1):
    Tendsto (actualPalmTaylorEnvelope m r) atTop (𝓝 0):=
  (actualPalmTaylorEnvelopeSummable m r hr hr1).tendsto_atTop_zero

#print axioms actualPalmTaylorEnvelopeSummable
#print axioms actualPalmTaylorEnvelopeDecay
end
end ASEPTwoPin
