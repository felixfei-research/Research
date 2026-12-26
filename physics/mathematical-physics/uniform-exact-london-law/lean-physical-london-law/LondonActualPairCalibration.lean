import LondonActualAssignmentLower

namespace LondonLower
noncomputable section
open scoped BigOperators
set_option maxHeartbeats 1200000
variable {ι:Type*} [Fintype ι]

lemma actual_abs_cross_sum (u v:ι→ℝ):
    (∑ i,|u i*v i|)≤Real.sqrt (euclidSq u)*Real.sqrt (euclidSq v):=by
  have H:=Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ:Finset ι) (fun i=>|u i|) (fun i=>|v i|)
  simp only [sq_abs,←abs_mul] at H
  have hn:0≤(∑ i,|u i*v i|):=Finset.sum_nonneg (fun i _=>abs_nonneg _)
  have hu:=actual_euclidSq_nonneg u
  have hv:=actual_euclidSq_nonneg v
  change (∑ i,|u i*v i|)^2≤euclidSq u*euclidSq v at H
  have E:(Real.sqrt (euclidSq u)*Real.sqrt (euclidSq v))^2=euclidSq u*euclidSq v:=by
    rw [mul_pow,Real.sq_sqrt hu,Real.sq_sqrt hv]
  rw [←E] at H
  exact (sq_le_sq₀ hn (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp H

/-- Actual two-source quadratic error under the uniform pair gap,
with no site number loss and no use of an absolute R^{-3} row sum. -/
theorem actual_pair_resolvent_error (w u v:ι→ℝ) {g:ℝ}
    (hg:0<g) (hw:∀i,0≤w i ∧ w i≤(2*g)⁻¹):
    |weightedSq w (fun i=>u i+v i)-weightedSq w u|≤
      (2*g)⁻¹*(2*Real.sqrt (euclidSq u)*Real.sqrt (euclidSq v)+euclidSq v):=by
  unfold weightedSq
  rw [←Finset.sum_sub_distrib]
  have E(i:ι): w i*(u i+v i)^2-w i*(u i)^2=w i*(2*u i*v i+(v i)^2):=by ring
  simp_rw [E]
  calc
    _≤∑ i,|w i*(2*u i*v i+(v i)^2)|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑ i,(2*g)⁻¹*(2*|u i*v i|+(v i)^2):=by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul,abs_of_nonneg (hw i).1]
      have H:=abs_add_le (2*(u i*v i)) (v i^2)
      rw [abs_mul (2:ℝ) (u i*v i),abs_of_nonneg (by norm_num:0≤(2:ℝ)),abs_of_nonneg (sq_nonneg (v i))] at H
      have H1:|2*u i*v i+(v i)^2|≤2*|u i*v i|+(v i)^2:=by
        rw [mul_assoc]
        exact H
      exact mul_le_mul (hw i).2 H1 (abs_nonneg _) (by positivity)
    _=(2*g)⁻¹*(2*(∑ i,|u i*v i|)+euclidSq v):=by
      unfold euclidSq
      rw [show (2:ℝ)*(∑ i,|u i*v i|)=∑ i,2*|u i*v i| by rw [Finset.mul_sum],
        ←Finset.sum_add_distrib,Finset.mul_sum]
    _≤_:=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have H:=mul_le_mul_of_nonneg_left (actual_abs_cross_sum u v) (by norm_num:0≤(2:ℝ))
      linarith only [H]

/-- Actual pair source is r^{-3}(u+v). The leading-source positive
two-site resolvent calibration is named, and the error is derived. -/
theorem actual_calibrated_pair_source (w u v:ι→ℝ)
    {g r U ε C δ:ℝ} (hg:0<g) (hr:0<r) (hU:0≤U) (hε:0≤ε)
    (hw:∀i,0≤w i ∧ w i≤(2*g)⁻¹)
    (hu:Real.sqrt (euclidSq u)≤U) (hv:Real.sqrt (euclidSq v)≤ε)
    (hLead:weightedSq w u≤C+δ):
    weightedSq w (fun i=>(r^3)⁻¹*(u i+v i))≤
      (C+δ+(2*g)⁻¹*(2*U*ε+ε^2))*(r^6)⁻¹:=by
  have hErr:=actual_pair_resolvent_error w u v hg hw
  have hErr1:weightedSq w (fun i=>u i+v i)-weightedSq w u≤
      (2*g)⁻¹*(2*Real.sqrt (euclidSq u)*Real.sqrt (euclidSq v)+euclidSq v):=
    (le_abs_self _).trans hErr
  have h1:=mul_le_mul hu hv (Real.sqrt_nonneg _) hU
  have h2:=pow_le_pow_left₀ (Real.sqrt_nonneg (euclidSq v)) hv 2
  rw [Real.sq_sqrt (actual_euclidSq_nonneg v)] at h2
  have H:weightedSq w (fun i=>u i+v i)≤C+δ+(2*g)⁻¹*(2*U*ε+ε^2):=by
    have H1:(2*g)⁻¹*(2*Real.sqrt (euclidSq u)*Real.sqrt (euclidSq v)+euclidSq v)≤
        (2*g)⁻¹*(2*U*ε+ε^2):=mul_le_mul_of_nonneg_left (by nlinarith only [h1,h2]) (by positivity)
    linarith only [hErr1,hLead,H1]
  rw [actual_weighted_sq_smul]
  rw [inv_pow,←pow_mul]
  have E:(r^6)⁻¹*(C+δ+(2*g)⁻¹*(2*U*ε+ε^2))=
      (C+δ+(2*g)⁻¹*(2*U*ε+ε^2))*(r^6)⁻¹:=by ring
  exact (mul_le_mul_of_nonneg_left H (by positivity)).trans_eq E

/-- The actual adaptive logarithmic cutoff gives a uniform relative
atomic error once c A≥7, a permissible fixed choice in the paper. -/
theorem actual_log_cutoff_relative {s R c A:ℝ} (hR:1≤R) (hs:R≤s) (hCA:7≤c*A):
    Real.exp (-c*(A*Real.log s))≤ R⁻¹*(s^6)⁻¹:=by
  have hs1:1≤s:=hR.trans hs
  have hsp:0<s:=lt_of_lt_of_le zero_lt_one hs1
  have hRp:0<R:=lt_of_lt_of_le zero_lt_one hR
  have hlog:0≤Real.log s:=Real.log_nonneg hs1
  have H: -c*(A*Real.log s)≤ -(7:ℝ)*Real.log s:=by
    nlinarith only [mul_le_mul_of_nonneg_right hCA hlog]
  have E:Real.exp (-(7:ℝ)*Real.log s)=(s^7)⁻¹:=by
    rw [neg_mul,Real.exp_neg,show (7:ℝ)*Real.log s=(7:ℕ)*Real.log s by norm_num,
      Real.exp_nat_mul,Real.exp_log hsp]
  have E':(s^7)⁻¹=s⁻¹*(s^6)⁻¹:=by
    field_simp [hsp.ne']
    <;> ring
  exact (Real.exp_le_exp.mpr H).trans (by
    rw [E,E']
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hRp hs) (by positivity))

#print axioms actual_abs_cross_sum
#print axioms actual_pair_resolvent_error
#print axioms actual_calibrated_pair_source
#print axioms actual_log_cutoff_relative
end
end LondonLower
