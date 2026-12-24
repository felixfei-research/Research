import WallHeatActualDualCost
open Finset Real
noncomputable section
namespace PlanarWallHeat

def cost (A Eξ : ℝ) (m : ℕ) (r : ℕ→ℝ) (j : ℕ) :=
    (L A j)⁻¹+Real.sqrt (Eξ/(m:ℝ))*r j

/-- Actual final cost sum in Section 3.3; explicit universal constants
follow from the geometric prefix certificate, not an asserted sum bound. -/
theorem actual_total_cost (A Eu Eξ : ℝ) (m : ℕ) (r : ℕ→ℝ)
    (hA : 0<A) (hEu : 0≤Eu) (hEξ : 0≤Eξ) (hm : 0<m)
    (hr : ∀ j∈Finset.range m,0≤r j)
    (hprefix : ∑ j∈Finset.range m,(r j)^2≤(32/7:ℝ)*Eu) :
    (∑ j∈Finset.range m,cost A Eξ m r j)≤1/(15*A)+3*Real.sqrt (Eu*Eξ) := by
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range m) (fun _=>(1:ℝ)) r
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,card_range,mul_one] at hcs
  have hs : 0≤∑ j∈Finset.range m,r j := Finset.sum_nonneg hr
  have hsum : (∑ j∈Finset.range m,r j)≤Real.sqrt ((m:ℝ)*(32/7)*Eu) := by
    apply (sq_le_sq₀ hs (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by positivity)]
    nlinarith only [hcs,mul_le_mul_of_nonneg_left hprefix hmR.le]
  have hpart := mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg (Eξ/(m:ℝ)))
  rw [←Real.sqrt_mul (by positivity : 0≤Eξ/(m:ℝ))] at hpart
  have heq : Eξ/(m:ℝ)*((m:ℝ)*(32/7)*Eu)=(32/7:ℝ)*(Eu*Eξ) := by field_simp <;> ring
  rw [heq,Real.sqrt_mul (by norm_num : (0:ℝ)≤32/7)] at hpart
  have h3 : Real.sqrt (32/7:ℝ)≤3 := by
    apply (Real.sqrt_le_iff).mpr
    norm_num
  have hbound := mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg (Eu*Eξ))
  unfold cost
  rw [Finset.sum_add_distrib,←Finset.mul_sum]
  linarith [actual_geometric_inverse_lengths A m hA]

/-- The actual good subset count and dual estimate force multiscale
growth m² once the number of geometric intervals is sufficiently large. -/
theorem actual_multiscale_m2 (A Eu Eξ C : ℝ) (m : ℕ) (r : ℕ→ℝ) (G : Finset ℕ)
    (hA : 0<A) (hEu : 0≤Eu) (hEξ : 0≤Eξ) (hC : 0<C) (hm : 0<m)
    (hG : G⊆Finset.range m) (hcount : (3/4:ℝ)*(m:ℝ)≤G.card)
    (hr : ∀ j∈Finset.range m,0≤r j)
    (hprefix : ∑ j∈Finset.range m,(r j)^2≤(32/7:ℝ)*Eu)
    (hdual : (G.card:ℝ)^2≤8*C*A*(∑ j∈G,cost A Eξ m r j))
    (hlarge : 16*C/15≤(9/16:ℝ)*(m:ℝ)^2) :
    (3/(256*C))*(m:ℝ)^2≤A*Real.sqrt (Eu*Eξ) := by
  have hmR : 0≤(m:ℝ) := by positivity
  have hcost := actual_total_cost A Eu Eξ m r hA hEu hEξ hm hr hprefix
  have hnon : ∀ j∈Finset.range m,0≤cost A Eξ m r j := by
    intro j hj
    unfold cost L
    exact add_nonneg (by positivity) (mul_nonneg (Real.sqrt_nonneg _) (hr j hj))
  have hsubset := Finset.sum_le_sum_of_subset_of_nonneg hG (fun j hj _=>hnon j hj)
  have hD := hdual.trans (mul_le_mul_of_nonneg_left (hsubset.trans hcost) (by positivity : 0≤8*C*A))
  have hcnt := pow_le_pow_left₀ (by positivity : 0≤(3/4:ℝ)*(m:ℝ)) hcount 2
  have he : 8*C*A*(1/(15*A)+3*Real.sqrt (Eu*Eξ))=8*C/15+24*C*(A*Real.sqrt (Eu*Eξ)) := by field_simp; ring
  rw [he] at hD
  have hh : (9/32:ℝ)*(m:ℝ)^2≤24*C*(A*Real.sqrt (Eu*Eξ)) := by
    nlinarith only [hD,hcnt,hlarge]
  apply (mul_le_mul_iff_of_pos_right (show 0<24*C by positivity)).mp
  have hmul : (3/(256*C))*(m:ℝ)^2*(24*C)=(9/32:ℝ)*(m:ℝ)^2 := by field_simp; ring
  rw [hmul]
  linarith only [hh,show A*Real.sqrt (Eu*Eξ)*(24*C)=24*C*(A*Real.sqrt (Eu*Eξ)) by ring]

/-- The stopping index of the actual length sequence satisfies the
logarithmic lower count because L_m is the first length exceeding 1/2. -/
theorem actual_scale_count_log (A : ℝ) (m : ℕ) (hA : 0<A)
    (hEnd : 1/2<L A m) (hsmall : 2*Real.log 32≤Real.log (1/A)) :
    Real.log (1/A)/(2*Real.log 16)≤(m:ℝ) := by
  have hbound : 1/A≤32*(16:ℝ)^m := by
    apply (div_le_iff₀ hA).mpr
    unfold L at hEnd
    nlinarith only [hEnd]
  have hlog := Real.log_le_log (by positivity : 0<1/A) hbound
  rw [Real.log_mul (by norm_num : (32:ℝ)≠0) (by positivity : (16:ℝ)^m≠0),Real.log_pow] at hlog
  have hpos : 0<Real.log 16 := Real.log_pos (by norm_num)
  apply (div_le_iff₀ (by positivity : 0<2*Real.log 16)).mpr
  nlinarith only [hsmall,hlog]

/-- Actual logarithmic multiscale conclusion from the geometric count
and the finite cost argument (3.1). -/
theorem actual_log_multiscale (A Eu Eξ C : ℝ) (m : ℕ)
    (hA : 0<A) (hC : 0<C)
    (hEnd : 1/2<L A m) (hsmall : 2*Real.log 32≤Real.log (1/A))
    (hM : (3/(256*C))*(m:ℝ)^2≤A*Real.sqrt (Eu*Eξ)) :
    (3/(1024*C*(Real.log 16)^2))*(Real.log (1/A))^2≤A*Real.sqrt (Eu*Eξ) := by
  have hCount := actual_scale_count_log A m hA hEnd hsmall
  have hpos : 0<Real.log 16 := Real.log_pos (by norm_num)
  have hlog0 : 0≤Real.log (1/A) := by linarith [Real.log_pos (by norm_num : (1:ℝ)<32)]
  have hsq := pow_le_pow_left₀ (by positivity : 0≤Real.log (1/A)/(2*Real.log 16)) hCount 2
  have hh := mul_le_mul_of_nonneg_left hsq (by positivity : 0≤3/(256*C))
  have he : (3/(256*C))*(Real.log (1/A)/(2*Real.log 16))^2=
      (3/(1024*C*(Real.log 16)^2))*(Real.log (1/A))^2 := by
    field_simp [hC.ne',hpos.ne']
    ring
  rw [he] at hh
  exact hh.trans hM

#print axioms actual_total_cost
#print axioms actual_multiscale_m2
#print axioms actual_scale_count_log
#print axioms actual_log_multiscale
end PlanarWallHeat

