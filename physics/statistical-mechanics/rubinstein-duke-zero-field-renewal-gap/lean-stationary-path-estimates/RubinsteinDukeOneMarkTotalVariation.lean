import RubinsteinDukeOneMarkSizeBias

open Finset
open scoped BigOperators
namespace RubinsteinDuke

/-- The exact product-measure first absolute centered particle-count
moment is bounded by the standard deviation, proved by finite weighted
Cauchy–Schwarz and the exact variance formula. -/
theorem rd_particle_number_mean_abs_deviation_bound (n:ℕ)(ρ:ℝ)(hρ:0≤ρ)(hρ':ρ≤1):
    rdExpectation ρ (fun S:Finset (Fin (n+1))=>|rdParticleNumber S-ρ*rdLength n|)≤
      Real.sqrt (rdLength n*ρ*(1-ρ)):=by
  let X:=Finset (Fin (n+1))
  let w:X→ℝ:=rdProductWeight ρ
  let Y:X→ℝ:=fun S=>rdParticleNumber S-ρ*rdLength n
  have hw:∀ S,0≤w S:=rdProductWeight_nonnegative ρ hρ hρ'
  have h0:0≤∑ S:X,w S*|Y S|:=Finset.sum_nonneg (fun S _=>mul_nonneg (hw S) (abs_nonneg _))
  have hVar:0≤rdLength n*ρ*(1-ρ):=mul_nonneg (mul_nonneg (rd_length_pos n).le hρ) (sub_nonneg.mpr hρ')
  change (∑ S:X,w S*|Y S|)≤Real.sqrt (rdLength n*ρ*(1-ρ))
  apply (Real.le_sqrt h0 hVar).mpr
  let f:X→ℝ:=fun S=>Real.sqrt (w S)
  let g:X→ℝ:=fun S=>Real.sqrt (w S)*|Y S|
  have H:=Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  have hFG:∀ S:X,f S*g S=w S*|Y S|:=by
    intro S
    unfold f g
    rw [←mul_assoc,←pow_two,Real.sq_sqrt (hw S)]
  have hF:∀ S:X,f S^2=w S:=fun S=>Real.sq_sqrt (hw S)
  have hG:∀ S:X,g S^2=w S*(Y S)^2:=by
    intro S;unfold g;rw [mul_pow,Real.sq_sqrt (hw S),sq_abs]
  simp_rw [hFG,hF,hG] at H
  have hm: (∑ S:X,w S)=1:=by
    have hh:=rdExpectation_one (ι:=Fin (n+1)) ρ
    change (∑ S:X,w S*1)=1 at hh
    simpa using hh
  have hV:(∑ S:X,w S*(Y S)^2)=rdLength n*ρ*(1-ρ):=rd_particle_number_exact_variance n ρ
  rwa [hm,hV,one_mul] at H

/-- Actual total-variation estimate in the paper. For every [0,1]-valued
occupation test, its expectation under the normalized one-mark law
differs from stationary product expectation by at most sqrt(L chi)/(2 rho L).
This accounts for the size-bias cost before taking any survival limit. -/
theorem rd_one_mark_occupation_tv_bound (n:ℕ)(d:ℝ)(hd:0<d)
    (F:Finset (Fin (n+1))→ℝ)(hF:∀ S,0≤F S ∧ F S≤1):
    |rdOneMarkOccupationExpectation n d F-rdExpectation (occDensity d) F|≤
       Real.sqrt (rdLength n*occDensity d*(1-occDensity d))/(2*occDensity d*rdLength n):=by
  let ρ:=occDensity d
  let m:=ρ*rdLength n
  let X:=Finset (Fin (n+1))
  let Y:X→ℝ:=fun S=>rdParticleNumber S-m
  let E:=rdExpectation (ι:=Fin (n+1)) ρ
  have hρ:0<ρ:=by unfold ρ occDensity;positivity
  have hρ':ρ≤1:=(rdOccDensity_interval d hd.le).2
  have hm:0<m:=mul_pos hρ (rd_length_pos n)
  have Hm:E (rdParticleNumber (n:=n))=m:=rdParticleNumber_mean n ρ
  have H1:E (fun _:X=>1)=1:=rdExpectation_one ρ
  have hY:E Y=0:=by
    have h:Y=rdParticleNumber (n:=n)-(m • (fun _:X=>(1:ℝ))) :=by funext S;change _=rdParticleNumber S-m*1;simp [Y]
    rw [h,map_sub,map_smul,Hm,H1,smul_eq_mul,mul_one,sub_self]
  have hEF:E (fun S=>Y S*(F S-1/2))=
      E (fun S=>rdParticleNumber S*F S)-m*E F:=by
    have H:(fun S=>Y S*(F S-1/2))=(fun S=>rdParticleNumber S*F S)-m • F-(1/2:ℝ) • Y:=by
      funext S
      change (rdParticleNumber S-m)*(F S-1/2)=rdParticleNumber S*F S-m*F S-(1/2)*(rdParticleNumber S-m)
      ring
    rw [H,map_sub,map_sub,map_smul,map_smul,hY,smul_eq_mul,smul_eq_mul,mul_zero,sub_zero]
  have hAbs:|E (fun S=>Y S*(F S-1/2))|≤E (fun S=>|Y S|)/2:=by
    change |∑ S:X,rdProductWeight ρ S*(Y S*(F S-1/2))|≤(∑ S:X,rdProductWeight ρ S*|Y S|)/2
    calc
      _≤∑ S:X,|rdProductWeight ρ S*(Y S*(F S-1/2))|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑ S:X,rdProductWeight ρ S * |Y S| * (1/2):=by
        apply Finset.sum_le_sum
        intro S _
        rw [abs_mul,abs_of_nonneg (rdProductWeight_nonnegative ρ hρ.le hρ' S),abs_mul,mul_assoc]
        have H:|F S-1/2|≤1/2:=abs_le.mpr ⟨by linarith [(hF S).1],by linarith [(hF S).2]⟩
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left H (abs_nonneg _)) (rdProductWeight_nonnegative ρ hρ.le hρ' S)
      _=_:=by rw [←Finset.sum_mul];ring
  rw [rd_one_mark_occupation_size_bias n d hd]
  change |E (fun S=>rdParticleNumber S*F S)/m-E F|≤Real.sqrt (rdLength n*ρ*(1-ρ))/(2*ρ*rdLength n)
  rw [show 2*ρ*rdLength n=2*m by dsimp [m];ring]
  rw [show E (fun S=>rdParticleNumber S*F S)/m-E F=
      (E (fun S=>rdParticleNumber S*F S)-m*E F)/m by field_simp [hm.ne']]
  rw [←hEF,abs_div,abs_of_pos hm]
  have hD: E (fun S=>|Y S|)≤Real.sqrt (rdLength n*ρ*(1-ρ)):=
    rd_particle_number_mean_abs_deviation_bound n ρ hρ.le hρ'
  calc
    _≤(E (fun S=>|Y S|)/2)/m:=div_le_div_of_nonneg_right hAbs hm.le
    _≤(Real.sqrt (rdLength n*ρ*(1-ρ))/2)/m:=div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hD (by norm_num)) hm.le
    _=_:=by ring

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_particle_number_mean_abs_deviation_bound
#print axioms RubinsteinDuke.rd_one_mark_occupation_tv_bound
