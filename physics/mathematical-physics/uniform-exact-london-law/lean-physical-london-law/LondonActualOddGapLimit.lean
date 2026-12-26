import LondonActualOddGapSmoothSquare
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6500000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma london_reg_k_basic {δ:ℝ}(hδ:0<δ)(x:E):0≤londonRegK δ x ∧ londonRegK δ x*‖x‖≤1:=by
  let s:=Real.sqrt (δ^2+‖x‖^2)
  have hs:0<s:=Real.sqrt_pos.2 (by positivity)
  have hss:s^2=δ^2+‖x‖^2:=Real.sq_sqrt (by positivity)
  have hr:‖x‖≤s:=by nlinarith only [hss,sq_nonneg δ,hs,norm_nonneg x]
  have hk:londonRegK δ x=s⁻¹:=by simp [londonRegK,londonSoftCoulomb,s]
  rw [hk]
  refine ⟨inv_nonneg.mpr hs.le,?_⟩
  rw [mul_comm,←div_eq_mul_inv,div_le_one hs]
  exact hr

/-- The whole p-orbital singular potential multiplied by the true
plane-vanishing test is dominated uniformly in regularization, even
at the origin and on the hyperplane. -/
theorem actual_london_odd_gap_potential_dom {δ:ℝ}(hδ:0<δ)(e x:E)(he:‖e‖=1)
    (F B:ℝ)(hB:0≤B)(hF:|F|≤B*|inner ℝ e x|):
    |londonOddGapPotential δ e x*F^2|≤F^2/4+3*B^2*‖x‖+B^2:=by
  let K:=londonRegK δ x
  let r:=‖x‖
  let t:=inner ℝ e x
  let den:=δ^2+t^2
  have hd:0<den:=by unfold den;positivity
  have hr:0≤r:=norm_nonneg _
  have hta:|t|≤r:=by simpa [t,r,he] using abs_real_inner_le_norm e x
  have hFt:F^2≤B^2*t^2:=by
    have H:=pow_le_pow_left₀ (abs_nonneg F) hF 2
    rw [mul_pow,sq_abs,sq_abs] at H
    exact H
  have hFr:F^2≤B^2*r^2:=by
    have H:=pow_le_pow_left₀ (abs_nonneg t) hta 2
    rw [sq_abs] at H
    exact hFt.trans (mul_le_mul_of_nonneg_left H (sq_nonneg B))
  have hK:0≤K ∧ K*r≤1:=london_reg_k_basic hδ x
  have hKr:K^2*r^2≤1:=by simpa [mul_pow] using pow_le_pow_left₀ (mul_nonneg hK.1 hr) hK.2 2
  have hKF:K*F^2≤B^2*r:=by
    calc
      _≤K*(B^2*r^2):=mul_le_mul_of_nonneg_left hFr hK.1
      _=(K*r)*(B^2*r):=by ring
      _≤1*(B^2*r):=mul_le_mul_of_nonneg_right hK.2 (by positivity)
      _=_:=one_mul _
  have hRatio:t^2/den≤1:=(div_le_one hd).mpr (by unfold den;exact le_add_of_nonneg_left (sq_nonneg δ))
  have hK0:0≤K:=hK.1
  let a:=K^2*r^2/4*F^2
  let c:=3*K/2*F^2
  let d:=K^3*r^2/2*F^2
  let s:=K*t^2/den*F^2
  let q:=δ^2/den^2*F^2
  have ha:0≤a:=by unfold a;positivity
  have hc:0≤c:=by unfold c;positivity
  have hd0:0≤d:=by unfold d;positivity
  have hs:0≤s:=by unfold s;positivity
  have hq:0≤q:=by unfold q;positivity
  have HA:a≤F^2/4:=by
    unfold a
    have H:=mul_le_mul_of_nonneg_right hKr (sq_nonneg F)
    linarith only [H]
  have HC:c≤3/2*B^2*r:=by unfold c;linarith only [hKF]
  have HD:d≤B^2*r/2:=by
    have H:=mul_le_mul_of_nonneg_right hKr (mul_nonneg hK.1 (sq_nonneg F))
    unfold d
    linarith only [H,hKF]
  have HS:s≤B^2*r:=by
    have H:=mul_le_mul_of_nonneg_left hRatio (mul_nonneg hK.1 (sq_nonneg F))
    unfold s
    calc
      _=(K*F^2)*(t^2/den):=by ring
      _≤K*F^2*1:=H
      _≤B^2*r:=by simpa using hKF
  have HQ:q≤B^2:=by
    unfold q
    calc
      _≤δ^2/den^2*(B^2*t^2):=mul_le_mul_of_nonneg_left hFt (by positivity)
      _=B^2*(δ^2*t^2/den^2):=by ring
      _≤B^2*1:=by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg B)
        apply (div_le_one (pow_pos hd _)).mpr
        unfold den
        nlinarith only [sq_nonneg (δ^2),sq_nonneg (t^2),mul_nonneg (sq_nonneg δ) (sq_nonneg t)]
      _=_:=mul_one _
  have Habs:|a-c+d-s+q|≤a+c+d+s+q:=by
    calc
      _≤|a-c+d-s|+|q|:=abs_add_le _ _
      _≤(|a-c+d|+|s|)+|q|:=by gcongr;rw [sub_eq_add_neg];simpa only [abs_neg] using (abs_add_le (a-c+d) (-s))
      _≤((|a-c|+|d|)+|s|)+|q|:=by gcongr;exact abs_add_le _ _
      _≤((|a|+|c|+|d|)+|s|)+|q|:=by gcongr;rw [sub_eq_add_neg];simpa only [abs_neg] using (abs_add_le a (-c))
      _=_:=by rw [abs_of_nonneg ha,abs_of_nonneg hc,abs_of_nonneg hd0,abs_of_nonneg hs,abs_of_nonneg hq]
  have hE:londonOddGapPotential δ e x*F^2=a-c+d-s+q:=by unfold londonOddGapPotential a c d s q K r t den;ring
  rw [hE]
  exact Habs.trans (by linarith only [HA,HC,HD,HS,HQ])

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- True pointwise limit of the regularized potential multiplied by
any scalar vanishing on the coordinate hyperplane. No exceptional
set argument is required. -/
theorem actual_london_odd_gap_potential_limit (e x:E)(F:ℝ)
    (hF:inner ℝ e x=0→F=0):
    Tendsto (fun n:ℕ=>londonOddGapPotential (1/((n:ℝ)+1)) e x*F^2) atTop
      (𝓝 ((1/4-2*‖x‖⁻¹)*F^2)):=by
  let t:=inner ℝ e x
  by_cases ht:t=0
  · have h0:F=0:=hF ht
    simp [h0]
  have hx:x≠0:=by intro H;apply ht;subst x;simp [t]
  have hr:0<‖x‖:=norm_pos_iff.mpr hx
  have hs:Tendsto (fun n:ℕ=>1/((n:ℝ)+1)) atTop (𝓝 (0:ℝ)):=tendsto_one_div_add_atTop_nhds_zero_nat
  have hk:Tendsto (fun n:ℕ=>londonRegK (1/((n:ℝ)+1)) x) atTop (𝓝 ‖x‖⁻¹):=by
    have H:=(actual_london_soft_newton_limit (0:E) x hx).1
    simpa [londonRegK,londonCoulombKernel] using H
  have hd:Tendsto (fun n:ℕ=>(1/((n:ℝ)+1))^2+t^2) atTop (𝓝 (t^2)):=by simpa using (hs.pow 2).add_const (t^2)
  have H:=((((hk.pow 2).mul_const (‖x‖^2)).div_const 4).sub ((hk.const_mul 3).div_const 2)).add (((hk.pow 3).mul_const (‖x‖^2)).div_const 2)
  have H2:=H.sub ((hk.mul_const (t^2)).div hd (pow_ne_zero _ ht))
  have H3:=(H2.add ((hs.pow 2).div (hd.pow 2) (pow_ne_zero _ (pow_ne_zero _ ht)))).mul_const (F^2)
  convert H3 using 1
  congr 1
  field_simp [hr.ne',ht]
  ring

#print axioms actual_london_odd_gap_potential_dom
#print axioms actual_london_odd_gap_potential_limit
end
end LondonLower
