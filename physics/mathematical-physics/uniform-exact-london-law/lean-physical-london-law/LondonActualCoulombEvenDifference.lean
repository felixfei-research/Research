import LondonActualCoulombFourthDerivative
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6500000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def londonCentralSecond (f:ℝ→ℝ):ℝ:=f 1+f (-1)-2*f 0

/-- Central second-difference bound derived from the mean-value
theorem, using actual first and second derivatives. -/
lemma actual_london_central_second_diff_bound (f g h:ℝ→ℝ){M:ℝ}(hM:0≤M)
    (hfg:∀t∈Icc (-1:ℝ) 1,HasDerivAt f (g t) t)
    (hgh:∀t∈Icc (-1:ℝ) 1,HasDerivAt g (h t) t)
    (hB:∀t∈Icc (-1:ℝ) 1,|h t|≤M):
    |londonCentralSecond f|≤2*M:=by
  have hC1:ContinuousOn f (Icc (0:ℝ) 1):=fun t ht=>(hfg t ⟨by linarith [ht.1],ht.2⟩).continuousAt.continuousWithinAt
  have hC2:ContinuousOn f (Icc (-1:ℝ) 0):=fun t ht=>(hfg t ⟨ht.1,by linarith [ht.2]⟩).continuousAt.continuousWithinAt
  obtain ⟨c1,hc1,H1⟩:=exists_hasDerivAt_eq_slope f g (show (0:ℝ)<1 by norm_num) hC1 (fun t ht=>hfg t ⟨by linarith [ht.1],ht.2.le⟩)
  obtain ⟨c2,hc2,H2⟩:=exists_hasDerivAt_eq_slope f g (show (-1:ℝ)<0 by norm_num) hC2 (fun t ht=>hfg t ⟨ht.1.le,by linarith [ht.2]⟩)
  norm_num at H1 H2
  have hc1':c1∈Icc (-1:ℝ) 1:=⟨by linarith [hc1.1],hc1.2.le⟩
  have hc2':c2∈Icc (-1:ℝ) 1:=⟨hc2.1.le,by linarith [hc2.2]⟩
  have H:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=g) (f':=h) (s:=Icc (-1:ℝ) 1) (fun t ht=>(hgh t ht).hasDerivWithinAt)
    (fun t ht=>by simpa [Real.norm_eq_abs] using hB t ht) (convex_Icc _ _) hc2' hc1'
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by linarith [hc1.1,hc2.2]:0<c1-c2)] at H
  have Hdist:c1-c2≤2:=by linarith [hc1.2,hc2.1]
  have Hbound:=H.trans (mul_le_mul_of_nonneg_left Hdist hM)
  have hEq:g c1-g c2=londonCentralSecond f:=by unfold londonCentralSecond; rw [H1,H2]; ring
  rw [hEq] at Hbound
  linarith

lemma actual_london_coulomb_path_separation (a x z:E)
    (ha:0<‖a‖)(hx:‖x‖≤‖a‖/10)(hz:‖z‖≤‖a‖/10)
    (t s:ℝ)(ht:t∈Icc (-1:ℝ) 1)(hs:s∈Icc (-1:ℝ) 1):
    ‖a‖/2≤‖a+t•x+s•z‖:=by
  have hA:‖a‖≤‖a+t•x+s•z‖+‖t•x+s•z‖:=by
    have H:=norm_sub_le (a+t•x+s•z) (t•x+s•z)
    rw [show a+t•x+s•z-(t•x+s•z)=a by abel] at H
    exact H
  have HT:=norm_add_le (t•x) (s•z)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs] at HT
  have Ht:=mul_le_mul_of_nonneg_right (abs_le.mpr ht) (norm_nonneg x)
  have Hs:=mul_le_mul_of_nonneg_right (abs_le.mpr hs) (norm_nonneg z)
  linarith only [hA,HT,Ht,Hs,hx,hz,ha]

def londonCoulombDoubleCentral (a x z:E):ℝ:=
  londonCentralSecond (fun s=>londonCentralSecond (fun t=>londonCoulombRaw (a+t•x+s•z)))

/-- Literal physical mixed second difference in each coordinate
of the true inverse-distance Coulomb kernel. The r^(-5) fourth
derivative factor is proved, not a per-pair input. -/
theorem actual_london_coulomb_double_central_bound (a x z:E)
    (ha:0<‖a‖)(hx:‖x‖≤‖a‖/10)(hz:‖z‖≤‖a‖/10):
    |londonCoulombDoubleCentral a x z|≤26112*‖x‖^2*‖z‖^2*(‖a‖^5)⁻¹:=by
  let U:=6528*‖x‖^2*‖z‖^2*(‖a‖^5)⁻¹
  have hU:0≤U:=by unfold U; positivity
  have hPath:∀t s:ℝ,t∈Icc (-1:ℝ) 1→s∈Icc (-1:ℝ) 1→a+t•x+s•z≠0:=by
    intro t s ht hs
    exact norm_ne_zero_iff.mp (ne_of_gt ((show 0<‖a‖/2 by positivity).trans_le (actual_london_coulomb_path_separation a x z ha hx hz t s ht hs)))
  have h4:∀t s:ℝ,t∈Icc (-1:ℝ) 1→s∈Icc (-1:ℝ) 1→
      |londonCoulombDirectional4 z x (a+s•z+t•x)|≤U:=by
    intro t s ht hs
    have hEq:a+s•z+t•x=a+t•x+s•z:=by abel
    rw [hEq]
    have H:=actual_london_coulomb_directional4_bound (a+t•x+s•z) z x (hPath t s ht hs)
    have hPos:0<(‖a‖/2)^5:=by positivity
    have hp:0<‖a+t•x+s•z‖^5:=pow_pos (norm_pos_iff.mpr (hPath t s ht hs)) 5
    have hGeom:=pow_le_pow_left₀ (show 0≤‖a‖/2 by positivity) (actual_london_coulomb_path_separation a x z ha hx hz t s ht hs) 5
    have HI: (‖a+t•x+s•z‖^5)⁻¹≤((‖a‖/2)^5)⁻¹:=(inv_le_inv₀ hp hPos).2 hGeom
    calc
      _≤204*‖z‖^2*‖x‖^2*(‖a+t•x+s•z‖^5)⁻¹:=H
      _≤204*‖z‖^2*‖x‖^2*((‖a‖/2)^5)⁻¹:=mul_le_mul_of_nonneg_left HI (by positivity)
      _=U:=by unfold U; field_simp [ha.ne']; ring
  let f:=fun s:ℝ=>londonCentralSecond (fun t=>londonCoulombRaw (a+t•x+s•z))
  let g:=fun s:ℝ=>londonCentralSecond (fun t=>londonCoulombDirectional1 z (a+t•x+s•z))
  let h:=fun s:ℝ=>londonCentralSecond (fun t=>londonCoulombDirectional2 z (a+t•x+s•z))
  have hfg:∀s∈Icc (-1:ℝ) 1,HasDerivAt f (g s) s:=by
    intro s hs
    have H1:=actual_london_coulomb_directional1_deriv (a+(1:ℝ)•x) z s (hPath 1 s (by norm_num) hs)
    have H2:=actual_london_coulomb_directional1_deriv (a+(-1:ℝ)•x) z s (hPath (-1) s (by norm_num) hs)
    have H0:=actual_london_coulomb_directional1_deriv (a+(0:ℝ)•x) z s (hPath 0 s (by norm_num) hs)
    exact (H1.add H2).sub (H0.const_mul 2)
  have hgh:∀s∈Icc (-1:ℝ) 1,HasDerivAt g (h s) s:=by
    intro s hs
    have H1:=actual_london_coulomb_directional2_deriv (a+(1:ℝ)•x) z s (hPath 1 s (by norm_num) hs)
    have H2:=actual_london_coulomb_directional2_deriv (a+(-1:ℝ)•x) z s (hPath (-1) s (by norm_num) hs)
    have H0:=actual_london_coulomb_directional2_deriv (a+(0:ℝ)•x) z s (hPath 0 s (by norm_num) hs)
    exact (H1.add H2).sub (H0.const_mul 2)
  have hBound:∀s∈Icc (-1:ℝ) 1,|h s|≤2*U:=by
    intro s hs
    let F:=fun t:ℝ=>londonCoulombDirectional2 z (a+s•z+t•x)
    let G:=fun t:ℝ=>londonCoulombDirectional3 z x (a+s•z+t•x)
    let H:=fun t:ℝ=>londonCoulombDirectional4 z x (a+s•z+t•x)
    have hEq:∀t:ℝ,a+s•z+t•x=a+t•x+s•z:=fun t=>by abel
    have hF:∀t∈Icc (-1:ℝ) 1,HasDerivAt F (G t) t:=by
      intro t ht
      exact actual_london_coulomb_directional3_deriv (a+s•z) z x t (by rw [hEq]; exact hPath t s ht hs)
    have hG:∀t∈Icc (-1:ℝ) 1,HasDerivAt G (H t) t:=by
      intro t ht
      exact actual_london_coulomb_directional4_deriv (a+s•z) z x t (by rw [hEq]; exact hPath t s ht hs)
    have hb:∀t∈Icc (-1:ℝ) 1,|H t|≤U:=fun t ht=>h4 t s ht hs
    have HB:=actual_london_central_second_diff_bound F G H hU hF hG hb
    have Heq:h s=londonCentralSecond F:=by
      unfold h londonCentralSecond F
      simp_rw [hEq]
    rwa [Heq]
  have HH:=actual_london_central_second_diff_bound f g h (by positivity:0≤2*U) hfg hgh hBound
  change |londonCentralSecond f|≤_
  exact HH.trans_eq (by unfold U; ring)

#print axioms actual_london_coulomb_double_central_bound
end
end LondonLower
