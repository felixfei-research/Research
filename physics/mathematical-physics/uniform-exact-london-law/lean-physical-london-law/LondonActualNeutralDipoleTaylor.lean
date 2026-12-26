import LondonActualCoulombMixedDerivative
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6500000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def londonDipoleAngular (e x z:E):ℝ:=⟪x,z⟫_ℝ-3*⟪e,x⟫_ℝ*⟪e,z⟫_ℝ

lemma london_coulomb_mixed2_neg_left (x z v:E):
    londonCoulombMixed2 (-x) z v= -londonCoulombMixed2 x z v:=by
  unfold londonCoulombMixed2
  simp only [inner_neg_right]
  ring

/-- Exact rectangular mixed difference equals the genuine mixed
Hessian at an intermediate physical point, using two actual
mean-value arguments (not a Taylor premise). -/
lemma london_coulomb_rectangular_mvt (a x z:E)(ha:0<‖a‖)
    (hx:‖x‖≤‖a‖/10)(hz:‖z‖≤‖a‖/10):
    ∃t u:ℝ,t∈Ioo (0:ℝ) 1 ∧ u∈Ioo (0:ℝ) 1 ∧
      londonCoulombRaw (a+x+z)-londonCoulombRaw (a+x)-londonCoulombRaw (a+z)+londonCoulombRaw a=
      londonCoulombMixed2 x z (a+t•x+u•z):=by
  have hSep(t u:ℝ)(ht:t∈Icc (-1:ℝ) 1)(hu:u∈Icc (-1:ℝ) 1):a+t•x+u•z≠0:=by
    exact norm_ne_zero_iff.mp (ne_of_gt ((show 0<‖a‖/2 by positivity).trans_le
      (actual_london_coulomb_path_separation a x z ha hx hz t u ht hu)))
  have hIn(t:ℝ)(ht:t∈Icc (0:ℝ) 1):t∈Icc (-1:ℝ) 1:=⟨by linarith [ht.1],ht.2⟩
  let F:=fun t:ℝ=>londonCoulombRaw (a+z+t•x)-londonCoulombRaw (a+t•x)
  let F':=fun t:ℝ=>londonCoulombDirectional1 x (a+z+t•x)-londonCoulombDirectional1 x (a+t•x)
  have hF:∀t∈Icc (0:ℝ) 1,HasDerivAt F (F' t) t:=by
    intro t ht
    have H1:a+z+t•x≠0:=by
      rw [show a+z+t•x=a+t•x+(1:ℝ)•z by simp; abel]
      exact hSep t 1 (hIn _ ht) (by norm_num)
    have H2:a+t•x≠0:=by simpa using hSep t 0 (hIn _ ht) (by norm_num)
    exact (actual_london_coulomb_directional1_deriv (a+z) x t H1).sub (actual_london_coulomb_directional1_deriv a x t H2)
  obtain ⟨t,ht,Ht⟩:=exists_hasDerivAt_eq_slope F F' (show (0:ℝ)<1 by norm_num)
    (fun t ht=>(hF t ht).continuousAt.continuousWithinAt)
    (fun t ht=>hF t ⟨ht.1.le,ht.2.le⟩)
  have ht':t∈Icc (-1:ℝ) 1:=hIn t ⟨ht.1.le,ht.2.le⟩
  let G:=fun u:ℝ=>londonCoulombDirectional1 x (a+t•x+u•z)
  let G':=fun u:ℝ=>londonCoulombMixed2 x z (a+t•x+u•z)
  have hG:∀u∈Icc (0:ℝ) 1,HasDerivAt G (G' u) u:=fun u hu=>
    actual_london_coulomb_mixed2_deriv (a+t•x) x z u (hSep t u ht' (hIn _ hu))
  obtain ⟨u,hu,Hu⟩:=exists_hasDerivAt_eq_slope G G' (show (0:ℝ)<1 by norm_num)
    (fun u hu=>(hG u hu).continuousAt.continuousWithinAt)
    (fun u hu=>hG u ⟨hu.1.le,hu.2.le⟩)
  refine ⟨t,u,ht,hu,?_⟩
  norm_num [F,F',G,G'] at Ht Hu
  rw [show a+z+x=a+x+z by abel] at Ht
  rw [show a+z+t•x=a+t•x+z by abel] at Ht
  linarith only [Ht,Hu]

/-- Actual pointwise neutral Coulomb interaction minus its physical
dipole term, uniformly on the prescribed disjoint supports. No
assumed mixed Taylor estimate: derive the exact rectangular MVT,
then the uniform third mixed derivative bound and a second slope. -/
theorem actual_london_neutral_dipole_taylor (a x z:E)(ha:0<‖a‖)
    (hx:‖x‖≤‖a‖/10)(hz:‖z‖≤‖a‖/10):
    |londonNeutralPairPotential a x z + londonCoulombMixed2 x z a|≤
      384*‖x‖*‖z‖*(‖x‖+‖z‖)*(‖a‖^4)⁻¹:=by
  obtain ⟨t,u,ht,hu,H⟩:=london_coulomb_rectangular_mvt a (-x) z ha (by simpa using hx) hz
  have hV:londonNeutralPairPotential a x z= -londonCoulombMixed2 x z (a+t•(-x)+u•z):=by
    rw [←london_coulomb_mixed2_neg_left]
    unfold londonNeutralPairPotential
    simp_rw [actual_london_coulomb_raw_eq] at H
    rw [show a+ -x+z=a+z-x by abel,show a+ -x=a-x by abel] at H
    linarith only [H]
  let w:=t•(-x)+u•z
  have hw:‖w‖≤‖x‖+‖z‖:=by
    have hTri:=norm_add_le (t•(-x)) (u•z)
    rw [norm_smul,norm_smul,norm_neg,Real.norm_of_nonneg ht.1.le,Real.norm_of_nonneg hu.1.le] at hTri
    exact hTri.trans (add_le_add (by nlinarith [mul_nonneg (sub_nonneg.mpr ht.2.le) (norm_nonneg x)]) (by nlinarith [mul_nonneg (sub_nonneg.mpr hu.2.le) (norm_nonneg z)]))
  have hSep(v:ℝ)(hv:v∈Icc (0:ℝ) 1):‖a‖/2≤‖a+v•w‖:=by
    have htu(v t:ℝ)(hv:v∈Icc (0:ℝ) 1)(ht:t∈Ioo (0:ℝ) 1):v*t∈Icc (-1:ℝ) 1:=by
      refine ⟨by nlinarith [mul_nonneg hv.1 ht.1.le],?_⟩
      calc
        _≤1*t:=mul_le_mul_of_nonneg_right hv.2 ht.1.le
        _≤1:=by simpa using ht.2.le
    have hh:=actual_london_coulomb_path_separation a (-x) z ha (by simpa using hx) hz (v*t) (v*u) (htu v t hv ht) (htu v u hv hu)
    simpa only [w,smul_add,smul_smul,add_assoc] using hh
  let F:=fun v:ℝ=>londonCoulombMixed2 x z (a+v•w)
  let F':=fun v:ℝ=>londonCoulombMixed3 x z w (a+v•w)
  have hF:∀v∈Icc (0:ℝ) 1,HasDerivAt F (F' v) v:=by
    intro v hv
    exact actual_london_coulomb_mixed3_deriv a x z w v (norm_ne_zero_iff.mp (ne_of_gt ((show 0<‖a‖/2 by positivity).trans_le (hSep v hv))))
  obtain ⟨v,hv,Hv⟩:=exists_hasDerivAt_eq_slope F F' (show (0:ℝ)<1 by norm_num)
    (fun v hv=>(hF v hv).continuousAt.continuousWithinAt)
    (fun v hv=>hF v ⟨hv.1.le,hv.2.le⟩)
  have hv':v∈Icc (0:ℝ) 1:=⟨hv.1.le,hv.2.le⟩
  have hpos:0<‖a+v•w‖:=(show 0<‖a‖/2 by positivity).trans_le (hSep v hv')
  have hB:=actual_london_coulomb_mixed3_bound (a+v•w) x z w (norm_ne_zero_iff.mp hpos.ne')
  have hInv:(‖a+v•w‖^4)⁻¹≤((‖a‖/2)^4)⁻¹:=(inv_le_inv₀ (pow_pos hpos 4) (by positivity)).2
    (pow_le_pow_left₀ (by positivity) (hSep v hv') 4)
  have hBB:|F' v|≤384*‖x‖*‖z‖*(‖x‖+‖z‖)*(‖a‖^4)⁻¹:=by
    calc
      _≤24*‖x‖*‖z‖*‖w‖*(‖a+v•w‖^4)⁻¹:=hB
      _≤24*‖x‖*‖z‖*(‖x‖+‖z‖)*((‖a‖/2)^4)⁻¹:=by gcongr
      _=_:=by field_simp [ha.ne']; ring
  have hEq:londonNeutralPairPotential a x z+londonCoulombMixed2 x z a= -F' v:=by
    rw [hV]
    simp only [F,F',one_smul,zero_smul,add_zero,sub_zero,div_one] at Hv
    rw [show a+t•(-x)+u•z=a+w by unfold w; abel]
    unfold F'
    linarith only [Hv]
  rw [hEq,abs_neg]
  exact hBB

/-- The leading term is exactly the oriented dipole expression
r⁻³[(x·z)−3(e·x)(e·z)], e=a/r. -/
theorem actual_london_neutral_dipole_expansion (a x z:E)(ha:0<‖a‖)
    (hx:‖x‖≤‖a‖/10)(hz:‖z‖≤‖a‖/10):
    |londonNeutralPairPotential a x z-(‖a‖^3)⁻¹*londonDipoleAngular (‖a‖⁻¹ • a) x z|≤
      384*‖x‖*‖z‖*(‖x‖+‖z‖)*(‖a‖^4)⁻¹:=by
  have h5:(‖a‖^2:ℝ)^(-5/2:ℝ)=(‖a‖^5)⁻¹:=by
    rw [actual_london_normsq_rpow]; norm_num [Real.rpow_neg ha.le]
  have h3:(‖a‖^2:ℝ)^(-3/2:ℝ)=(‖a‖^3)⁻¹:=by
    rw [actual_london_normsq_rpow]; norm_num [Real.rpow_neg ha.le]
  have hEq:londonCoulombMixed2 x z a= -((‖a‖^3)⁻¹*londonDipoleAngular (‖a‖⁻¹ • a) x z):=by
    unfold londonCoulombMixed2 londonDipoleAngular
    rw [h5,h3]
    simp only [real_inner_smul_left]
    rw [real_inner_comm z x]
    field_simp [ha.ne']
    <;> ring
  have H:=actual_london_neutral_dipole_taylor a x z ha hx hz
  rwa [hEq,←sub_eq_add_neg] at H

#print axioms actual_london_neutral_dipole_taylor
#print axioms actual_london_neutral_dipole_expansion
end
end LondonLower
