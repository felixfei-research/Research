import ASEPActualLogKernelTail
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem referenceLog_split (n:ℕ) (a:ℝ) (ha:0<a) (z:UnitTorus2):
    referenceFiberLog n z≤Real.log (2+(n:ℝ)/a)+logNearRadius a z:=by
  let r:=physicalMomentumRadius z
  have hr:0≤r:=Real.sqrt_nonneg _
  have hna:0≤(n:ℝ)/a:=by positivity
  have hL:0<Real.log (2+(n:ℝ)/a):=Real.log_pos (by linarith)
  change Real.log (2+(n:ℝ)/r)≤_
  unfold logNearRadius
  change _≤Real.log (2+(n:ℝ)/a)+(if 0<r∧r<a then Real.log (a/r) else 0)
  by_cases h:r=0
  · have h1:¬(0<r∧r<a):=by simp [h]
    rw [if_neg h1,h]
    norm_num
    exact Real.log_le_log (by norm_num) (by linarith)
  · have hr':0<r:=lt_of_le_of_ne hr (Ne.symm h)
    by_cases hrA:r<a
    · rw [if_pos ⟨hr',hrA⟩,←Real.log_mul (by linarith:2+(n:ℝ)/a≠0) (ne_of_gt (div_pos ha hr'))]
      apply Real.log_le_log (by positivity)
      have hle:1≤a/r:=(le_div_iff₀ hr').2 (by simpa using hrA.le)
      have he:(2+(n:ℝ)/a)*(a/r)=2*(a/r)+(n:ℝ)/r:=by field_simp
      linarith
    · rw [if_neg (fun h=>hrA h.2),add_zero]
      apply Real.log_le_log (by positivity)
      gcongr
      exact le_of_not_gt hrA

theorem actualGreenLIntegralBound (lam:ℝ) (hlam:0<lam):
    (∫⁻ z:UnitTorus2,ENNReal.ofReal (actualGreenKernel lam z))≤ENNReal.ofReal (greenLogFactor lam):=by
  rw [←ofReal_integral_eq_lintegral_ofReal (actualGreenKernel_integrable lam hlam) (Eventually.of_forall (actualGreenKernel_nonneg lam hlam))]
  exact ENNReal.ofReal_le_ofReal (actualScalarGreenLogBound lam hlam)

theorem shiftedLogGreenSplit (n:ℕ) (lam a:ℝ) (hlam:0<lam) (ha:0<a) (ha1:a≤1) (p:UnitTorus2):
    (∫⁻ z:UnitTorus2,ENNReal.ofReal (referenceFiberLog n (p+z)*actualGreenKernel lam z))≤
       ENNReal.ofReal (Real.log (2+(n:ℝ)/a))*ENNReal.ofReal (greenLogFactor lam)+
       ENNReal.ofReal lam⁻¹*(2*ENNReal.ofReal (a^2)):=by
  let L:=Real.log (2+(n:ℝ)/a)
  have hL:0≤L:=by
    unfold L;apply Real.log_nonneg
    have h:0≤(n:ℝ)/a:=by positivity
    linarith
  have hge (z:UnitTorus2):actualGreenKernel lam z≤lam⁻¹:=
    (inv_le_inv₀ (add_pos_of_pos_of_nonneg hlam (scalarTorusSymbol_nonneg z)) hlam).2 (le_add_of_nonneg_right (scalarTorusSymbol_nonneg z))
  apply le_trans (lintegral_mono (show ∀ z:UnitTorus2,ENNReal.ofReal (referenceFiberLog n (p+z)*actualGreenKernel lam z)≤
      ENNReal.ofReal L*ENNReal.ofReal (actualGreenKernel lam z)+ENNReal.ofReal lam⁻¹*ENNReal.ofReal (logNearRadius a (p+z)) from by
    intro z
    have hh:=mul_le_mul_of_nonneg_right (referenceLog_split n a ha (p+z)) (actualGreenKernel_nonneg lam hlam z)
    calc
      _≤ENNReal.ofReal ((L+logNearRadius a (p+z))*actualGreenKernel lam z):=ENNReal.ofReal_le_ofReal hh
      _=ENNReal.ofReal L*ENNReal.ofReal (actualGreenKernel lam z)+
          ENNReal.ofReal (logNearRadius a (p+z))*ENNReal.ofReal (actualGreenKernel lam z):=by
          rw [add_mul,ENNReal.ofReal_add (mul_nonneg hL (actualGreenKernel_nonneg lam hlam z)) (by exact mul_nonneg (logNearRadius_nonneg a ha _) (actualGreenKernel_nonneg lam hlam z)),
            ENNReal.ofReal_mul hL,ENNReal.ofReal_mul (logNearRadius_nonneg a ha _)]
      _≤_:=add_le_add_left (by rw [mul_comm];exact mul_le_mul_right' (ENNReal.ofReal_le_ofReal (hge z)) _) _))
  have h1:Measurable (fun z:UnitTorus2=>ENNReal.ofReal L*ENNReal.ofReal (actualGreenKernel lam z)):=
    measurable_const.mul (actualGreenKernel_cont lam hlam).measurable.ennreal_ofReal
  have h2:Measurable (fun z:UnitTorus2=>ENNReal.ofReal lam⁻¹*ENNReal.ofReal (logNearRadius a (p+z))):=
    measurable_const.mul ((logNearRadius_measurable a).comp (measurable_const.add measurable_id)).ennreal_ofReal
  rw [lintegral_add_left h1,lintegral_const_mul _ ((actualGreenKernel_cont lam hlam).measurable.ennreal_ofReal),
    lintegral_const_mul (ENNReal.ofReal lam⁻¹) (f:=fun z:UnitTorus2=>ENNReal.ofReal (logNearRadius a (p+z))) (((logNearRadius_measurable a).comp (measurable_const.add measurable_id)).ennreal_ofReal)]
  exact add_le_add (mul_le_mul_left' (actualGreenLIntegralBound lam hlam) _) (mul_le_mul_left' (logNearRadius_integral a ha ha1 p) _)

theorem actualShiftedLogGreenSmall (n:ℕ) (hn:0<n) (lam:ℝ) (hlam:0<lam) (hlam1:lam≤1) (p:UnitTorus2):
    (∫⁻ z:UnitTorus2,ENNReal.ofReal (referenceFiberLog n (p+z)/(lam+scalarTorusSymbol z)))≤
       ENNReal.ofReal (12*(Real.log (2+(n:ℝ)/lam))^2):=by
  let a:=√lam
  have ha:0<a:=Real.sqrt_pos.2 hlam
  have ha1:a≤1:=by dsimp [a];exact (Real.sqrt_le_iff).2 ⟨by norm_num,by simpa using hlam1⟩
  have hn':1≤(n:ℝ):=by exact_mod_cast hn
  have hLam:a^2=lam:=Real.sq_sqrt hlam.le
  have hG:greenLogFactor lam≤4*Real.log (2+(n:ℝ)/a):=by
    have h:=greenLogFactor_ratio 1 a (by norm_num) ha
    rw [hLam] at h
    norm_num at h
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.log_le_log (by positivity)
    rw [←one_div]
    gcongr
  have hL:1/2≤Real.log (2+(n:ℝ)/a):=by
    apply log_two_half.trans
    apply Real.log_le_log (by norm_num)
    have h:0≤(n:ℝ)/a:=by positivity
    linarith
  have hLa:Real.log (2+(n:ℝ)/a)≤Real.log (2+(n:ℝ)/lam):=by
    apply Real.log_le_log (by positivity)
    gcongr
    nlinarith
  have he:ENNReal.ofReal lam⁻¹*(2*ENNReal.ofReal (a^2))=2:=by
    rw [hLam,ENNReal.ofReal_inv_of_pos hlam,mul_comm,mul_assoc,ENNReal.mul_inv_cancel (ne_of_gt (ENNReal.ofReal_pos.2 hlam)) ENNReal.ofReal_ne_top,mul_one]
  simp_rw [div_eq_mul_inv]
  change (∫⁻ z:UnitTorus2,ENNReal.ofReal (referenceFiberLog n (p+z)*actualGreenKernel lam z))≤_
  apply (shiftedLogGreenSplit n lam a hlam ha ha1 p).trans
  rw [he]
  apply le_trans (add_le_add_right (mul_le_mul_left' (ENNReal.ofReal_le_ofReal hG) _) 2)
  rw [←ENNReal.ofReal_mul (by linarith [hL]),←ENNReal.ofReal_ofNat (n:=2),←ENNReal.ofReal_add (by positivity) (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  rw [←div_eq_mul_inv]
  have hs:Real.log (2+(n:ℝ)/a)^2≤Real.log (2+(n:ℝ)/lam)^2:=
    (sq_le_sq₀ (by linarith [hL]) (by linarith [hL,hLa])).2 hLa
  nlinarith [sq_nonneg (Real.log (2+(n:ℝ)/a)-1/2)]

theorem actualShiftedLogGreenLarge (n:ℕ) (lam:ℝ) (hlam:1≤lam) (p:UnitTorus2):
    (∫⁻ z:UnitTorus2,ENNReal.ofReal (referenceFiberLog n (p+z)/(lam+scalarTorusSymbol z)))≤
       ENNReal.ofReal (16*(Real.log (2+(n:ℝ)/lam))^2):=by
  have hp:0<lam:=by linarith
  let L:=Real.log (2+(n:ℝ))
  let L0:=Real.log (2+(n:ℝ)/lam)
  have hL:0≤L:=by
    unfold L
    apply Real.log_nonneg
    have h:0≤(n:ℝ):=by positivity
    linarith
  have hL0:1/2≤L0:=by
    unfold L0
    apply log_two_half.trans
    apply Real.log_le_log (by norm_num)
    have h:0≤(n:ℝ)/lam:=by positivity
    linarith
  have hsplit (z:UnitTorus2):referenceFiberLog n z≤L+logNearRadius 1 z:=by
    simpa [L] using referenceLog_split n 1 zero_lt_one z
  have hpoint (z:UnitTorus2):referenceFiberLog n (p+z)/(lam+scalarTorusSymbol z)≤
    lam⁻¹*(L+logNearRadius 1 (p+z)):=by
    rw [div_eq_mul_inv,mul_comm _ (L+_)]
    apply mul_le_mul (hsplit _) _ (inv_nonneg.mpr (add_nonneg hp.le (scalarTorusSymbol_nonneg _))) (add_nonneg hL (logNearRadius_nonneg 1 zero_lt_one _))
    exact (inv_le_inv₀ (add_pos_of_pos_of_nonneg hp (scalarTorusSymbol_nonneg z)) hp).2 (le_add_of_nonneg_right (scalarTorusSymbol_nonneg z))
  apply le_trans (lintegral_mono (fun z=>ENNReal.ofReal_le_ofReal (hpoint z)))
  simp_rw [ENNReal.ofReal_mul (inv_nonneg.mpr hp.le),ENNReal.ofReal_add hL (logNearRadius_nonneg 1 zero_lt_one _)]
  have hm:Measurable (fun z:UnitTorus2=>ENNReal.ofReal (logNearRadius 1 (p+z))):=
    ((logNearRadius_measurable 1).comp (measurable_const.add measurable_id)).ennreal_ofReal
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
  apply le_trans (mul_le_mul_left' (add_le_add_left (logNearRadius_integral 1 zero_lt_one le_rfl p) _) _)
  norm_num
  rw [←ENNReal.ofReal_ofNat (n:=2),←ENNReal.ofReal_add hL (by norm_num),←ENNReal.ofReal_mul (inv_nonneg.mpr hp.le)]
  rw [←ENNReal.ofReal_ofNat (n:=16),←ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  have hLog:L≤Real.log lam+L0:=by
    unfold L L0
    rw [←Real.log_mul (ne_of_gt hp) (by positivity:2+(n:ℝ)/lam≠0)]
    apply Real.log_le_log (by positivity)
    have he:lam*(2+(n:ℝ)/lam)=2*lam+(n:ℝ):=by field_simp
    linarith
  have hlog:Real.log lam/lam≤1:=(div_le_iff₀ hp).2 (by linarith [Real.log_le_sub_one_of_pos hp])
  have hL0ratio:L0/lam≤L0:=(div_le_iff₀ hp).2 (by nlinarith)
  have h2:(2:ℝ)/lam≤2:=(div_le_iff₀ hp).2 (by linarith)
  have hh:(L+2)/lam≤L0+3:=by
    rw [add_div]
    have hm: L/lam≤(Real.log lam+L0)/lam:=(div_le_div_iff_of_pos_right hp).2 hLog
    rw [add_div] at hm
    linarith
  rw [mul_comm,←div_eq_mul_inv]
  exact hh.trans (by nlinarith [sq_nonneg (L0-1/2)])

theorem actualShiftedLogGreen (n:ℕ) (hn:0<n) (lam:ℝ) (hlam:0<lam) (p:UnitTorus2):
    (∫⁻ z:UnitTorus2,ENNReal.ofReal (referenceFiberLog n (p+z)/(lam+scalarTorusSymbol z)))≤
       ENNReal.ofReal (16*(Real.log (2+(n:ℝ)/lam))^2):=by
  by_cases h:lam≤1
  · exact (actualShiftedLogGreenSmall n hn lam hlam h p).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)))
  · exact actualShiftedLogGreenLarge n lam (le_of_not_ge h) p

#print axioms actualShiftedLogGreenSmall
#print axioms actualShiftedLogGreen
end
end ASEPTwoPin
