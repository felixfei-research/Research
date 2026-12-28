import ASEPActualBallRPSector
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualUnrestrictedRPFiniteLegL2 (n:ℕ) (hn:0<n) (f g:Finset Site→ℂ)
    (hf:Summable fun B=>‖f B‖^2) (S:Finset (Finset Site))
    (hc:∀ B∈S,B.card=n) (hg:∀ B∉S,g B=0) (hfcard:∀ B,B.card≠n→f B=0):
    ENNReal.ofReal (‖rForm f g (finiteTranslationSkewDomain S)‖^2)≤
      (24+9*(4608:ℝ≥0∞)^2)*(n:ℝ≥0∞)^2*complexExchangeEnergy n g*complexExchangeEnergy n f:=by
  classical
  let D:=finiteTranslationSkewDomain S
  let T:=D.image tyCloud
  rw [actualTranslationSkewExact,sub_eq_add_neg]
  change ENNReal.ofReal (‖formPSkew f g T+crossForm f g T+(-star (crossForm g f T))‖^2)≤_
  have hT:=actualFiniteTranslationDomainCard n S hc
  have hS:finiteSkewDomain S⊆T:=finiteTranslationSkewDomain_cover S
  have ha:=actualRowSkewOneL2Leg n f g S hc hg hfcard hf
  rw [←formPSkew_supported_leg_restrict f g S T hg hS] at ha
  have hfE:=rows_le_global_energy n f;have hgE:=rows_le_global_energy n g
  have ha':ENNReal.ofReal (‖formPSkew f g T‖^2)≤3*(2*(n:ℝ≥0∞)^2+(4608:ℝ≥0∞)^2)*complexExchangeEnergy n g*complexExchangeEnergy n f:=
    ha.trans (mul_le_mul' (mul_le_mul_left' hgE _) hfE)
  have hb:=actualTranslationConveyorCross n f g T hT
  have hb':ENNReal.ofReal (‖crossForm f g T‖^2)≤(n:ℝ≥0∞)^2*complexExchangeEnergy n g*complexExchangeEnergy n f:=hb.trans (mul_le_mul_left' hfE _)
  have hd:=actualTranslationConveyorCross n g f T hT
  have hd':ENNReal.ofReal (‖crossForm g f T‖^2)≤(n:ℝ≥0∞)^2*complexExchangeEnergy n f*complexExchangeEnergy n g:=hd.trans (mul_le_mul_left' hgE _)
  have hh:=ENNReal.ofReal_le_ofReal (threeTermNormSq (formPSkew f g T) (crossForm f g T) (-star (crossForm g f T)))
  simp only [norm_neg,norm_star] at hh
  rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_add (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _),ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)] at hh
  have h3:ENNReal.ofReal (3:ℝ)=3:=by norm_num
  rw [h3] at hh
  apply hh.trans
  have hn1:(1:ℝ≥0∞)≤(n:ℝ≥0∞):=by exact_mod_cast hn
  have hn2:(1:ℝ≥0∞)≤(n:ℝ≥0∞)^2:=by simpa only [pow_two,one_mul] using mul_le_mul' hn1 hn1
  have hC:(4608:ℝ≥0∞)^2≤(4608:ℝ≥0∞)^2*(n:ℝ≥0∞)^2:=by
    simpa only [mul_one] using mul_le_mul_left' hn2 ((4608:ℝ≥0∞)^2)
  calc
    _ ≤ 3*(3*(2*(n:ℝ≥0∞)^2+(4608:ℝ≥0∞)^2)*complexExchangeEnergy n g*complexExchangeEnergy n f+
      (n:ℝ≥0∞)^2*complexExchangeEnergy n g*complexExchangeEnergy n f+(n:ℝ≥0∞)^2*complexExchangeEnergy n f*complexExchangeEnergy n g):=
      mul_le_mul_left' (add_le_add (add_le_add ha' hb') hd') _
    _ ≤ 3*(3*(2*(n:ℝ≥0∞)^2+(4608:ℝ≥0∞)^2*(n:ℝ≥0∞)^2)*complexExchangeEnergy n g*complexExchangeEnergy n f+
      (n:ℝ≥0∞)^2*complexExchangeEnergy n g*complexExchangeEnergy n f+(n:ℝ≥0∞)^2*complexExchangeEnergy n f*complexExchangeEnergy n g):=
      mul_le_mul_left' (add_le_add (add_le_add (mul_le_mul' (mul_le_mul' (mul_le_mul_left' (add_le_add le_rfl hC) _) le_rfl) le_rfl) le_rfl) le_rfl) _
    _ = _ :=by ring

theorem actualUnrestrictedRPBothL2 (n:ℕ) (hn:0<n) (f g:Finset Site→ℂ) (hf:Summable fun B=>‖f B‖^2)
    (hg:Summable fun B=>‖g B‖^2) (hfcard:∀ B,B.card≠n→f B=0) (hgcard:∀ B,B.card≠n→g B=0):
    ENNReal.ofReal (‖actualRPFormL2 f g‖^2)≤
      (24+9*(4608:ℝ≥0∞)^2)*(n:ℝ≥0∞)^2*complexExchangeEnergy n g*complexExchangeEnergy n f:=by
  classical
  let t:ℕ→ℝ:=fun k=>1/((k:ℝ)+1)
  have ht:Tendsto t atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have hp:∀ k,0<t k:=fun k=>by unfold t;positivity
  have hlim:=actualRPFormL2_radialTendsto f g hf hg t ht (fun k=>(hp k).le)
  apply le_of_tendsto (ENNReal.tendsto_ofReal (hlim.norm.pow 2))
  filter_upwards with k
  let F:=level_set_finite g hg (t k) (hp k)
  let u:Finset Site→ℂ:=fun B=>radialSoft (t k) (g B)
  have hs:∀ B∉F.toFinset,u B=0:=by
    intro B hB
    have hle:‖g B‖≤t k:=le_of_not_gt (fun h=>hB (F.mem_toFinset.mpr h))
    apply norm_eq_zero.mp;unfold u;rw [radialSoft_norm,max_eq_right (sub_nonpos.mpr hle)]
  have hc:∀ B∈F.toFinset,B.card=n:=by
    intro B hB;by_contra he
    have hgt:=F.mem_toFinset.mp hB
    change t k<‖g B‖ at hgt
    rw [hgcard B he,norm_zero] at hgt
    linarith [hp k]
  change ENNReal.ofReal (‖actualRPFormL2 f u‖^2)≤_
  rw [actualRPFormL2_finiteLeg f u hf (radialCut_l2 g hg _ (hp k).le) F.toFinset hs]
  exact (actualUnrestrictedRPFiniteLegL2 n hn f u hf F.toFinset hc hs hfcard).trans
    (mul_le_mul' (mul_le_mul_left' (radialCut_fullEnergy n g _ (hp k).le) _) le_rfl)

#print axioms actualUnrestrictedRPBothL2
end
end ASEPTwoPin
