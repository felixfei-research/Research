import ASEPActualTorusSymbolDistribution
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def actualGreenKernel (lam:ℝ) (z:UnitTorus2):ℝ:=(lam+scalarTorusSymbol z)⁻¹

theorem actualGreenKernel_nonneg (lam:ℝ) (hlam:0<lam) (z:UnitTorus2):0≤actualGreenKernel lam z:=
  inv_nonneg.mpr (add_nonneg hlam.le (scalarTorusSymbol_nonneg z))

theorem actualGreenKernel_cont (lam:ℝ) (hlam:0<lam):Continuous (actualGreenKernel lam):=by
  unfold actualGreenKernel
  apply (continuous_const.add scalarTorusSymbol_continuous).inv₀
  intro z;exact ne_of_gt (add_pos_of_pos_of_nonneg hlam (scalarTorusSymbol_nonneg z))

theorem actualGreenKernel_integrable (lam:ℝ) (hlam:0<lam):Integrable (actualGreenKernel lam) volume:=by
  apply (integrable_const lam⁻¹).mono' (actualGreenKernel_cont lam hlam).aestronglyMeasurable
  filter_upwards [] with z
  rw [Real.norm_eq_abs,abs_of_nonneg (actualGreenKernel_nonneg lam hlam z)]
  unfold actualGreenKernel
  exact (inv_le_inv₀ (add_pos_of_pos_of_nonneg hlam (scalarTorusSymbol_nonneg z)) hlam).2 (le_add_of_nonneg_right (scalarTorusSymbol_nonneg z))

def actualGreenMajorant (lam:ℝ) (t:ℝ):ℝ:=
  (Ioc (0:ℝ) 1).indicator (fun _=>1) t+
  (Ioc (1:ℝ) (max 1 lam⁻¹)).indicator (fun s=>s⁻¹) t

theorem actualGreenMajorant_nonneg (lam:ℝ) (t:ℝ):0≤actualGreenMajorant lam t:=by
  unfold actualGreenMajorant
  apply add_nonneg
  · by_cases h:t∈Ioc (0:ℝ) 1 <;> simp [Set.indicator,h]
  · by_cases h:t∈Ioc (1:ℝ) (max 1 lam⁻¹)
    · rw [Set.indicator_of_mem h];exact inv_nonneg.mpr (by linarith [h.1])
    · rw [Set.indicator_of_notMem h]

theorem actualGreenMajorantIntegral (lam:ℝ):
    Integrable (actualGreenMajorant lam) volume ∧
    (∫ t:ℝ,actualGreenMajorant lam t)=1+Real.log (max 1 lam⁻¹):=by
  let B:=max (1:ℝ) lam⁻¹
  have hB:1≤B:=le_max_left _ _
  have h1:Integrable ((Ioc (0:ℝ) 1).indicator (fun _=> (1:ℝ))) volume:=
    (integrableOn_const (by rw [Real.volume_Ioc];exact ENNReal.ofReal_ne_top) (by finiteness)).integrable_indicator measurableSet_Ioc
  have hcont:ContinuousOn (fun t:ℝ=>t⁻¹) (Icc 1 B):=
    continuous_id.continuousOn.inv₀ (fun t ht=>by change t≠0;exact ne_of_gt (by linarith [ht.1]))
  have hint:IntervalIntegrable (fun t:ℝ=>t⁻¹) volume 1 B:=by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le hB]
  have h2:Integrable ((Ioc (1:ℝ) B).indicator (fun t=>t⁻¹)) volume:=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hB).mp hint).integrable_indicator measurableSet_Ioc
  refine ⟨h1.add h2,?_⟩
  unfold actualGreenMajorant
  rw [integral_add h1 h2,integral_indicator measurableSet_Ioc,integral_indicator measurableSet_Ioc,integral_const]
  rw [Measure.real,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioc]
  norm_num
  change (∫ t:ℝ in Ioc 1 B,t⁻¹)=Real.log B
  rw [←intervalIntegral.integral_of_le hB]
  have hlog:∀ t∈uIcc (1:ℝ) B,HasDerivAt Real.log t⁻¹ t:=by
    intro t ht
    rw [uIcc_of_le hB] at ht
    exact Real.hasDerivAt_log (ne_of_gt (by linarith [ht.1]))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hlog hint,Real.log_one,sub_zero]

theorem actualGreenLayer_bound (lam:ℝ) (hlam:0<lam) (t:ℝ) (ht:0<t):
    (volume:Measure UnitTorus2) {z|t<actualGreenKernel lam z}≤ENNReal.ofReal (actualGreenMajorant lam t):=by
  let B:=max (1:ℝ) lam⁻¹
  by_cases h1:t≤1
  · have hI:t∈Ioc (0:ℝ) 1:=⟨ht,h1⟩
    have hJ:t∉Ioc (1:ℝ) B:=fun h=>not_lt_of_ge h1 h.1
    unfold actualGreenMajorant
    rw [Set.indicator_of_mem hI,Set.indicator_of_notMem hJ,add_zero,ENNReal.ofReal_one]
    exact (measure_mono (Set.subset_univ _)).trans (by rw [measure_univ])
  · have h1':1<t:=lt_of_not_ge h1
    have hI:t∉Ioc (0:ℝ) 1:=fun h=>h1 h.2
    by_cases hb:t≤B
    · have hb':t∈Ioc (1:ℝ) B:=⟨h1',hb⟩
      unfold actualGreenMajorant
      rw [Set.indicator_of_notMem hI,Set.indicator_of_mem hb',zero_add]
      have hsub:{z:UnitTorus2|t<actualGreenKernel lam z}⊆{z:UnitTorus2|scalarTorusSymbol z≤t⁻¹}:=by
        intro z hz
        change t<(lam+scalarTorusSymbol z)⁻¹ at hz
        have hp:0<lam+scalarTorusSymbol z:=add_pos_of_pos_of_nonneg hlam (scalarTorusSymbol_nonneg _)
        have hh:lam+scalarTorusSymbol z<t⁻¹:=by
          have hh:((lam+scalarTorusSymbol z)⁻¹)⁻¹<t⁻¹:=(inv_lt_inv₀ (inv_pos.mpr hp) ht).2 hz
          simpa only [inv_inv] using hh
        exact (lt_of_le_of_lt (le_add_of_nonneg_left hlam.le) hh).le
      apply (measure_mono hsub).trans
      have hti:0≤t⁻¹:=inv_nonneg.mpr ht.le
      have hi:t⁻¹<(1:ℝ):=by simpa using (inv_lt_inv₀ ht zero_lt_one).2 h1'
      have hti':t⁻¹<4:=hi.trans (by norm_num)
      exact (actualSymbol_sublevel_volume t⁻¹ hti hti').trans (ENNReal.ofReal_le_ofReal (by linarith))
    · have hb':t∉Ioc (1:ℝ) B:=fun h=>hb h.2
      unfold actualGreenMajorant
      rw [Set.indicator_of_notMem hI,Set.indicator_of_notMem hb',zero_add,ENNReal.ofReal_zero]
      have hzero:{z:UnitTorus2|t<actualGreenKernel lam z}=∅:=by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro z hz
        have hK:actualGreenKernel lam z≤lam⁻¹:=(inv_le_inv₀ (add_pos_of_pos_of_nonneg hlam (scalarTorusSymbol_nonneg z)) hlam).2 (le_add_of_nonneg_right (scalarTorusSymbol_nonneg z))
        exact hb ((le_of_lt hz).trans (hK.trans (le_max_right _ _)))
      rw [hzero,measure_empty]

theorem actualScalarGreenLogBound (lam:ℝ) (hlam:0<lam):
    (∫ z:UnitTorus2,actualGreenKernel lam z)≤1+Real.log (max 1 lam⁻¹):=by
  have hg:=actualGreenKernel_integrable lam hlam
  have hn:0≤∫ z:UnitTorus2,actualGreenKernel lam z:=integral_nonneg (actualGreenKernel_nonneg lam hlam)
  obtain ⟨hH,hHi⟩:=actualGreenMajorantIntegral lam
  have hHn:0≤∫ t:ℝ,actualGreenMajorant lam t:=integral_nonneg (actualGreenMajorant_nonneg lam)
  rw [←hHi]
  apply (ENNReal.ofReal_le_ofReal_iff hHn).mp
  rw [ofReal_integral_eq_lintegral_ofReal hg (Eventually.of_forall (actualGreenKernel_nonneg lam hlam)),
    ofReal_integral_eq_lintegral_ofReal hH (Eventually.of_forall (actualGreenMajorant_nonneg lam)),
    lintegral_eq_lintegral_meas_lt volume (Eventually.of_forall (actualGreenKernel_nonneg lam hlam)) hg.aemeasurable]
  have hmono:(∫⁻ t:ℝ in Ioi 0,ENNReal.ofReal (actualGreenMajorant lam t))≤∫⁻ t:ℝ,ENNReal.ofReal (actualGreenMajorant lam t):=lintegral_mono' Measure.restrict_le_self le_rfl
  apply le_trans _ hmono
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact actualGreenLayer_bound lam hlam t ht

#print axioms actualScalarGreenLogBound
end
end ASEPTwoPin
