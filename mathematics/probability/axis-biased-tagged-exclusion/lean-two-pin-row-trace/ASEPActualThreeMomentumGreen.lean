import ASEPActualReversePinShiftPairing
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

def oneAxisEnergy (x:UnitAddCircle):ℝ:=‖fourier 1 x-1‖^2

theorem oneAxisEnergy_nonneg (x:UnitAddCircle):0≤oneAxisEnergy x:=sq_nonneg _
theorem oneAxisEnergy_continuous:Continuous oneAxisEnergy:=(((fourier 1:C(UnitAddCircle,ℂ)).continuous.sub continuous_const).norm.pow 2)
theorem oneAxisSymbol_sublevel (t:ℝ) (ht0:0≤t) (ht:t<1):
    (volume:Measure UnitAddCircle) {x|oneAxisEnergy x≤t}≤ENNReal.ofReal (√t):=by
  let d:=Real.pi*√t/2
  have hd0:0≤d:=by positivity
  have hd:d<Real.pi:=by
    have ht':√t<1:=(Real.sqrt_lt' (by norm_num:0<(1:ℝ))).2 (by norm_num;exact ht)
    dsimp [d];nlinarith [Real.pi_pos]
  have hsub:{x:UnitAddCircle|oneAxisEnergy x≤t}⊆unitToMomentum ⁻¹' momentumBand d:=by
    intro x hx
    change oneAxisEnergy x≤t at hx
    have hl:=actualAxisSymbolLower (actualPrincipalCoord x) (actualPrincipalCoord_abs x)
    have he:4/Real.pi^2*(actualPrincipalCoord x)^2≤t:=by
      unfold oneAxisEnergy at hx
      rw [freeAxisPrincipal] at hx
      exact hl.trans hx
    have hsq:(actualPrincipalCoord x)^2≤d^2:=by
      have hp:0<Real.pi^2:=by positivity
      have hq:=mul_le_mul_of_nonneg_right he hp.le
      rw [show 4/Real.pi^2*(actualPrincipalCoord x)^2*Real.pi^2=4*(actualPrincipalCoord x)^2 by field_simp [Real.pi_ne_zero]] at hq
      unfold d
      rw [div_pow,mul_pow,Real.sq_sqrt ht0]
      apply (le_div_iff₀ (by norm_num:0<(2:ℝ)^2)).2
      linarith
    have ha:|actualPrincipalCoord x|≤d:=by apply (sq_le_sq₀ (abs_nonneg _) hd0).mp;rw [sq_abs];exact hsq
    exact ⟨actualPrincipalCoord x,abs_le.mp ha,actualPrincipalCoord_rep x⟩
  apply (measure_mono hsub).trans
  rw [actualUnitScaleMPUnit.measure_preimage (momentumBand_measurable d).nullMeasurableSet]
  rw [←ENNReal.ofReal_toReal (measure_lt_top _ _).ne]
  change ENNReal.ofReal ((AddCircle.haarAddCircle:Measure MomentumCircle).real (momentumBand d))≤_
  rw [momentumBand_haar d hd0 hd]
  apply ENNReal.ofReal_le_ofReal
  have h:d/Real.pi=√t/2:=by unfold d;field_simp [Real.pi_ne_zero]
  rw [h]
  linarith [Real.sqrt_nonneg t]

def threeMomentumEnergy (w:UnitTorus2×UnitAddCircle):ℝ:=scalarTorusSymbol w.1+oneAxisEnergy w.2
def threeMomentumGreen (w:UnitTorus2×UnitAddCircle):ℝ:=(threeMomentumEnergy w)⁻¹
theorem threeMomentumEnergy_nonneg (w:UnitTorus2×UnitAddCircle):0≤threeMomentumEnergy w:=add_nonneg (scalarTorusSymbol_nonneg _) (oneAxisEnergy_nonneg _)

theorem threeMomentumGreenTail (t:ℝ) (ht:1<t):
    ((volume:Measure UnitTorus2).prod (volume:Measure UnitAddCircle)) {w|t<threeMomentumGreen w}≤ENNReal.ofReal (t^(-3/2:ℝ)):=by
  let lam:=t⁻¹
  have hlam0:0≤lam:=by unfold lam;positivity
  have hlam:lam<1:=by unfold lam;exact (inv_lt_one₀ (by linarith)).2 ht
  have hs:{w:UnitTorus2×UnitAddCircle|t<threeMomentumGreen w}⊆
      {q:UnitTorus2|scalarTorusSymbol q≤lam}×ˢ{x:UnitAddCircle|oneAxisEnergy x≤lam}:=by
    intro w hw
    change t<(threeMomentumEnergy w)⁻¹ at hw
    have hE:0<threeMomentumEnergy w:=by
      by_contra h
      have he:threeMomentumEnergy w=0:=le_antisymm (le_of_not_gt h) (threeMomentumEnergy_nonneg w)
      rw [he] at hw
      norm_num at hw
      linarith
    have he:threeMomentumEnergy w<lam:=by
      have hi:= (inv_lt_inv₀ (inv_pos.mpr hE) (by linarith:0<t)).2 hw
      simpa only [inv_inv] using hi
    exact ⟨(le_add_of_nonneg_right (oneAxisEnergy_nonneg _)).trans he.le,(le_add_of_nonneg_left (scalarTorusSymbol_nonneg _)).trans he.le⟩
  apply (measure_mono hs).trans
  rw [Measure.prod_prod]
  apply le_trans (mul_le_mul' (actualSymbol_sublevel_volume lam hlam0 (hlam.trans (by norm_num))) (oneAxisSymbol_sublevel lam hlam0 hlam))
  rw [←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hcalc:lam*√lam=t^(-3/2:ℝ):=by
    unfold lam
    rw [Real.sqrt_eq_rpow,Real.inv_rpow (by linarith:0≤t),←Real.rpow_neg (by linarith:0≤t),←Real.rpow_neg_one,←Real.rpow_add (by linarith:0<t)]
    norm_num
  calc
    _≤lam*√lam:=by gcongr;linarith
    _=_:=hcalc

theorem threeMomentumGreenIntegral:
    (∫⁻ w:UnitTorus2×UnitAddCircle,ENNReal.ofReal (threeMomentumGreen w) ∂((volume:Measure UnitTorus2).prod (volume:Measure UnitAddCircle)))≤3:=by
  let μ:Measure (UnitTorus2×UnitAddCircle):=(volume:Measure UnitTorus2).prod (volume:Measure UnitAddCircle)
  have hm:Measurable threeMomentumGreen:=((scalarTorusSymbol_continuous.measurable.comp measurable_fst).add (oneAxisEnergy_continuous.measurable.comp measurable_snd)).inv
  change (∫⁻ w:UnitTorus2×UnitAddCircle,ENNReal.ofReal (threeMomentumGreen w) ∂μ)≤3
  rw [lintegral_eq_lintegral_meas_lt (f:=threeMomentumGreen) μ (Eventually.of_forall fun w=>inv_nonneg.mpr (threeMomentumEnergy_nonneg w)) hm.aemeasurable]
  let M:=fun t:ℝ=>(Ioc (0:ℝ) 1).indicator (fun _=> (1:ℝ)) t+(Ioi (1:ℝ)).indicator (fun t=>t^(-3/2:ℝ)) t
  have hI1:Integrable ((Ioc (0:ℝ) 1).indicator (fun _=> (1:ℝ))) volume:=
    (integrableOn_const (by rw [Real.volume_Ioc];exact ENNReal.ofReal_ne_top) (by finiteness)).integrable_indicator measurableSet_Ioc
  have hI2:Integrable ((Ioi (1:ℝ)).indicator (fun t=>t^(-3/2:ℝ))) volume:=
    (integrableOn_Ioi_rpow_of_lt (by norm_num: (-3/2:ℝ)< -1) (by norm_num:0<(1:ℝ))).integrable_indicator measurableSet_Ioi
  have hM:Integrable M volume:=hI1.add hI2
  have hMn:∀ t,0≤M t:=by
    intro t;unfold M;apply add_nonneg
    · by_cases h:t∈Ioc (0:ℝ) 1 <;> simp [Set.indicator,h]
    · by_cases h:t∈Ioi (1:ℝ)
      · rw [Set.indicator_of_mem h]
        change 1<t at h
        exact Real.rpow_nonneg (by linarith) _
      · rw [Set.indicator_of_notMem h]
  have hMi:(∫ t:ℝ,M t)=3:=by
    unfold M
    rw [integral_add hI1 hI2,integral_indicator measurableSet_Ioc,integral_indicator measurableSet_Ioi,integral_Ioi_rpow_of_lt (by norm_num: (-3/2:ℝ)< -1) (by norm_num:0<(1:ℝ)),integral_const]
    rw [Measure.real,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioc]
    norm_num
  have hBound:(∫⁻ t:ℝ in Ioi 0,ENNReal.ofReal (M t))≤3:=by
    apply le_trans (lintegral_mono' Measure.restrict_le_self le_rfl)
    rw [←ofReal_integral_eq_lintegral_ofReal hM (Eventually.of_forall hMn),hMi]
    norm_num
  apply le_trans _ hBound
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  by_cases h:t≤1
  · have h0:t∈Ioc (0:ℝ) 1:=⟨ht,h⟩
    unfold M
    rw [Set.indicator_of_mem h0,Set.indicator_of_notMem (fun ht':t∈Ioi (1:ℝ)=>not_lt_of_ge h ht'),add_zero,ENNReal.ofReal_one]
    exact (measure_mono (Set.subset_univ _)).trans (by rw [measure_univ])
  · have h1:1<t:=lt_of_not_ge h
    unfold M
    rw [Set.indicator_of_notMem (fun hx:t∈Ioc (0:ℝ) 1=>h hx.2),Set.indicator_of_mem (show t∈Ioi (1:ℝ) from h1),zero_add]
    exact threeMomentumGreenTail t h1

#print axioms oneAxisSymbol_sublevel
#print axioms threeMomentumGreenIntegral
end
end ASEPTwoPin
