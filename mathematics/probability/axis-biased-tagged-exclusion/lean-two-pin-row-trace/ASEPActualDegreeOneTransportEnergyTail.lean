import ASEPActualDegreeOneTransportKernel
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def actualTransportLogWeight (z:UnitTorus2):ℝ:=1+(Real.log (2+2/physicalMomentumRadius z))^2

def actualTransportEnergyDominant (ρ:ℝ) (v:Fin 2→ℝ) (z:UnitTorus2):ℝ:=
  scalarTorusSymbol z*actualTransportLogWeight z*actualDegreeOneTransportKernel 0 ρ v z

def actualTransportRadialShell (k:ℕ):Set UnitTorus2:=
  {z|((2:ℝ)^k)⁻¹/2<physicalMomentumRadius z ∧ physicalMomentumRadius z≤((2:ℝ)^k)⁻¹}

theorem actualTransportRadialShell_measurable (k:ℕ):MeasurableSet (actualTransportRadialShell k):=
  (measurableSet_lt measurable_const physicalMomentumRadius_continuous.measurable).inter
    (measurableSet_le physicalMomentumRadius_continuous.measurable measurable_const)

theorem actualTransportRadialShell_cover:
    {z:UnitTorus2|0<physicalMomentumRadius z ∧ physicalMomentumRadius z≤1}⊆⋃k:ℕ,actualTransportRadialShell k:=by
  intro z hz
  let r:=physicalMomentumRadius z
  have hr:0<r:=hz.1
  obtain ⟨n,hn⟩:=exists_nat_gt (1/r)
  have he:∃n:ℕ,((2:ℝ)^n)⁻¹<r:=by
    refine ⟨n,?_⟩
    have h:1/r<(2:ℝ)^n:=hn.trans_le ((le_add_of_nonneg_right (by norm_num:0≤(1:ℝ))).trans (actualTwoPow_ge_succ n))
    rw [one_div] at h
    exact (inv_lt_comm₀ (by positivity) hr).2 h
  let n:=Nat.find he
  have hn0:n≠0:=by
    intro hh
    have h:=Nat.find_spec he
    change ((2:ℝ)^n)⁻¹<r at h
    rw [hh,pow_zero,inv_one] at h
    exact not_lt_of_ge hz.2 h
  let k:=n-1
  have hk:k+1=n:=by unfold k;omega
  have hl:((2:ℝ)^n)⁻¹<r:=Nat.find_spec he
  have hu:r≤((2:ℝ)^k)⁻¹:=le_of_not_gt (Nat.find_min he (show k<Nat.find he by change k<n;omega))
  refine Set.mem_iUnion.mpr ⟨k,?_,hu⟩
  rw [←hk,pow_succ,mul_inv] at hl
  simpa [div_eq_mul_inv] using hl

theorem actualTransportShellLogBound (k:ℕ) (z:UnitTorus2) (hz:z∈actualTransportRadialShell k):
    actualTransportLogWeight z≤1+((k:ℝ)+3)^2:=by
  let r:=physicalMomentumRadius z
  have hr:0<r:=lt_of_lt_of_le (by positivity:0<((2:ℝ)^k)⁻¹/2) hz.1.le
  have hq:2+2/r≤(2:ℝ)^(k+3):=by
    have h:2/r≤4*(2:ℝ)^k:=by
      apply (div_le_iff₀ hr).mpr
      have hh:=hz.1.le
      change ((2:ℝ)^k)⁻¹/2≤r at hh
      have hp:0<(2:ℝ)^k:=by positivity
      have hh':1≤r*(2*(2:ℝ)^k):=by
        apply (div_le_iff₀ (by positivity:0<2*(2:ℝ)^k)).mp
        simpa [div_eq_mul_inv,mul_inv,mul_comm] using hh
      nlinarith only [hh']
    have hp:1≤(2:ℝ)^k:=one_le_pow₀ (by norm_num)
    rw [pow_add];norm_num
    linarith only [h,hp]
  have hlog:Real.log (2+2/r)≤(k:ℝ)+3:=by
    apply (Real.log_le_log (by positivity) hq).trans
    rw [Real.log_pow,Nat.cast_add]
    have hlog2:Real.log 2≤1:=by
      rw [←Real.log_exp 1]
      exact Real.log_le_log (by norm_num) (by linarith [Real.add_one_le_exp 1])
    simpa using (mul_le_mul_of_nonneg_left hlog2 (show 0≤(k:ℝ)+3 by positivity))
  have hnon:0≤Real.log (2+2/r):=Real.log_nonneg (by have :=div_nonneg (by norm_num:0≤(2:ℝ)) hr.le;linarith)
  unfold actualTransportLogWeight
  exact add_le_add_left ((sq_le_sq₀ hnon (by positivity)).mpr hlog) _

theorem actualTransportShellIntegral (ρ:ℝ) (hρ:0<ρ) (v:Fin 2→ℝ) (hv:∃i,v i≠0) (k:ℕ):
    (∫⁻ z:UnitTorus2 in actualTransportRadialShell k,ENNReal.ofReal (actualTransportEnergyDominant ρ v z))≤
      ENNReal.ofReal ((16*Real.pi/actualDriftAmplitude ρ v)*((2:ℝ)^k)⁻¹*(1+((k:ℝ)+3)^2)):=by
  let r:=((2:ℝ)^k)⁻¹
  let A:=actualDriftAmplitude ρ v
  have hr:0<r:=by unfold r;positivity
  have hr1:r≤1:=by unfold r;exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hA:0<A:=actualDriftAmplitude_pos ρ hρ v hv
  let β:=r^2/Real.pi^2
  have hβ:0<β:=by unfold β;positivity
  let C:=r^2*(1+((k:ℝ)+3)^2)
  have hC:0≤C:=by unfold C;positivity
  let F:=fun z:UnitTorus2=>ENNReal.ofReal (1/(β^2+(actualReferenceFiberDrift ρ v z)^2))
  have hsub:actualTransportRadialShell k⊆{z:UnitTorus2|physicalMomentumRadius z≤r}:=fun z hz=>hz.2
  calc
    _≤∫⁻ z:UnitTorus2 in actualTransportRadialShell k,ENNReal.ofReal C*F z:=by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (actualTransportRadialShell_measurable k)] with z hz
      unfold F
      rw [←ENNReal.ofReal_mul hC]
      apply ENNReal.ofReal_le_ofReal
      unfold actualTransportEnergyDominant actualDegreeOneTransportKernel
      rw [zero_add]
      have hrz:0≤physicalMomentumRadius z:=Real.sqrt_nonneg _
      have he:β≤scalarTorusSymbol z:=by
        have hh: r/2≤physicalMomentumRadius z:=hz.1.le
        have hs:= (sq_le_sq₀ (by positivity) hrz).2 hh
        have hb:=mul_le_mul_of_nonneg_left hs (show 0≤4/Real.pi^2 by positivity)
        apply le_trans _ (hb.trans (actualScalarSymbolRadiusBounds z).1)
        unfold β;ring_nf;exact le_rfl
      have he2:scalarTorusSymbol z≤r^2:=(actualScalarSymbolRadiusBounds z).2.trans ((sq_le_sq₀ hrz hr.le).2 hz.2)
      have hlog:=actualTransportShellLogBound k z hz
      have hl:0≤actualTransportLogWeight z:=by unfold actualTransportLogWeight;positivity
      have hK:1/(scalarTorusSymbol z^2+(actualReferenceFiberDrift ρ v z)^2)≤1/(β^2+(actualReferenceFiberDrift ρ v z)^2):=
        one_div_le_one_div_of_le (by positivity) (add_le_add_right ((sq_le_sq₀ hβ.le (hβ.le.trans he)).2 he) _)
      exact mul_le_mul_of_nonneg_left hK (mul_nonneg (hβ.le.trans he) hl) |>.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul he2 hlog hl (sq_nonneg _)) (by positivity))
    _≤∫⁻ z:UnitTorus2 in {z|physicalMomentumRadius z≤r},ENNReal.ofReal C*F z:=
      lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl
    _≤ENNReal.ofReal C*ENNReal.ofReal (16*r/(Real.pi*A*β)):=by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_left' (actualDegreeOneDriftKernelBallIntegral ρ hρ v hv β r hβ hr.le hr1) _
    _=_:=by
      rw [←ENNReal.ofReal_mul hC]
      congr 1
      unfold C β
      change r^2*(1+((k:ℝ)+3)^2)*(16*r/(Real.pi*A*(r^2/Real.pi^2)))=16*Real.pi/A*r*(1+((k:ℝ)+3)^2)
      field_simp


#print axioms actualTransportRadialShell_cover
#print axioms actualTransportShellLogBound
#print axioms actualTransportShellIntegral
end
end ASEPTwoPin
