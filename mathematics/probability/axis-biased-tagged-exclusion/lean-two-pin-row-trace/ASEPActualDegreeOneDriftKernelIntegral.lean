import ASEPActualDegreeOneDriftStripBoth
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def actualDriftAmplitude (ρ:ℝ) (v:Fin 2→ℝ):ℝ:=max |ρ*v 0| |ρ*v 1|

theorem actualDriftAmplitude_pos (ρ:ℝ) (hρ:0<ρ) (v:Fin 2→ℝ) (hv:∃i,v i≠0):0<actualDriftAmplitude ρ v:=by
  obtain ⟨i,hi⟩:=hv
  fin_cases i
  · exact (abs_pos.mpr (mul_ne_zero hρ.ne' hi)).trans_le (le_max_left _ _)
  · exact (abs_pos.mpr (mul_ne_zero hρ.ne' hi)).trans_le (le_max_right _ _)

theorem actualTwoPow_ge_succ (k:ℕ):(k:ℝ)+1≤(2:ℝ)^k:=by
  induction k with
  | zero=>norm_num
  | succ k hk => rw [pow_succ,Nat.cast_succ];linarith

theorem actualDyadicCover (β x:ℝ) (hβ:0<β) (hx:0≤x):
    ∃k:ℕ,x≤(2:ℝ)^k*β ∧ (k=0∨(2:ℝ)^(k-1)*β≤x):=by
  obtain ⟨n,hn⟩:=exists_nat_gt (x/β)
  have he:∃k:ℕ,x≤(2:ℝ)^k*β:=⟨n,(div_le_iff₀ hβ).mp
    ((le_of_lt hn).trans ((le_add_of_nonneg_right (by norm_num:0≤(1:ℝ))).trans (actualTwoPow_ge_succ n)))⟩
  refine ⟨Nat.find he,Nat.find_spec he,?_⟩
  by_cases h:Nat.find he=0
  · exact Or.inl h
  · exact Or.inr (le_of_lt (lt_of_not_ge (Nat.find_min he (by omega))))

def actualDriftRadialDyadic (ρ:ℝ) (v:Fin 2→ℝ) (β r:ℝ) (k:ℕ):Set UnitTorus2:=
  {z | physicalMomentumRadius z≤r ∧ |actualReferenceFiberDrift ρ v z|≤(2:ℝ)^k*β ∧
    (k=0∨(2:ℝ)^(k-1)*β≤|actualReferenceFiberDrift ρ v z|)}

theorem actualDriftRadialDyadic_measurable (ρ:ℝ) (v:Fin 2→ℝ) (β r:ℝ) (k:ℕ):MeasurableSet (actualDriftRadialDyadic ρ v β r k):=by
  unfold actualDriftRadialDyadic
  refine (measurableSet_le physicalMomentumRadius_continuous.measurable measurable_const).inter
    ((measurableSet_le (actualReferenceFiberDrift_continuous ρ v).abs.measurable measurable_const).inter ?_)
  by_cases hk:k=0
  · simp only [hk,true_or];exact MeasurableSet.univ
  · simp only [hk,false_or]
    exact measurableSet_le measurable_const (actualReferenceFiberDrift_continuous ρ v).abs.measurable

theorem actualDriftRadialDyadicKernelBound (ρ:ℝ) (v:Fin 2→ℝ) (β r:ℝ) (hβ:0<β)
    (k:ℕ) (z:UnitTorus2) (hz:z∈actualDriftRadialDyadic ρ v β r k):
    1/(β^2+(actualReferenceFiberDrift ρ v z)^2)≤4/(β^2*(4:ℝ)^k):=by
  have hp:0<(4:ℝ)^k:=by positivity
  have hβ2:0<β^2:=sq_pos_of_pos hβ
  apply (div_le_div_iff₀ (by positivity:0<β^2+(actualReferenceFiberDrift ρ v z)^2) (mul_pos hβ2 hp)).mpr
  rcases hz.2.2 with hk|hk
  · subst k;simp;nlinarith [sq_nonneg (actualReferenceFiberDrift ρ v z)]
  · by_cases h0:k=0
    · subst k;simp;nlinarith [sq_nonneg (actualReferenceFiberDrift ρ v z)]
    · have hpow:(4:ℝ)^k=4*((2:ℝ)^(k-1))^2:=by
        calc
          _=(4:ℝ)^(k-1+1):=congrArg (fun n:ℕ=>(4:ℝ)^n) (by omega)
          _=4*((2:ℝ)^(k-1))^2:=by rw [pow_succ,show (4:ℝ)=2^2 by norm_num,pow_right_comm];ring
      have hsq:= (sq_le_sq₀ (by positivity) (abs_nonneg _)).mpr hk
      rw [sq_abs,mul_pow] at hsq
      rw [hpow]
      nlinarith [hβ2]

theorem actualDegreeOneDriftKernelBallIntegral (ρ:ℝ) (hρ:0<ρ) (v:Fin 2→ℝ) (hv:∃i,v i≠0)
    (β r:ℝ) (hβ:0<β) (hr:0≤r) (hr1:r≤1):
    (∫⁻ z:UnitTorus2 in {z|physicalMomentumRadius z≤r},
      ENNReal.ofReal (1/(β^2+(actualReferenceFiberDrift ρ v z)^2)))≤
      ENNReal.ofReal (16*r/(Real.pi*actualDriftAmplitude ρ v*β)):=by
  let A:=actualDriftAmplitude ρ v
  have hA:0<A:=actualDriftAmplitude_pos ρ hρ v hv
  let S:=actualDriftRadialDyadic ρ v β r
  let F:=fun z:UnitTorus2=>ENNReal.ofReal (1/(β^2+(actualReferenceFiberDrift ρ v z)^2))
  have hcover:{z:UnitTorus2|physicalMomentumRadius z≤r}⊆⋃k:ℕ,S k:=by
    intro z hz
    obtain ⟨k,hk,hl⟩:=actualDyadicCover β |actualReferenceFiberDrift ρ v z| hβ (abs_nonneg _)
    exact Set.mem_iUnion.mpr ⟨k,hz,hk,hl⟩
  have hstep (k:ℕ):(∫⁻ z:UnitTorus2 in S k,F z)≤
      ENNReal.ofReal (8*r/(Real.pi*A*β))*((2:ℝ≥0∞)⁻¹)^k:=by
    have ha:=actualDegreeOneDriftRadiusStripAreaBoth ρ hρ v hv ((2:ℝ)^k*β) r (by positivity) hr hr1
    obtain ⟨a,ha,he,harea⟩:=ha
    change a=A at he
    rw [he] at harea
    have hm:(volume:Measure UnitTorus2) (S k)≤ENNReal.ofReal (r/Real.pi)*ENNReal.ofReal (2*((2:ℝ)^k*β)/A):=
      (measure_mono (show S k⊆{z:UnitTorus2 | physicalMomentumRadius z≤r ∧ |actualReferenceFiberDrift ρ v z|≤(2:ℝ)^k*β} from fun z hz=>⟨hz.1,hz.2.1⟩)).trans harea
    calc
      _≤∫⁻ z:UnitTorus2 in S k,ENNReal.ofReal (4/(β^2*(4:ℝ)^k)):=by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (actualDriftRadialDyadic_measurable ρ v β r k)] with z hz
        exact ENNReal.ofReal_le_ofReal (actualDriftRadialDyadicKernelBound ρ v β r hβ k z hz)
      _≤ENNReal.ofReal (4/(β^2*(4:ℝ)^k))*(ENNReal.ofReal (r/Real.pi)*ENNReal.ofReal (2*((2:ℝ)^k*β)/A)):=by
        rw [lintegral_const,Measure.restrict_apply_univ]
        exact mul_le_mul_left' hm _
      _=_:=by
        rw [←ENNReal.ofReal_mul (by positivity:0≤r/Real.pi),←ENNReal.ofReal_mul (by positivity:0≤4/(β^2*(4:ℝ)^k)),
          ←ENNReal.ofReal_ofNat (n:=2),←ENNReal.ofReal_inv_of_pos (by norm_num:0<(2:ℝ)),
          ←ENNReal.ofReal_pow (by positivity),←ENNReal.ofReal_mul (by positivity:0≤8*r/(Real.pi*A*β))]
        congr 1
        rw [show (4:ℝ)^k=((2:ℝ)^k)^2 by rw [←pow_mul,show k*2=2*k by omega,pow_mul];norm_num,inv_pow]
        field_simp
        <;> ring
  change (∫⁻ z:UnitTorus2 in {z|physicalMomentumRadius z≤r},F z)≤_
  apply (lintegral_mono' (Measure.restrict_mono hcover le_rfl) le_rfl).trans
  apply (lintegral_iUnion_le S F).trans
  apply (ENNReal.tsum_le_tsum hstep).trans
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric]
  have h2:(1-(2:ℝ≥0∞)⁻¹)⁻¹=2:=by norm_num
  rw [h2,←ENNReal.ofReal_ofNat (n:=2),←ENNReal.ofReal_mul (by positivity:0≤8*r/(Real.pi*A*β))]
  apply ENNReal.ofReal_le_ofReal
  unfold A
  ring_nf; exact le_rfl

#print axioms actualDegreeOneDriftKernelBallIntegral
end
end ASEPTwoPin
