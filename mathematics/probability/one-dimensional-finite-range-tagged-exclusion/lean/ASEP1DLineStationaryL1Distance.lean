import ASEP1DLineStationaryL1Integral
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3000000
def lineL1TimeIntegral (m:Bool) (S:Finset ℤ) (g:(ℤ→Bool)→ℝ) (T:NNReal) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):ℝ:=
  ∫v in 0..(T:ℝ),g (lineObserved m S a v.toNNReal)
theorem lineL1TimeIntegral_allCompactAE (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (p:ℤ→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z) (g:(ℤ→Bool)→ℝ) (hg:Measurable g) (hI:Integrable g (palmMeasure ρ hρ hρ1)):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀T:NNReal,IntervalIntegrable (fun v:ℝ=>g (lineObserved m S a v.toNNReal)) volume 0 (T:ℝ):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure (pathLaw S ρ hρ hρ1 p hp):=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  have H:∀n:ℕ,∀ᵐa∂μ,IntegrableOn (fun v:ℝ=>g (lineObserved m S a v.toNNReal)) (Ioc 0 (n:ℝ)):=by
    intro n
    have H:=lineStationaryL1_integrable_prod m S hS ρ hρ hρ1 p hp hpos g hg hI 0 n
    exact H.prod_right_ae
  filter_upwards [ae_all_iff.mpr H] with a ha
  intro T
  obtain ⟨n,hn⟩:=exists_nat_ge T
  rw [intervalIntegrable_iff,uIoc_of_le (NNReal.coe_nonneg T)]
  exact (ha n).mono_set (Ioc_subset_Ioc_right (by exact_mod_cast hn))
theorem lineL1TimeIntegral_supDifferenceAE (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (p:ℤ→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z) (g h:(ℤ→Bool)→ℝ) (hg:Measurable g) (hh:Measurable h)
    (hG:Integrable g (palmMeasure ρ hρ hρ1)) (hH:Integrable h (palmMeasure ρ hρ hρ1)):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀T t:NNReal,t≤T→|lineL1TimeIntegral m S g t a-lineL1TimeIntegral m S h t a|≤
      lineL1TimeIntegral m S (fun η=>|g η-h η|) T a:=by
  filter_upwards [lineL1TimeIntegral_allCompactAE m S hS ρ hρ hρ1 p hp hpos g hg hG,
    lineL1TimeIntegral_allCompactAE m S hS ρ hρ hρ1 p hp hpos h hh hH] with a ha hb
  intro T t ht
  unfold lineL1TimeIntegral
  rw [←intervalIntegral.integral_sub (ha t) (hb t),←Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_integral_norm (NNReal.coe_nonneg t)).trans
  simp_rw [Real.norm_eq_abs]
  have hI:IntervalIntegrable (fun v:ℝ=>|g (lineObserved m S a v.toNNReal)-h (lineObserved m S a v.toNNReal)|) volume 0 (T:ℝ):=( (ha T).sub (hb T)).abs
  exact intervalIntegral.integral_mono_interval le_rfl (NNReal.coe_nonneg t) (NNReal.coe_le_coe.mpr ht) (Eventually.of_forall fun _=>abs_nonneg _) hI
#print axioms lineL1TimeIntegral_allCompactAE
#print axioms lineL1TimeIntegral_supDifferenceAE
end
end ASEP1D
