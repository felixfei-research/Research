import IwaniecActualVectorDerivative

/-! Actual weak locality on the measurable zero set follows directly
from strong centered difference convergence. Translate the indicator
of the zero set in Haar L², extract a common a.e. subsequence for its
two signs and the derivative, and use binary indicator convergence.
Thus any strong centered derivative vanishes a.e. on the zero set. -/
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace IwaniecMartin
local instance : Fact ((1:ℝ≥0∞)≤2) := ⟨by norm_num⟩
attribute [local instance] Real.fact_zero_lt_one
variable {n : ℕ}
local notation "d" => Fin (n+1)
local notation "μ" => actualTorusHaar d
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

theorem actualCoordinateShift_continuous (j : d) : Continuous (actualCoordinateShift j) :=
  actualTorusFold_continuous.comp (continuous_id.smul continuous_const)

theorem actualCoordinateShift_zero (j : d) : actualCoordinateShift j 0=0 := by
  ext i
  simp [actualCoordinateShift,actualTorusFold]

theorem actual_shift_sequence_to_identity (v : H2 μ U) (j : d) (ts : ℕ→ℝ)
    (ht : Tendsto ts atTop (𝓝 0)) :
    Tendsto (fun k=>actualTorusShift (actualCoordinateShift j (ts k)) v) atTop (𝓝 v) := by
  have h0 := ((actualCoordinateShift_continuous j).tendsto 0).comp ht
  rw [actualCoordinateShift_zero] at h0
  have h := ((actualTorusShift_continuous_orbit v).tendsto 0).comp h0
  simpa [Function.comp_def,actualTorusShift_zero] using h

theorem actual_centered_difference_rep (v : H2 μ U) (j : d) (t : ℝ) :
    ∀ᵐ q ∂μ,(actualCenteredDifference (actualCoordinateShift j t) t v) q=
      (2*t)⁻¹ • (v (q+actualCoordinateShift j t)-v (q+actualCoordinateShift j (-t))) := by
  rw [actualCenteredDifference_apply,←actualCoordinateShift_neg]
  let u := actualTorusShift (actualCoordinateShift j t) v
  let w := actualTorusShift (actualCoordinateShift j (-t)) v
  filter_upwards [Lp.coeFn_smul ((2*t)⁻¹) (u-w),Lp.coeFn_sub u w,
    actualTorusShift_rep (actualCoordinateShift j t) v,
    actualTorusShift_rep (actualCoordinateShift j (-t)) v] with q h1 h2 h3 h4
  change (((2*t)⁻¹ • (u-w)):H2 μ U) q = _
  rw [h1]
  change (2*t)⁻¹ • (u-w) q=_
  rw [h2]
  change (2*t)⁻¹ • (u q-w q)=_
  rw [h3,h4]

theorem actual_centered_derivative_locality (v D : H2 μ U) (S : Set (ActualTorus d))
    (hS : MeasurableSet S) (hzero : ∀ᵐ q ∂μ,q∈S→v q=0)
    (j : d) (ts : ℕ→ℝ) (ht : Tendsto ts atTop (𝓝 0))
    (hD : Tendsto (fun k=>actualCenteredDifference (actualCoordinateShift j (ts k)) (ts k) v)
      atTop (𝓝 D)) :
    ∀ᵐ q ∂μ,q∈S→D q=0 := by
  let eF := S.indicator (fun _ : ActualTorus d=>(1:ℝ))
  have heMem := memLp_indicator_const («μ»:=μ) 2 hS (1:ℝ) (Or.inr (measure_ne_top μ S))
  let e : H2 μ ℝ := heMem.toLp eF
  have heRep : (e:ActualTorus d→ℝ)=ᵐ[μ] eF := heMem.coeFn_toLp
  have hp := actual_shift_sequence_to_identity e j ts ht
  have hm := actual_shift_sequence_to_identity e j (fun k=>-(ts k)) (by simpa using ht.neg)
  obtain ⟨a,ha,hAp⟩ := (tendstoInMeasure_of_tendsto_Lp hp).exists_seq_tendsto_ae
  obtain ⟨b,hb,hBm⟩ := (tendstoInMeasure_of_tendsto_Lp (hm.comp ha.tendsto_atTop)).exists_seq_tendsto_ae
  obtain ⟨c,hc,hCD⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((hD.comp ha.tendsto_atTop).comp hb.tendsto_atTop)).exists_seq_tendsto_ae
  let ix (k : ℕ) := a (b (c k))
  have hReps : ∀ᵐ q ∂μ,∀ k,
      (actualTorusShift (actualCoordinateShift j (ts k)) e) q=eF (q+actualCoordinateShift j (ts k)) ∧
      (actualTorusShift (actualCoordinateShift j (-(ts k))) e) q=eF (q+actualCoordinateShift j (-(ts k))) := by
    apply ae_all_iff.mpr
    intro k
    have heP := heRep.comp_tendsto (actualTorusTranslation_preserving (actualCoordinateShift j (ts k))).quasiMeasurePreserving.tendsto_ae
    have heM := heRep.comp_tendsto (actualTorusTranslation_preserving (actualCoordinateShift j (-(ts k)))).quasiMeasurePreserving.tendsto_ae
    filter_upwards [heP,heM,actualTorusShift_rep (actualCoordinateShift j (ts k)) e,
      actualTorusShift_rep (actualCoordinateShift j (-(ts k))) e] with q h1 h2 h3 h4
    exact ⟨h3.trans h1,h4.trans h2⟩
  have hZeros : ∀ᵐ q ∂μ,∀ k,
      ((q+actualCoordinateShift j (ts k)∈S)→v (q+actualCoordinateShift j (ts k))=0) ∧
      ((q+actualCoordinateShift j (-(ts k))∈S)→v (q+actualCoordinateShift j (-(ts k)))=0) := by
    apply ae_all_iff.mpr
    intro k
    exact ((actualTorusTranslation_preserving (actualCoordinateShift j (ts k))).quasiMeasurePreserving.tendsto_ae.eventually hzero).and
      ((actualTorusTranslation_preserving (actualCoordinateShift j (-(ts k)))).quasiMeasurePreserving.tendsto_ae.eventually hzero)
  have hDiff : ∀ᵐ q ∂μ,∀ k,(actualCenteredDifference (actualCoordinateShift j (ts k)) (ts k) v) q=
      (2*ts k)⁻¹ • (v (q+actualCoordinateShift j (ts k))-v (q+actualCoordinateShift j (-(ts k)))) :=
    ae_all_iff.mpr (fun k=>actual_centered_difference_rep v j (ts k))
  filter_upwards [heRep,hAp,hBm,hCD,hReps,hZeros,hDiff] with q heq hap hbm hcd hre hz hd
  intro hq
  have he1 : e q=1 := by rw [heq]; exact Set.indicator_of_mem hq (fun _ : ActualTorus d=>(1:ℝ))
  have hpL : Tendsto (fun k=>eF (q+actualCoordinateShift j (ts (ix k)))) atTop (𝓝 1) := by
    have hh := (hap.comp hb.tendsto_atTop).comp hc.tendsto_atTop
    rw [he1] at hh
    apply hh.congr'
    filter_upwards [] with k
    exact (hre (ix k)).1
  have hmL : Tendsto (fun k=>eF (q+actualCoordinateShift j (-(ts (ix k))))) atTop (𝓝 1) := by
    have hh := hbm.comp hc.tendsto_atTop
    rw [he1] at hh
    apply hh.congr'
    filter_upwards [] with k
    exact (hre (ix k)).2
  have hPos : ∀ᶠ k in atTop,q+actualCoordinateShift j (ts (ix k))∈S := by
    filter_upwards [hpL.eventually (Ioi_mem_nhds (show (0:ℝ)<1 by norm_num))] with k hk
    by_contra hh
    have h0 : eF (q+actualCoordinateShift j (ts (ix k)))=0 := Set.indicator_of_notMem hh (fun _ : ActualTorus d=>(1:ℝ))
    rw [h0] at hk
    exact (lt_irrefl (0:ℝ)) hk
  have hNeg : ∀ᶠ k in atTop,q+actualCoordinateShift j (-(ts (ix k)))∈S := by
    filter_upwards [hmL.eventually (Ioi_mem_nhds (show (0:ℝ)<1 by norm_num))] with k hk
    by_contra hh
    have h0 : eF (q+actualCoordinateShift j (-(ts (ix k))))=0 := Set.indicator_of_notMem hh (fun _ : ActualTorus d=>(1:ℝ))
    rw [h0] at hk
    exact (lt_irrefl (0:ℝ)) hk
  have hNull : ∀ᶠ k in atTop,(actualCenteredDifference (actualCoordinateShift j (ts (ix k))) (ts (ix k)) v) q=0 := by
    filter_upwards [hPos,hNeg] with k hp hk
    rw [hd (ix k),(hz (ix k)).1 hp,(hz (ix k)).2 hk,sub_self,smul_zero]
  exact tendsto_nhds_unique hcd (tendsto_const_nhds.congr' (hNull.mono fun _ h=>h.symm))

#print axioms IwaniecMartin.actual_shift_sequence_to_identity
#print axioms IwaniecMartin.actual_centered_difference_rep
#print axioms IwaniecMartin.actual_centered_derivative_locality
end IwaniecMartin
