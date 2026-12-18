import NashFiniteJoint
import GibbsGenericCompact
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Analysis.SpecificLimits.Basic
open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators
noncomputable section
namespace NishimoriCoexistence
open NishimoriOrder
abbrev CTest := CompactlySupportedContinuousMap CompactJoint ℝ
def compactMove (t : ℤ) : CompactJoint → CompactJoint := jointMove t

lemma compactMove_cont (t : ℤ) : Continuous (compactMove t) := jointMove_continuous t

lemma jointMove_comp {D : Type*} (a b : ℤ) (p : (LineEdge→D)×InfiniteSpin) :
    jointMove a (jointMove b p)=jointMove (a+b) p := by
  apply Prod.ext
  · funext e
    change p.1 (edgeMove b (edgeMove a e))=p.1 (edgeMove (a+b) e)
    apply congrArg p.1
    apply Subtype.ext
    simp [edgeMove,add_assoc]
  · funext i
    change p.2 (i+a+b)=p.2 (i+(a+b))
    rw [add_assoc]

def compactNishimoriJoint (n : ℕ) (α β : ℝ) : Measure CompactJoint :=
  (finiteJoint n α β).map compactJoint

instance (n : ℕ) (α β : ℝ) : IsProbabilityMeasure (compactNishimoriJoint n α β) :=
  Measure.isProbabilityMeasure_map compactJoint_continuous.measurable.aemeasurable

def shiftedAverage (μ : Measure CompactJoint) (n : ℕ) : Measure CompactJoint :=
  if n=0 then μ else
    (n:ℝ≥0∞)⁻¹ • ∑ j ∈ Finset.range n, μ.map (compactMove (j:ℤ))

instance shiftedAverageProbability (μ : Measure CompactJoint) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (shiftedAverage μ n) := by
  by_cases hn : n=0
  · simp only [shiftedAverage,hn,if_true]; infer_instance
  · constructor
    rw [shiftedAverage,if_neg hn,Measure.smul_apply,Measure.finset_sum_apply]
    have H (j : ℕ) : (μ.map (compactMove j)) univ=1 := by
      rw [Measure.map_apply (compactMove_cont j).measurable MeasurableSet.univ]; simp
    simp_rw [H]
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,smul_eq_mul,ENNReal.inv_mul_cancel]
    · exact Nat.cast_ne_zero.mpr hn
    · exact ENNReal.natCast_ne_top n

lemma shiftedAverage_integral (μ : Measure CompactJoint) [IsProbabilityMeasure μ]
    {n : ℕ} (hn : n≠0) (f : BoundedContinuousFunction CompactJoint ℝ) :
    (∫ p,f p ∂shiftedAverage μ n) = (n:ℝ)⁻¹ *
      ∑ j ∈ Finset.range n, ∫ p,f (compactMove j p) ∂μ := by
  have I (j : ℕ) : Integrable f (μ.map (compactMove j)) := by
    letI := Measure.isProbabilityMeasure_map (μ:=μ) (compactMove_cont j).measurable.aemeasurable
    exact f.integrable _
  rw [shiftedAverage,if_neg hn,integral_smul_measure,
    integral_finset_sum_measure (fun j _=>I j),ENNReal.toReal_inv,ENNReal.toReal_natCast,smul_eq_mul]
  simp_rw [integral_map (compactMove_cont _).measurable.aemeasurable f.continuous.measurable.aestronglyMeasurable]

def moveBounded (t : ℤ) (f : BoundedContinuousFunction CompactJoint ℝ) : BoundedContinuousFunction CompactJoint ℝ :=
  f.compContinuous ⟨compactMove t,compactMove_cont t⟩

lemma shiftedAverage_stationarity_bound (μ : Measure CompactJoint) [IsProbabilityMeasure μ]
    {n : ℕ} (hn : n≠0) (f : BoundedContinuousFunction CompactJoint ℝ) :
    |(∫ p,f (compactMove 1 p) ∂shiftedAverage μ n) -
       ∫ p,f p ∂shiftedAverage μ n| ≤ 2*‖f‖*(n:ℝ)⁻¹ := by
  let u (j : ℕ) := ∫ p,f (compactMove j p) ∂μ
  have hu (j : ℕ) : |u j|≤‖f‖ := by
    have H := norm_integral_le_of_norm_le_const (μ:=μ) (f:=fun p=>f (compactMove j p))
      (C:=‖f‖) (Eventually.of_forall (fun p=>BoundedContinuousFunction.norm_coe_le_norm f _))
    simpa [u,Real.norm_eq_abs] using H
  change |(∫ p,moveBounded 1 f p ∂shiftedAverage μ n)-_|≤_
  rw [shiftedAverage_integral μ hn (moveBounded 1 f),shiftedAverage_integral μ hn f]
  have hU (j : ℕ) : (∫ p,moveBounded 1 f (compactMove j p) ∂μ)=u (j+1) := by
    change (∫ p,f (jointMove 1 (jointMove (j:ℤ) p)) ∂μ)=u (j+1)
    simp_rw [jointMove_comp,add_comm (1:ℤ),← Int.natCast_succ]
    rfl
  simp_rw [hU]
  change |(n:ℝ)⁻¹*(∑ j ∈ Finset.range n,u (j+1))-(n:ℝ)⁻¹*(∑ j ∈ Finset.range n,u j)|≤_
  rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0≤(n:ℝ)⁻¹)]
  have E : (∑ j ∈ Finset.range n,u (j+1))-(∑ j ∈ Finset.range n,u j)=u n-u 0 := by
    have h := (Finset.sum_range_succ u n).symm.trans (Finset.sum_range_succ' u n)
    linarith
  rw [E,mul_comm (2*‖f‖)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := (abs_sub (u n) (u 0)).trans (add_le_add (hu n) (hu 0))
  linarith

lemma shiftedAverage_fst (α β : ℝ) (n : ℕ) :
    (shiftedAverage (compactNishimoriJoint n α β) n).map Prod.fst =
      (disorderLaw α β).map compactDisorder := by
  let μ := compactNishimoriJoint n α β
  let δ := (disorderLaw α β).map compactDisorder
  have hbase : μ.map Prod.fst = δ := by
    unfold μ compactNishimoriJoint
    rw [Measure.map_map measurable_fst compactJoint_continuous.measurable]
    have E : Prod.fst ∘ compactJoint = compactDisorder ∘ Prod.fst := rfl
    rw [E,← Measure.map_map compactDisorder_continuous.measurable measurable_fst,finiteJoint_fst]
  have hp : IsProbabilityMeasure δ :=
    Measure.isProbabilityMeasure_map compactDisorder_continuous.measurable.aemeasurable
  have hshift (j : ℕ) : (μ.map (compactMove j)).map Prod.fst=δ := by
    rw [Measure.map_map measurable_fst (compactMove_cont _).measurable]
    have E : Prod.fst ∘ compactMove j =
        (disorderMove j : (LineEdge→EReal)→_) ∘ Prod.fst := rfl
    have HM : Measurable (disorderMove j : (LineEdge→EReal)→_) :=
      measurable_pi_lambda _ (fun e=>measurable_pi_apply _)
    rw [E,← Measure.map_map HM measurable_fst,hbase]
    unfold δ
    rw [Measure.map_map HM compactDisorder_continuous.measurable]
    have E' : (disorderMove j : (LineEdge→EReal)→_) ∘ compactDisorder =
        compactDisorder ∘ disorderMove j := rfl
    rw [E',← Measure.map_map compactDisorder_continuous.measurable (disorderMove_preserving α β j).measurable,
      (disorderMove_preserving α β j).map_eq]
  by_cases hn : n=0
  · simpa [shiftedAverage,hn,μ,δ] using hbase
  ext s hs
  rw [Measure.map_apply measurable_fst hs,shiftedAverage,if_neg hn,
    Measure.smul_apply,Measure.finset_sum_apply]
  have H (j : ℕ) : (μ.map (compactMove j)) (Prod.fst ⁻¹' s) = δ s := by
    rw [← Measure.map_apply measurable_fst hs,hshift]
  change (n:ℝ≥0∞)⁻¹ * (∑ j ∈ Finset.range n, (μ.map (compactMove j)) (Prod.fst ⁻¹' s)) = δ s
  simp_rw [H]
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_assoc,ENNReal.inv_mul_cancel,one_mul]
  · exact Nat.cast_ne_zero.mpr hn
  · exact ENNReal.natCast_ne_top n

lemma full_length_atTop : Tendsto length atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  filter_upwards [eventually_ge_atTop n] with k hk
  exact hk.trans (StrictMono.id_le length_strict _)

/-- The actual boxed Gibbs measures, translated and uniformly averaged, have a stationary
compactified limit with the fixed product disorder marginal. -/
theorem exists_actual_translated_limit (α β : ℝ) :
    ∃ P : Measure CompactJoint, IsProbabilityMeasure P ∧ MeasurePreserving (compactMove 1) P P ∧
      P.map Prod.fst=(disorderLaw α β).map compactDisorder ∧
      ∃ F : Ultrafilter ℕ, (F:Filter ℕ) ≤ atTop ∧ ∀ f : CTest,
        Tendsto (fun k=>∫ p,f p ∂shiftedAverage (compactNishimoriJoint (length k) α β) (length k))
          (F:Filter ℕ) (𝓝 (∫ p,f p ∂P)) := by
  let F : Ultrafilter ℕ := Ultrafilter.of atTop
  have hF : (F:Filter ℕ)≤atTop := Ultrafilter.of_le _
  let μ k := shiftedAverage (compactNishimoriJoint (length k) α β) (length k)
  obtain ⟨P,hP,h⟩ := GibbsFit.Binary.general_exists_actual_weak_ultralimit F μ (fun _=>inferInstance)
  letI := hP
  let ofB (f : BoundedContinuousFunction CompactJoint ℝ) : CTest := ⟨f.toContinuousMap,HasCompactSupport.of_compactSpace _⟩
  have tInv : Tendsto (fun k => ((length k:ℕ):ℝ)⁻¹) (F:Filter ℕ) (𝓝 0) :=
    (tendsto_inverse_atTop_nhds_zero_nat.comp full_length_atTop).mono_left hF
  have K : MeasurePreserving (compactMove 1) P P := by
    refine ⟨(compactMove_cont 1).measurable,?_⟩
    letI := Measure.isProbabilityMeasure_map (μ:=P) (compactMove_cont 1).measurable.aemeasurable
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    have H := (h (ofB (moveBounded 1 f))).sub (h (ofB f))
    have E : Tendsto (fun k=>(∫ p,f (compactMove 1 p) ∂μ k)-∫ p,f p ∂μ k)
        (F:Filter ℕ) (𝓝 0) := by
      apply squeeze_zero_norm (E:=ℝ) (fun k=> ?_) (by simpa using tInv.const_mul (2*‖f‖))
      simpa [Real.norm_eq_abs,μ] using
        shiftedAverage_stationarity_bound (compactNishimoriJoint (length k) α β) (length_pos k).ne' f
    have Z := tendsto_nhds_unique H E
    rw [integral_map (compactMove_cont 1).measurable.aemeasurable f.continuous.measurable.aestronglyMeasurable]
    exact sub_eq_zero.mp Z
  refine ⟨P,hP,K,?_,F,hF,h⟩
  let δ := (disorderLaw α β).map compactDisorder
  letI : IsProbabilityMeasure δ :=
    Measure.isProbabilityMeasure_map compactDisorder_continuous.measurable.aemeasurable
  letI := Measure.isProbabilityMeasure_map (μ:=P) (measurable_fst (α:=LineEdge→EReal) (β:=InfiniteSpin)).aemeasurable
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let g : BoundedContinuousFunction CompactJoint ℝ := f.compContinuous ⟨Prod.fst,continuous_fst⟩
  have E (k : ℕ) : (∫ p,g p ∂μ k)=∫ J,f J ∂δ := by
    have ww := shiftedAverage_fst α β (length k)
    change (μ k).map Prod.fst=δ at ww
    rw [← ww,integral_map measurable_fst.aemeasurable f.continuous.measurable.aestronglyMeasurable]
    rfl
  have H := (h (ofB g)).congr E
  have W := tendsto_nhds_unique H tendsto_const_nhds
  rw [integral_map measurable_fst.aemeasurable f.continuous.measurable.aestronglyMeasurable]
  exact W

#print axioms exists_actual_translated_limit
end NishimoriCoexistence
