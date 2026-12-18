import TFIMDipoleGaussianProjectionAssembly
import TFIMDipoleGaussianWeightContraction
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.SetToL1
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
namespace SignedTFIM
open MeasureTheory Set Metric
open scoped ENNReal
noncomputable def gaussNormalization : ℝ :=
  ∫ x : GaussianE, gaussK 1 x
noncomputable def gaussNormalized (s : ℝ) (x : GaussianE) : ℝ :=
  (s^3/gaussNormalization)*gaussK s x
theorem gaussK_integrable (s : ℝ) (hs : 0<s) : Integrable (gaussK s) := by
  simpa [gaussK,neg_mul] using gauss_even_decay_integrable (s^2) (by positivity) 0
theorem gaussNormalization_pos : 0 < gaussNormalization := by
  unfold gaussNormalization
  apply (integral_pos_iff_support_of_nonneg (fun _ => Real.exp_nonneg _) (gaussK_integrable 1 zero_lt_one)).mpr
  simp [Function.support,gaussK,Real.exp_ne_zero]
theorem gaussNormalized_nonneg (s : ℝ) (hs : 0<s) (x : GaussianE) :
    0 ≤ gaussNormalized s x := mul_nonneg (div_nonneg (pow_nonneg hs.le _) gaussNormalization_pos.le) (Real.exp_nonneg _)
theorem gaussNormalized_integrable (s : ℝ) (hs : 0<s) : Integrable (gaussNormalized s) :=
  (gaussK_integrable s hs).const_mul _
theorem gaussNormalized_mass (s : ℝ) (hs : 0<s) :
    ∫ x : GaussianE, gaussNormalized s x = 1 := by
  have hZ := gaussNormalization_pos
  unfold gaussNormalized
  rw [integral_const_mul]
  have he (x : GaussianE) : gaussK s x = gaussK 1 (s • x) := by
    simp [gaussK,norm_smul,Real.norm_of_nonneg hs.le,mul_pow]
  simp_rw [he]
  have hM : Measurable (fun x : GaussianE => s • x) := by fun_prop
  rw [← integral_map hM.aemeasurable (by unfold gaussK; fun_prop : Continuous (gaussK 1)).aestronglyMeasurable,
    Measure.map_addHaar_smul volume hs.ne',integral_smul_measure,finrank_euclideanSpace,Fintype.card_fin,
    ENNReal.toReal_ofReal (abs_nonneg _),abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hs.le _))]
  change s^3/gaussNormalization*((s^3)⁻¹*gaussNormalization)=1
  field_simp [hs.ne',hZ.ne']
theorem gaussNormalized_sub_swap (s : ℝ) (x y : GaussianE) :
    gaussNormalized s (x-y) = gaussNormalized s (y-x) := by
  have h : ‖x-y‖=‖y-x‖ := norm_sub_rev _ _
  simp [gaussNormalized,gaussK,h]
theorem gaussNormalized_translate_integrable (s : ℝ) (hs : 0<s) (y : GaussianE) :
    Integrable (fun x : GaussianE => gaussNormalized s (x-y)) := by
  exact (measurePreserving_sub_right (volume : Measure GaussianE) y).integrable_comp_of_integrable
    (gaussNormalized_integrable s hs)
theorem gaussNormalized_translate_mass (s : ℝ) (hs : 0<s) (y : GaussianE) :
    (∫ x : GaussianE, gaussNormalized s (x-y))=1 := by
  have h := integral_map (μ := (volume : Measure GaussianE))
    (by fun_prop : Measurable (fun x : GaussianE => x-y)).aemeasurable
    (f := gaussNormalized s) (by unfold gaussNormalized gaussK; fun_prop : Continuous (gaussNormalized s)).aestronglyMeasurable
  rw [(measurePreserving_sub_right (volume : Measure GaussianE) y).map_eq] at h
  exact h.symm.trans (gaussNormalized_mass s hs)
noncomputable def gaussBallWeight (s : ℝ) (c x : GaussianE) (r : ℝ) : ℝ :=
  ∫ y in closedBall c r, gaussNormalized s (x-y)
theorem gaussBallWeight_nonneg (s : ℝ) (hs : 0<s) (c x : GaussianE) (r : ℝ) :
    0≤gaussBallWeight s c x r := integral_nonneg (fun _ => gaussNormalized_nonneg s hs _)
theorem gaussBallWeight_column (s : ℝ) (hs : 0<s) (c : GaussianE) (r : ℝ) :
    Integrable (fun x => gaussBallWeight s c x r) ∧
      (∫ x, gaussBallWeight s c x r) = (volume : Measure GaussianE).real (closedBall c r) := by
  let ν := (volume : Measure GaussianE).restrict (closedBall c r)
  let F : GaussianE×GaussianE → ℝ := fun p => gaussNormalized s (p.1-p.2)
  have hSm : StronglyMeasurable F := by
    apply Continuous.stronglyMeasurable
    unfold F gaussNormalized gaussK
    fun_prop
  haveI : IsFiniteMeasure ν := ⟨by simpa [ν,Measure.restrict_apply_univ] using (measure_closedBall_lt_top (x:=c) (r:=r))⟩
  have hf : Integrable F (volume.prod ν) := by
    apply (integrable_prod_iff' hSm.aestronglyMeasurable).mpr
    constructor
    · exact ae_of_all _ (gaussNormalized_translate_integrable s hs)
    · have hh : (fun y : GaussianE => ∫ x : GaussianE, ‖F (x,y)‖) = (fun _ => (1:ℝ)) := by
        funext y
        change (∫ x : GaussianE, ‖gaussNormalized s (x-y)‖) = 1
        simpa only [Real.norm_of_nonneg (gaussNormalized_nonneg s hs _)] using gaussNormalized_translate_mass s hs y
      rw [hh]; exact integrable_const _
  refine ⟨hf.integral_prod_left,?_⟩
  change (∫ x : GaussianE, ∫ y, F (x,y) ∂ν) = _
  rw [← integral_prod F hf,integral_prod_symm F hf]
  change (∫ y, ∫ x : GaussianE, gaussNormalized s (x-y) ∂volume ∂ν) = _
  simp only [gaussNormalized_translate_mass s hs,integral_const,smul_eq_mul,mul_one,
    ν,measureReal_def,Measure.restrict_apply_univ]
#print axioms gaussBallWeight_column
end SignedTFIM
namespace SignedTFIM
open MeasureTheory Set Metric
open scoped RealInnerProductSpace
theorem gaussBallWeight_row {ι : Type*} [Fintype ι] (s : ℝ) (hs : 0<s)
    (c : ι → GaussianE) (r : ℝ)
    (hdis : Pairwise fun i j => Disjoint (closedBall (c i) r) (closedBall (c j) r))
    (x : GaussianE) : ∑ i, gaussBallWeight s (c i) x r ≤ 1 := by
  let Q := fun y => gaussNormalized s (x-y)
  let B := fun i => closedBall (c i) r
  have hi : Integrable Q := by
    simpa only [Q,gaussNormalized_sub_swap s x] using gaussNormalized_translate_integrable s hs x
  have hInt (i : ι) : Integrable ((B i).indicator Q) :=
    hi.indicator isClosed_closedBall.measurableSet
  have hSumI : Integrable (fun y => ∑ i, (B i).indicator Q y) :=
    integrable_finset_sum _ (fun i _=>hInt i)
  have hb (y : GaussianE) : ∑ i, (B i).indicator Q y ≤ Q y := by
    classical
    by_cases h : ∃ i, y∈B i
    · obtain ⟨i,hi⟩ := h
      rw [Finset.sum_eq_single i (fun j _ hj => indicator_of_notMem
        (fun hj' => Set.disjoint_left.mp (hdis hj) hj' hi) Q)
        (fun h0 => (h0 (Finset.mem_univ i)).elim),indicator_of_mem hi]
    · have hz (i : ι) : (B i).indicator Q y=0 := indicator_of_notMem (fun hm => h ⟨i,hm⟩) _
      simp_rw [hz,Finset.sum_const_zero]
      exact gaussNormalized_nonneg s hs _
  have he : (∫ y, Q y)=1 := by
    simpa only [Q,gaussNormalized_sub_swap s x] using gaussNormalized_translate_mass s hs x
  calc
    _ = ∫ y, ∑ i, (B i).indicator Q y := by
      rw [integral_finset_sum _ (fun i _=>hInt i)]
      simp only [integral_indicator isClosed_closedBall.measurableSet,B,Q,gaussBallWeight]
    _ ≤ ∫ y, Q y := integral_mono hSumI hi hb
    _ = 1 := he
noncomputable def gaussNormalizedEndpoint {ι : Type*} [Fintype ι] (s r : ℝ)
    (c v : ι → GaussianE) (x : GaussianE) : GaussianE :=
  ∑ i, gaussBallWeight s (c i) x r • v i
theorem gaussNormalizedEndpoint_l2 {ι : Type*} [Fintype ι] (s r : ℝ) (hs : 0<s)
    (c v : ι → GaussianE)
    (hdis : Pairwise fun i j => Disjoint (closedBall (c i) r) (closedBall (c j) r)) :
    ∃ h : MemLp (gaussNormalizedEndpoint s r c v) 2 volume,
      ‖h.toLp _‖^2 ≤ (volume : Measure GaussianE).real (closedBall 0 r)*∑ i,‖v i‖^2 := by
  have hM (i : ι) : (∫ x, gaussBallWeight s (c i) x r) =
      (volume : Measure GaussianE).real (closedBall 0 r) := by
    rw [(gaussBallWeight_column s hs (c i) r).2,measureReal_def,
      Measure.addHaar_closedBall_center]
    rfl
  obtain ⟨h,hb⟩ := gaussSmear_weighted_L2_integral volume
    (fun i x => gaussBallWeight s (c i) x r) v ((volume : Measure GaussianE).real (closedBall 0 r))
    (fun i => (gaussBallWeight_column s hs (c i) r).1)
    (fun x i => gaussBallWeight_nonneg s hs (c i) x r)
    (gaussBallWeight_row s hs c r hdis) hM
  refine ⟨h,?_⟩
  rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]
  refine (le_of_eq ?_).trans hb
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp] with x hx
  exact congrArg (fun z : GaussianE => ‖z‖^2) hx
#print axioms gaussNormalizedEndpoint_l2
end SignedTFIM

namespace SignedTFIM
open MeasureTheory Set Metric
theorem gaussBallWeight_eq_scalar (s : ℝ) (c x : GaussianE) (r : ℝ) :
    gaussBallWeight s c x r = s^3/gaussNormalization*gaussBallScalar s c x r := by
  unfold gaussBallWeight gaussNormalized gaussBallScalar
  exact integral_const_mul _ _
theorem gaussSmearFlux_normalized_decomp {ι : Type*} [Fintype ι] (a b r : ℝ)
    (c v : ι → GaussianE) :
    gaussSmearFlux a b r c v =
      (-2*gaussNormalization) • gaussNormalizedEndpoint b r c v +
        (2*gaussNormalization) • gaussNormalizedEndpoint a r c v := by
  have hz := gaussNormalization_pos.ne'
  funext x
  unfold gaussSmearFlux gaussBallFluxField gaussNormalizedEndpoint
  simp only [Pi.add_apply,Pi.smul_apply,Finset.smul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_smul,smul_smul,← add_smul, gaussBallWeight_eq_scalar, gaussBallWeight_eq_scalar]
  congr 1
  field_simp
  <;> ring
theorem gaussSmearFlux_uniform_bound {ι : Type*} [Fintype ι]
    (a b r : ℝ) (ha : 0<a) (hb : 0<b) (c v : ι → GaussianE)
    (hdis : Pairwise fun i j => Disjoint (closedBall (c i) r) (closedBall (c j) r)) :
    ‖(gaussSmearFlux_memLp a b r ha hb c v).toLp _‖ ≤
      4*gaussNormalization*Real.sqrt ((volume : Measure GaussianE).real (closedBall 0 r) * ∑ i,‖v i‖^2) := by
  let M := (volume : Measure GaussianE).real (closedBall 0 r)*∑ i,‖v i‖^2
  have hM : 0≤M := mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hz := gaussNormalization_pos
  obtain ⟨hA,hAn⟩ := gaussNormalizedEndpoint_l2 a r ha c v hdis
  obtain ⟨hB,hBn⟩ := gaussNormalizedEndpoint_l2 b r hb c v hdis
  have haN : ‖hA.toLp _‖ ≤ Real.sqrt M := by
    nlinarith [Real.sq_sqrt hM,Real.sqrt_nonneg M,norm_nonneg (hA.toLp _)]
  have hbN : ‖hB.toLp _‖ ≤ Real.sqrt M := by
    nlinarith [Real.sq_sqrt hM,Real.sqrt_nonneg M,norm_nonneg (hB.toLp _)]
  have he := gaussSmearFlux_normalized_decomp a b r c v
  have hLp : (gaussSmearFlux_memLp a b r ha hb c v).toLp _ =
      (-2*gaussNormalization) • hB.toLp _ + (2*gaussNormalization) • hA.toLp _ := by
    rw [← MemLp.toLp_const_smul,← MemLp.toLp_const_smul,←MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (ae_of_all _ (congr_fun he))
  rw [hLp]
  calc
    _ ≤ ‖(-2*gaussNormalization) • hB.toLp _‖ + ‖(2*gaussNormalization) • hA.toLp _‖ := norm_add_le _ _
    _ ≤ (2*gaussNormalization)*Real.sqrt M+(2*gaussNormalization)*Real.sqrt M := by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonpos (by linarith),
        abs_of_nonneg (by positivity),show -(-2*gaussNormalization)=2*gaussNormalization by ring]
      exact add_le_add (mul_le_mul_of_nonneg_left hbN (by positivity)) (mul_le_mul_of_nonneg_left haN (by positivity))
    _ = _ := by unfold M; ring
theorem gaussSmearPoissonEnergy_uniform {ι : Type*} [Fintype ι]
    (a b r : ℝ) (ha : 0<a) (hab : a≤b) (c v : ι → GaussianE)
    (hdis : Pairwise fun i j => Disjoint (closedBall (c i) r) (closedBall (c j) r)) :
    ‖(gaussSmearGradient_memLp a b r ha hab c v).toLp _‖ ≤
      4*gaussNormalization*Real.sqrt ((volume : Measure GaussianE).real (closedBall 0 r)*∑ i,‖v i‖^2) :=
  (gaussSmearPoissonEnergyNorm a b r ha hab c v).trans
    (gaussSmearFlux_uniform_bound a b r ha (ha.trans_le hab) c v hdis)
#print axioms gaussSmearPoissonEnergy_uniform
end SignedTFIM

