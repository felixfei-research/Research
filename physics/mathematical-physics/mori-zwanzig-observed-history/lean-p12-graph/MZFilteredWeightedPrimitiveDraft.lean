import MZFilteredSmoothHistoryOpsDraft

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace MZResidue
variable {I : Type*} [Fintype I]
local notation "E" => EuclideanSpace ℂ I
local notation "L2" => Lp E 2 (volume : Measure ℝ)
local notation "Lscalar" => Lp ℂ 2 (volume : Measure ℝ)

def primitiveWeight (a t : ℝ) : ℝ → ℂ := (Ioc 0 t).indicator (fun s => (Real.exp (a*s):ℂ))

theorem primitiveWeight_memLp (a t : ℝ) (ha : 0≤a) : MemLp (primitiveWeight a t) 2 volume := by
  let c := (Real.exp (a*t):ℂ)
  have h0 : MemLp ((Ioc 0 t).indicator (fun _ : ℝ => c)) 2 volume :=
    memLp_indicator_const 2 measurableSet_Ioc c (Or.inr (by simp))
  apply h0.mono (((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id).rexp).stronglyMeasurable.indicator
    measurableSet_Ioc).aestronglyMeasurable)
  filter_upwards [] with s
  by_cases hs : s∈Ioc (0:ℝ) t
  · rw [indicator_of_mem hs,indicator_of_mem hs]
    change ‖(Real.exp (a*s):ℂ)‖≤‖c‖
    simp only [c,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 ha)
  · simp [hs]

def weightedPrimitiveCLM (a t : ℝ) (ha : 0≤a) : L2 →L[ℂ] E :=
  let k : Lscalar := (primitiveWeight_memLp a t ha).toLp (primitiveWeight a t)
  let L := PiLp.continuousLinearEquiv 2 ℂ (fun _ : I => ℂ)
  L.symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi fun i =>
    (innerSL ℂ k).comp ((EuclideanSpace.proj i : E →L[ℂ] ℂ).compLpL 2 volume))

theorem unweight_integrableOn_Ioc (a t : ℝ) (ha : 0≤a) (p : L2) :
    IntegrableOn (unweight a p) (Ioc 0 t) volume := by
  have hp : IntegrableOn p (Ioc (0:ℝ) t) volume :=
    integrableOn_Lp_of_measure_ne_top p (by norm_num) (by simp)
  apply (hp.norm.const_mul (Real.exp (a*t))).mono'
  · exact (Continuous.aestronglyMeasurable (by fun_prop : Continuous (fun s : ℝ => Real.exp (a*s)))).smul hp.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    change ‖Real.exp (a*s) • p s‖≤_
    rw [norm_smul,Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 ha)) (norm_nonneg _)

theorem weightedPrimitiveCLM_exact (a t : ℝ) (ha : 0≤a) (ht : 0≤t) (p : L2) :
    weightedPrimitiveCLM a t ha p = primitive (unweight a p) t := by
  let k : Lscalar := (primitiveWeight_memLp a t ha).toLp (primitiveWeight a t)
  ext i
  let P : E →L[ℂ] ℂ := EuclideanSpace.proj i
  change inner ℂ k (P.compLp p) = P (∫ s in (0:ℝ)..t, unweight a p s)
  rw [intervalIntegral.integral_of_le ht, ← P.integral_comp_comm (unweight_integrableOn_Ioc a t ha p),
    MeasureTheory.L2.inner_def, ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards [(primitiveWeight_memLp a t ha).coeFn_toLp,P.coeFn_compLp p] with s hs hps
  rw [hps]
  change inner ℂ ((primitiveWeight_memLp a t ha).toLp (primitiveWeight a t) s) (P (p s)) = _
  rw [hs]
  by_cases hs' : s∈Ioc (0:ℝ) t
  · rw [primitiveWeight,indicator_of_mem hs',indicator_of_mem hs']
    change P (p s)*starRingEnd ℂ (Real.exp (a*s):ℂ) = P (Real.exp (a*s) • p s)
    rw [← Complex.coe_smul,map_smul,smul_eq_mul]
    rw [show (starRingEnd ℂ) (Real.exp (a*s):ℂ) = (Real.exp (a*s):ℂ) by exact Complex.conj_ofReal _]
    exact mul_comm _ _
  · simp [primitiveWeight,hs']

theorem primitive_unweight_respects_ae (a t : ℝ) (ht : 0≤t) {f g : ℝ → E}
    (h : f =ᵐ[volume.restrict (Ioc 0 t)] g) :
    primitive (unweight a f) t=primitive (unweight a g) t := by
  unfold primitive
  rw [intervalIntegral.integral_of_le ht,intervalIntegral.integral_of_le ht]
  apply integral_congr_ae
  filter_upwards [h] with s hs
  exact congrArg (fun x : E => Real.exp (a*s) • x) hs

#print axioms weightedPrimitiveCLM_exact
end MZResidue
