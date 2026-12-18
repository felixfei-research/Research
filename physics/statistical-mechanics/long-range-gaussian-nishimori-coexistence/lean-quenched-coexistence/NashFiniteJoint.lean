import NashJointModel
import NashUniformPair
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.MeasureTheory.Integral.Bochner.Basic
open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace NishimoriCoexistence
open NishimoriOrder

def fairSpinLaw : Measure InfiniteSpin :=
  Measure.infinitePi (fun _ : ℤ => (PMF.bernoulli (1/2) (by norm_num)).toMeasure)

instance : IsProbabilityMeasure fairSpinLaw := by
  unfold fairSpinLaw; infer_instance

def embedBoxSpin {n : ℕ} (s : Spin (Fin n)) (x : InfiniteSpin) (j : ℤ) : Bool :=
  if h : 0≤j ∧ j<n then s ⟨j.toNat,by omega⟩ else x j

lemma embedBoxSpin_measurable {n : ℕ} (s : Spin (Fin n)) : Measurable (embedBoxSpin s) := by
  apply measurable_pi_lambda; intro i
  unfold embedBoxSpin
  split
  · exact measurable_const
  · exact measurable_pi_apply i

@[simp] lemma embedBoxSpin_internal {n : ℕ} (s : Spin (Fin n)) (x : InfiniteSpin) (i : Fin n) :
    embedBoxSpin s x (insideSite i)=s i := by
  unfold embedBoxSpin insideSite
  have h : 0≤(i.val:ℤ) ∧ (i.val:ℤ)<(n:ℤ) := ⟨by positivity,by exact_mod_cast i.isLt⟩
  rw [dif_pos h]
  rfl

def paddedLaw {n : ℕ} (s : Spin (Fin n)) : Measure InfiniteSpin :=
  fairSpinLaw.map (embedBoxSpin s)

instance {n : ℕ} (s : Spin (Fin n)) : IsProbabilityMeasure (paddedLaw s) :=
  Measure.isProbabilityMeasure_map (embedBoxSpin_measurable s).aemeasurable

def jointGiven (n : ℕ) (β : ℝ) (J : Disorder) : Measure Joint :=
  ∑ s : Spin (Fin n), ENNReal.ofReal (posteriorWeight edgeLeft edgeRight (fun _=>β)
      (internalDisorder n J) s) • (paddedLaw s).map (fun x => (J,x))

private lemma padPair_measurable (J : Disorder) : Measurable (fun x : InfiniteSpin => (J,x)) :=
  measurable_const.prodMk measurable_id

lemma jointGiven_measurable (n : ℕ) (β : ℝ) : Measurable (jointGiven n β) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  have hJ : Measurable (internalDisorder n) := measurable_pi_lambda _ fun _=>measurable_pi_apply _
  have hJx : Measurable (fun p : Joint=> (p.1,p.2)) := measurable_id
  have hmap (s : Spin (Fin n)) :
      Measurable (fun J : Disorder => ((paddedLaw s).map (fun x=>(J,x))) A) := by
    simp_rw [Measure.map_apply (padPair_measurable _) hA]
    exact measurable_measure_prodMk_left hA
  simp only [jointGiven,Measure.finset_sum_apply,Measure.smul_apply,smul_eq_mul]
  exact Finset.measurable_sum _ fun s _=>
    (((posteriorWeight_measurable edgeLeft edgeRight (fun _=>β) s).comp hJ).ennreal_ofReal).mul (hmap s)

instance (n : ℕ) (β : ℝ) (J : Disorder) : IsProbabilityMeasure (jointGiven n β J) := by
  constructor
  simp only [jointGiven,Measure.finset_sum_apply,Measure.smul_apply,smul_eq_mul]
  have H (s : Spin (Fin n)) : ((paddedLaw s).map (fun x=>(J,x))) univ=1 := by
    rw [Measure.map_apply (padPair_measurable _) MeasurableSet.univ]
    simp
  simp_rw [H,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _=>posteriorWeight_nonneg ..),posteriorWeight_sum]
  norm_num

def finiteJoint (n : ℕ) (α β : ℝ) : Measure Joint :=
  (disorderLaw α β).bind (jointGiven n β)

instance (n : ℕ) (α β : ℝ) : IsProbabilityMeasure (finiteJoint n α β) := by
  constructor
  rw [finiteJoint,Measure.bind_apply MeasurableSet.univ (jointGiven_measurable n β).aemeasurable]
  simp only [measure_univ,lintegral_const,measure_univ,mul_one]

lemma jointGiven_fst (n : ℕ) (β : ℝ) (J : Disorder) :
    (jointGiven n β J).map Prod.fst = Measure.dirac J := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs]
  by_cases H : J∈s
  · have E : ((fun x : InfiniteSpin => (J,x)) ⁻¹' (Prod.fst ⁻¹' s)) = Set.univ := by
      ext x; simp [H]
    simp only [jointGiven,Measure.finset_sum_apply,Measure.smul_apply,smul_eq_mul]
    simp_rw [Measure.map_apply (padPair_measurable _) (measurable_fst hs),E,measure_univ,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _=>posteriorWeight_nonneg ..),posteriorWeight_sum]
    simp [Measure.dirac_apply' _ hs,H]
  · have E : ((fun x : InfiniteSpin => (J,x)) ⁻¹' (Prod.fst ⁻¹' s)) = ∅ := by
      ext x; simp [H]
    simp only [jointGiven,Measure.finset_sum_apply,Measure.smul_apply,smul_eq_mul]
    simp_rw [Measure.map_apply (padPair_measurable _) (measurable_fst hs),E,measure_empty,mul_zero]
    simp [Measure.dirac_apply' _ hs,H]

lemma finiteJoint_fst (n : ℕ) (α β : ℝ) :
    (finiteJoint n α β).map Prod.fst = disorderLaw α β := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs,finiteJoint,
    Measure.bind_apply (measurable_fst hs) (jointGiven_measurable n β).aemeasurable]
  have H (J : Disorder) : jointGiven n β J (Prod.fst ⁻¹' s) = s.indicator (fun _=>1) J := by
    rw [← Measure.map_apply measurable_fst hs,jointGiven_fst,Measure.dirac_apply' _ hs]
    rfl
  simp_rw [H]
  rw [lintegral_indicator hs]
  simp

#print axioms finiteJoint_fst
end NishimoriCoexistence
