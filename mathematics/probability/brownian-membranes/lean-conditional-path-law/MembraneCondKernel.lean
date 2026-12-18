import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Topology.Order.Real
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
namespace MembraneLaw
variable {D X : Type*} [MeasurableSpace D] [MeasurableSpace X]
  [StandardBorelSpace X] [Nonempty X] [MeasurableSingletonClass X]

theorem finite_distinct_atom_bound {n : ℕ} (γ : Measure (Fin n→X)) [IsProbabilityMeasure γ]
    (ν : Measure X) (hm : ∀ i, Measure.map (fun x : Fin n→X => x i) γ=ν)
    (hI : ∀ᵐ x ∂γ, Function.Injective x) (z : X) :
    (n:ℝ≥0∞)*ν {z}≤1 := by
  let E (i : Fin n) : Set (Fin n→X) := (fun x => x i) ⁻¹' {z}
  have hE i : MeasurableSet (E i) := (measurable_pi_apply i) (measurableSet_singleton _)
  have ha : Pairwise (Function.onFun (AEDisjoint γ) E) := by
    intro i j hij
    change γ (E i ∩ E j)=0
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hI] with x hx
    rintro ⟨hi,hj⟩
    exact hij (hx (hi.trans hj.symm))
  have hmass i : γ (E i)=ν {z} := by
    rw [←hm i,Measure.map_apply (measurable_pi_apply _) (measurableSet_singleton _)]
  have hu := measure_mono (μ:=γ) (subset_univ (⋃ i,E i))
  rwa [measure_iUnion₀ ha (fun i => (hE i).nullMeasurableSet),measure_univ,
    tsum_fintype,Finset.sum_congr rfl (fun i _ => hmass i),
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hu

structure ActualJointLawFamily (P : Measure (D×X)) where
  joint : ∀ n : ℕ, Measure (D × (Fin (n+1)→X))
  probability : ∀ n, IsProbabilityMeasure (joint n)
  marginal : ∀ n i, Measure.map (fun x => (x.1,x.2 i)) (joint n)=P
  distinct : ∀ n, ∀ᵐ x ∂joint n, Function.Injective x.2

theorem actual_kernel_fixed_count_bound (P : Measure (D×X)) [IsProbabilityMeasure P]
    (F : ActualJointLawFamily P) (n : ℕ) :
    ∀ᵐ w ∂P.fst, ∀ z : X, ((n+1:ℕ):ℝ≥0∞)*(P.condKernel w) {z}≤1 := by
  let Q := F.joint n
  haveI : IsProbabilityMeasure Q := F.probability n
  let κ := Q.condKernel
  have hm (i : Fin (n+1)) : Measurable (fun x : Fin (n+1)→X => x i) := measurable_pi_apply i
  have he : Q.fst=P.fst := by
    have hh := congrArg Measure.fst (F.marginal n 0)
    have hme : Measurable (fun x : D × (Fin (n+1)→X) => x.2 0) := (hm 0).comp measurable_snd
    rw [Measure.fst_map_prodMk hme] at hh
    exact hh
  have hP (i : Fin (n+1)) : P = P.fst ⊗ₘ κ.map (fun x => x i) := by
    rw [Measure.compProd_map (hm i), ←he, Measure.disintegrate]
    exact (F.marginal n i).symm
  have hcond (i : Fin (n+1)) :
      ∀ᵐ w ∂P.fst, Measure.map (fun x : Fin (n+1)→X => x i) (κ w)=P.condKernel w := by
    filter_upwards [eq_condKernel_of_measure_eq_compProd _ (hP i)] with w hw
    simpa only [Kernel.map_apply _ (hm i)] using hw
  have hdist : ∀ᵐ w ∂P.fst, ∀ᵐ x ∂κ w, Function.Injective x := by
    rw [←he]
    apply Measure.ae_ae_of_ae_compProd (p := fun x => Function.Injective x.2)
    rw [Measure.disintegrate]
    exact F.distinct n
  filter_upwards [ae_all_iff.mpr hcond,hdist] with w hw hI z
  exact finite_distinct_atom_bound (κ w) (P.condKernel w) hw hI z

theorem actual_conditional_membrane_atomless (P : Measure (D×X)) [IsProbabilityMeasure P]
    (F : ActualJointLawFamily P) :
    ∀ᵐ w ∂P.fst, ∀ z : X, (P.condKernel w) {z}=0 := by
  filter_upwards [ae_all_iff.mpr (actual_kernel_fixed_count_bound P F)] with w H z
  let r := (P.condKernel w) {z}
  by_contra hn
  have hr : r≠0 := hn
  have hrTop : r≠⊤ := measure_ne_top _ _
  obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt (ENNReal.inv_ne_top.mpr hr)
  have hn' : r⁻¹ < ((n+1:ℕ):ℝ≥0∞) := hn.trans_le (by norm_cast; omega)
  have hm := (ENNReal.mul_lt_mul_right (c:=r) hr hrTop).mpr hn'
  rw [ENNReal.inv_mul_cancel hr hrTop] at hm
  exact (not_lt_of_ge (H n z)) hm

theorem actual_membrane_not_driver_function (P : Measure (D×X)) [IsProbabilityMeasure P]
    (F : ActualJointLawFamily P) :
    ¬∃ (f : D→X) (hf : Measurable f), P = P.fst ⊗ₘ Kernel.deterministic f hf := by
  rintro ⟨f,hf,h⟩
  have hK := eq_condKernel_of_measure_eq_compProd _ h
  have hBad : ∀ᵐ w ∂P.fst, False := by
    filter_upwards [hK,actual_conditional_membrane_atomless P F] with w hw h0
    have hzero := h0 (f w)
    rw [←hw,Kernel.deterministic_apply,Measure.dirac_apply_of_mem (mem_singleton _)] at hzero
    norm_num at hzero
  have hNull : P.fst=0 := by simpa using hBad
  have h1 : P.fst univ=1 := measure_univ
  rw [hNull] at h1
  simpa using h1

end MembraneLaw
