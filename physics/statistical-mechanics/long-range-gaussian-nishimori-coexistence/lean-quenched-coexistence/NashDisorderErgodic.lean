import NashErgodicCylinder
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal Topology BigOperators ProbabilityTheory
noncomputable section
namespace NishimoriCoexistence

lemma disorderMove_add (a b : ℤ) (J : Disorder) :
    disorderMove a (disorderMove b J)=disorderMove (a+b) J := by
  funext e
  unfold disorderMove
  apply congrArg J
  apply Subtype.ext
  change ((e.val.1+a+b),(e.val.2+a+b))=(e.val.1+(a+b),e.val.2+(a+b))
  simp [add_assoc]

lemma disorderMove_nat_ae_set (α β : ℝ) (A : Set Disorder)
    (ha : ∀ᵐ J ∂disorderLaw α β,disorderMove 1 J∈A ↔ J∈A) (n : ℕ) :
    ∀ᵐ J ∂disorderLaw α β,disorderMove (n:ℤ) J∈A ↔ J∈A := by
  induction n with
  | zero =>
    apply Eventually.of_forall
    intro J
    have H : disorderMove ((0:ℕ):ℤ) J=J := by
      funext e; unfold disorderMove
      apply congrArg J; apply Subtype.ext
      change ((e.val.1+0),(e.val.2+0))=_
      simp
    rw [H]
  | succ n ih =>
    have H := (disorderMove_preserving α β (n:ℤ)).quasiMeasurePreserving.ae ha
    filter_upwards [H,ih] with J H T
    change (disorderMove 1 (disorderMove (n:ℤ) J)∈A ↔ disorderMove (n:ℤ) J∈A) at H
    rw [disorderMove_add] at H
    have E : (1:ℤ)+n = ((n+1:ℕ):ℤ) := by omega
    rw [E] at H
    exact H.trans T

set_option maxHeartbeats 850000 in
private lemma sparse_invariant_cylinder_integral (α β : ℝ) (A : Set Disorder) (hA : MeasurableSet A)
    (ha : ∀ᵐ J ∂disorderLaw α β,disorderMove 1 J∈A ↔ J∈A)
    (S : Finset LineEdge) (f : BoundedContinuousFunction (S→ℝ) ℝ) :
    (∫ J in A,f (S.restrict J) ∂disorderLaw α β)=
      (disorderLaw α β).real A * (∫ J,f (S.restrict J) ∂disorderLaw α β) := by
  let μ := disorderLaw α β
  let z (J : Disorder) := f (S.restrict J)
  let m := ∫ J,z J ∂μ
  let X (k : ℕ) (J : Disorder) := z (disorderMove ((edgeMargin S:ℤ)*k) J)-m
  let U (n : ℕ) (J : Disorder) := (n:ℝ)⁻¹*(∑ k ∈ Finset.range n,X k J)
  let c := (∫ J in A,z J ∂μ)-μ.real A*m
  have mz : Measurable z := f.continuous.measurable.comp (measurable_pi_lambda _ fun i=>measurable_pi_apply i.val)
  have zi : Integrable z μ := Integrable.of_bound mz.aestronglyMeasurable ‖f‖
    (Eventually.of_forall fun x=>BoundedContinuousFunction.norm_coe_le_norm f _)
  have Hshift (k : ℕ) : (∫ J in A,z (disorderMove ((edgeMargin S:ℤ)*k) J) ∂μ)=∫ J in A,z J ∂μ := by
    let D : Disorder→Disorder := disorderMove ((edgeMargin S:ℤ)*k)
    have hD : MeasurePreserving D μ μ := disorderMove_preserving α β _
    have H := disorderMove_nat_ae_set α β A ha (edgeMargin S*k)
    have Hae : D ⁻¹' A =ᵐ[μ] A := by
      filter_upwards [H] with J hJ
      exact propext (by simpa only [D,Nat.cast_mul,Set.mem_preimage] using hJ)
    have E : (μ.restrict A).map D=μ.restrict A := by
      rw [← Measure.restrict_congr_set Hae, ← Measure.restrict_map hD.measurable hA, hD.map_eq]
      exact Measure.restrict_congr_set Hae.symm
    change (∫ J,z (D J) ∂μ.restrict A)=∫ J,z J ∂μ.restrict A
    rw [← integral_map hD.measurable.aemeasurable mz.aestronglyMeasurable,E]
  have IX (k : ℕ) : Integrable (X k) μ := by
    have hD := disorderMove_preserving α β ((edgeMargin S:ℤ)*k)
    have zD : Integrable z (μ.map (disorderMove ((edgeMargin S:ℤ)*k))) := by
      simpa only [μ,hD.map_eq] using zi
    exact (zD.comp_measurable hD.measurable).sub (integrable_const _)
  have Xc (k : ℕ) : (∫ J in A,X k J ∂μ)=c := by
    have hD := disorderMove_preserving α β ((edgeMargin S:ℤ)*k)
    have zD : Integrable z (μ.map (disorderMove ((edgeMargin S:ℤ)*k))) := by
      simpa only [μ,hD.map_eq] using zi
    have Z : Integrable (fun J=>z (disorderMove ((edgeMargin S:ℤ)*k) J)) (μ.restrict A) :=
      (zD.comp_measurable hD.measurable).integrableOn
    unfold X
    rw [integral_sub Z (integrable_const _),
      Hshift,integral_const,smul_eq_mul,Measure.real_def,Measure.restrict_apply_univ]
    rfl
  have UI (n : ℕ) : Integrable (U n) μ :=
    (integrable_finset_sum _ fun k _=>IX k).const_mul _
  have Uc (n : ℕ) (hn : 0<n) : (∫ J in A,U n J ∂μ)=c := by
    unfold U
    rw [integral_const_mul,integral_finset_sum _ (fun k _=>(IX k).integrableOn)]
    simp only [Xc,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    have H : (n:ℝ)≠0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp
  have H (n : ℕ) (hn : 0<n) : |c|≤∫ J,|U n J| ∂μ := by
    rw [← Uc n hn]
    exact abs_integral_le_integral_abs.trans
      (setIntegral_le_integral (UI n).abs (Eventually.of_forall fun _=>abs_nonneg _))
  have HL : Tendsto (fun n=>∫ J,|U n J| ∂μ) atTop (𝓝 0) :=
    sparse_disorder_average_centered_L1 α β S f f.continuous.measurable (norm_nonneg f)
      (fun x=>by simpa only [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm f x)
  have HC : |c|≤0 := le_of_tendsto_of_tendsto tendsto_const_nhds HL
    (by filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn using H n hn)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm HC (abs_nonneg _)))

theorem actual_disorder_shift_zero_one (α β : ℝ) (A : Set Disorder) (hA : MeasurableSet A)
    (ha : ∀ᵐ J ∂disorderLaw α β,disorderMove 1 J∈A ↔ J∈A) :
    disorderLaw α β A=0 ∨ disorderLaw α β A=1 := by
  let μ := disorderLaw α β
  let ν := μ.restrict A
  let ξ := μ A • μ
  letI : IsFiniteMeasure ξ := by
    constructor
    change (μ A • μ) univ < ⊤
    rw [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
    exact measure_lt_top μ A
  let p (S : Finset LineEdge) := ν.map S.restrict
  haveI (S : Finset LineEdge) : IsFiniteMeasure (p S) := inferInstance
  have hp : IsProjectiveLimit ν p := fun _=>rfl
  have hq : IsProjectiveLimit ξ p := by
    intro S
    have mS : Measurable (S.restrict : Disorder→(S→ℝ)) :=
      measurable_pi_lambda _ fun i=>measurable_pi_apply i.val
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    rw [integral_map mS.aemeasurable f.continuous.measurable.aestronglyMeasurable,
      integral_map mS.aemeasurable f.continuous.measurable.aestronglyMeasurable]
    change (∫ J,f (S.restrict J) ∂ξ)=∫ J,f (S.restrict J) ∂ν
    rw [show ξ=μ A • μ from rfl,integral_smul_measure,smul_eq_mul]
    exact (sparse_invariant_cylinder_integral α β A hA ha S f).symm
  have H : ν=ξ := hp.unique hq
  have HE := congrArg (fun m : Measure Disorder=>m A) H
  change μ.restrict A A=(μ A • μ) A at HE
  rw [Measure.restrict_apply_self, Measure.smul_apply,smul_eq_mul] at HE
  have hr := congrArg ENNReal.toReal HE
  rw [ENNReal.toReal_mul] at hr
  have hs : (μ A).toReal*((μ A).toReal-1)=0 := by nlinarith
  rcases mul_eq_zero.mp hs with HH|HH
  · left
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.zero_ne_top).mp (by simpa using HH)
  · right
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.one_ne_top).mp (by simpa using sub_eq_zero.mp HH)

#print axioms actual_disorder_shift_zero_one
end NishimoriCoexistence
