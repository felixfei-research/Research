import MakJointPrimitive
open Filter Finset MeasureTheory Set
open scoped ENNReal Topology InnerProductSpace
namespace MakWindow
open WiredTransfer
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable {Ω V E : Type*} [mΩ : MeasurableSpace Ω] [DecidableEq V] [DecidableEq E]

theorem regularized_diagonal_conductance (N : Network V E) {ε : ℝ} (hε : 0<ε) (e : E) :
    regularizedKernel N ε e e ≤ 2 * N.conductance e / ε := by
  rw [regularized_kernel_is_transfer_current N hε]
  let x := incidence N e
  calc
    ⟪x,vertexResolvent N ε x⟫_ℝ ≤ ‖x‖ * ‖vertexResolvent N ε x‖ := real_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖x‖ / ε) := mul_le_mul_of_nonneg_left (resolvent_energy N hε x).1 (norm_nonneg _)
    _ = ‖x‖ ^ 2 / ε := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (incidence_norm_squared_le N e) hε.le

theorem diagonal_long_edge_split (N : Network V E) {ε : ℝ} (hε : 0<ε) (e : E) :
    ENNReal.ofReal (wiredKernel N e e) ≤
      ENNReal.ofReal (wiredKernel N e e-regularizedKernel N ε e e) +
        ENNReal.ofReal (2 / ε) * ENNReal.ofReal (N.conductance e) := by
  have h := regularized_diagonal_conductance N hε e
  have hc := (N.positive e).le
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 / ε)]
  have h₁ : wiredKernel N e e ≤
      (wiredKernel N e e-regularizedKernel N ε e e)+(2/ε)*N.conductance e := by
    linarith only [show regularizedKernel N ε e e ≤ (2/ε)*N.conductance e from h.trans_eq (by ring)]
  exact (ENNReal.ofReal_le_ofReal h₁).trans ENNReal.ofReal_add_le

theorem long_marked_singleton_expectation
    (μ : Measure Ω) [IsFiniteMeasure μ] (m : Ω→E→Bool) (K : Ω→E→E→ℝ)
    (env : {m : MeasurableSpace Ω // m≤mΩ}) (P : Ω→E→Prop)
    (hP : ∀ e,@MeasurableSet Ω env.val {ω | P ω e})
    (hm : ∀ e,Measurable (fun ω => m ω e))
    (hK : ∀ e, Measurable (fun ω => K ω e e))
    (hKn : ∀ ω e,0≤K ω e e) (hKb : ∀ ω e,K ω e e≤1) (hLaw : HasConditionalTransfer μ m K env.val)
    (e : E) :
    (∫⁻ ω,(if P ω e ∧ m ω e=true then 1 else 0 : ℝ≥0∞) ∂μ) =
      ∫⁻ ω,if P ω e then ENNReal.ofReal (K ω e e) else 0 ∂μ := by
  classical
  let f : Ω→ℝ := ({ω | P ω e} : Set Ω).indicator (fun _ => 1)
  have hf : @Measurable Ω ℝ env.val _ f := by
    letI : MeasurableSpace Ω := env.val
    exact measurable_const.indicator (hP e)
  have hB : ∃ C : ℝ,∀ ω,|f ω|≤C := by
    refine ⟨1,fun ω => ?_⟩
    by_cases h : P ω e <;> simp [f,Set.indicator,h]
  have eq := hLaw {e} f hf hB
  have e₁ (ω : Ω) : f ω * oneIf (includes m {e} ω) =
      (if P ω e ∧ m ω e=true then 1 else 0 : ℝ) := by
    by_cases h : P ω e <;> cases h' : m ω e <;> simp [f,oneIf,includes,Set.indicator,h,h']
  have e₂ (ω : Ω) : f ω * minor {e} (K ω) =
      (if P ω e then K ω e e else 0) := by
    letI : Unique {i : E // i∈({e} : Finset E)} :=
      ⟨⟨⟨e,mem_singleton_self e⟩⟩,fun i => Subtype.ext (mem_singleton.mp i.property)⟩
    have he : minor {e} (K ω) = K ω e e := by
      unfold minor
      rw [Matrix.det_unique]
      rfl
    by_cases hp : P ω e <;> simp [f,Set.indicator,he,hp]
  have mp (e : E) : MeasurableSet {ω | P ω e} := env.property _ (hP e)
  have m₁ : Measurable (fun ω => if P ω e ∧ m ω e=true then 1 else (0:ℝ)) :=
    Measurable.ite ((mp e).inter (hm e (measurableSet_singleton true))) measurable_const measurable_const
  have m₂ : Measurable (fun ω => if P ω e then K ω e e else (0:ℝ)) :=
    Measurable.ite (mp e) (hK e) measurable_const
  simp_rw [e₁,e₂] at eq
  let A ω : ℝ := if P ω e ∧ m ω e=true then 1 else 0
  let B ω : ℝ := if P ω e then K ω e e else 0
  have ha (ω : Ω) : 0≤A ω ∧ |A ω|≤1 := by unfold A; split_ifs <;> norm_num
  have hb (ω : Ω) : 0≤B ω ∧ |B ω|≤1 := by
    unfold B
    split_ifs
    · rw [abs_of_nonneg (hKn ω e)]
      exact ⟨hKn ω e,hKb ω e⟩
    · norm_num
  have hI (u : Ω→ℝ) (hu : Measurable u) (hU : ∀ ω,|u ω|≤1) : Integrable u μ :=
    (integrable_const (1:ℝ)).mono' hu.aestronglyMeasurable
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hU ω)
  have hh := congrArg ENNReal.ofReal eq
  change ENNReal.ofReal (∫ ω,A ω ∂μ) = ENNReal.ofReal (∫ ω,B ω ∂μ) at hh
  rw [ofReal_integral_eq_lintegral_ofReal (hI A m₁ (fun ω => (ha ω).2))
      (Eventually.of_forall fun ω => (ha ω).1),
    ofReal_integral_eq_lintegral_ofReal (hI B m₂ (fun ω => (hb ω).2))
      (Eventually.of_forall fun ω => (hb ω).1)] at hh
  simpa only [A,B,apply_ite ENNReal.ofReal,ENNReal.ofReal_one,ENNReal.ofReal_zero] using hh
end MakWindow
