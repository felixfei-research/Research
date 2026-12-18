import MZSingleDatumPrimitiveLimit
import Mathlib.MeasureTheory.Function.L2Space

open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace MZResidue
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I
local notation "F2" => HorizonL2 I

def primitiveEvaluation (T t : ℝ) : F2 T →L[ℂ] E :=
  (weightedPrimitiveCLM 0 t (by norm_num)).comp (extendHorizonCLM T)

theorem primitiveEvaluation_apply (T t : ℝ) (ht : 0≤t) (v : F2 T) :
    primitiveEvaluation T t v = primitive (extendHorizon T v) t :=
  feedback_prime_CLM_zero t ht (extendHorizon T v)

theorem dense_primitive_tests (T : ℝ) (hT : 0<T) :
    Dense ((Submodule.span ℂ (Set.range
      (fun x : (Icc (0:ℝ) T) × E => (primitiveEvaluation T x.1.val).adjoint x.2))) : Set (F2 T)) := by
  let W : Submodule ℂ (F2 T) := Submodule.span ℂ (Set.range
    (fun x : (Icc (0:ℝ) T) × E => (primitiveEvaluation T x.1.val).adjoint x.2))
  have hbot : W.topologicalClosureᗮ = ⊥ := by
    refine le_antisymm ?_ bot_le
    intro v hv
    have hV (t) (ht : t∈Icc 0 T) : primitive (extendHorizon T v) t=0 := by
      let P : F2 T →L[ℂ] E := primitiveEvaluation T t
      have hmem : P.adjoint (P v)∈W := Submodule.subset_span ⟨(⟨t,ht⟩,P v),rfl⟩
      have hz := Submodule.inner_right_of_mem_orthogonal (𝕜:=ℂ)
        (W.le_topologicalClosure hmem) hv
      rw [ContinuousLinearMap.adjoint_inner_left, inner_self_eq_zero] at hz
      exact (primitiveEvaluation_apply T t ht.1 v).symm.trans hz
    have hf := feedback_primitive_zero_ae_finite _ (feedback_lp_locally_integrable _) T hT hV
    have hlocal := (extendHorizon_ae_local T v).symm.trans hf
    change v = 0
    exact Lp.ext (hlocal.trans (Lp.coeFn_zero E 2 (HorizonMeasure T)).symm)
  have htop := Submodule.orthogonal_eq_bot_iff.mp hbot
  intro v
  have hv : v∈W.topologicalClosure := by rw [htop]; trivial
  exact hv

theorem finiteFeedbackFamily.tendsto_scaled_resolvent
    {U : ℝ → H →L[ℂ] H} {J : E →ₗᵢ[ℂ] H} {T : ℝ} (hT : 0<T)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) {g : H}
    (A : FiniteFeedbackFamily U J T g) (f : F2 T)
    {α : Type*} {l : Filter α} {a : α → Friction}
    (ha : Tendsto (fun n => (a n).1) l atTop) :
    Tendsto (fun n => ((a n).1:ℂ) • A.R (a n) f) l (𝓝 f) := by
  let u := fun n => ((a n).1:ℂ) • A.R (a n) f
  have hub : ∀ n, ‖u n‖≤‖f‖ := by
    intro n
    have hρ : 0 < (a n).1 := (a n).2
    change ‖((a n).1:ℂ) • A.R (a n) f‖≤_
    rw [norm_smul, Complex.norm_real,Real.norm_eq_abs,abs_of_pos hρ]
    exact (mul_le_mul_of_nonneg_left (A.boundR _ _) hρ.le).trans_eq (by field_simp)
  let W : Submodule ℂ (F2 T) := Submodule.span ℂ (Set.range
    (fun x : (Icc (0:ℝ) T) × E => (primitiveEvaluation T x.1.val).adjoint x.2))
  have hweak (w : F2 T) (hw : w∈W) : Tendsto (fun n => inner ℂ (u n-f) w) l (𝓝 0) := by
    induction hw using Submodule.span_induction with
    | mem _ hm =>
      obtain ⟨⟨t,e⟩,rfl⟩ := hm
      let P : F2 T →L[ℂ] E := primitiveEvaluation T t.val
      have hpp : Tendsto (fun n => P (u n)) l (𝓝 (P f)) := by
        have ht := finiteFeedbackFamily.primitive_tendsto hU hc hu h0 A f t.property ha
        have he : ∀ n, P (u n)=((a n).1:ℂ) • primitive (extendHorizon T (A.R (a n) f)) t := by
          intro n
          rw [show u n = ((a n).1:ℂ) • A.R (a n) f from rfl,map_smul]
          congr 1
          exact primitiveEvaluation_apply T t t.property.1 _
        simpa only [he,P,primitiveEvaluation_apply T _ t.property.1] using ht
      have hpp' : Tendsto (fun n => P (u n-f)) l (𝓝 0) := by
        simpa only [map_sub,sub_self] using hpp.sub (tendsto_const_nhds (x:=P f))
      have hi : Continuous (fun z : E => inner ℂ z e) :=
        continuous_id.inner continuous_const
      simpa only [Function.comp_def,inner_zero_left,ContinuousLinearMap.adjoint_inner_right,P] using
        (hi.tendsto (0:E)).comp hpp'
    | zero => simpa only [inner_zero_right] using (tendsto_const_nhds (x:=(0:ℂ)))
    | add _ _ _ _ hp hq => simpa only [inner_add_right,zero_add] using hp.add hq
    | smul c _ _ h => simpa only [inner_smul_right,mul_zero] using h.const_mul c
  have hwf : Tendsto (fun n => inner ℂ (u n-f) f) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let C : ℝ := 2*‖f‖+1
    have hC : 0<C := by dsimp [C]; positivity
    obtain ⟨w,hw,hd⟩ := Metric.mem_closure_iff.mp (dense_primitive_tests T hT f)
      (ε/(2*C)) (div_pos hε (by positivity))
    rw [dist_eq_norm] at hd
    filter_upwards [Metric.tendsto_nhds.mp (hweak w hw) (ε/2) (by positivity)] with n hn
    rw [dist_zero_right] at hn ⊢
    have hb : ‖u n-f‖ ≤ C := by
      have hb₁ := (norm_sub_le (u n) f).trans (add_le_add_right (hub n) ‖f‖)
      dsimp [C]; linarith
    have hdiff : ‖inner ℂ (u n-f) (f-w)‖ < ε/2 :=
      calc
        _ ≤ C*‖f-w‖ := (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
        _ < C*(ε/(2*C)) := mul_lt_mul_of_pos_left hd hC
        _ = _ := by field_simp
    have hadd : inner ℂ (u n-f) f =
        inner ℂ (u n-f) (f-w)+inner ℂ (u n-f) w := by rw [← inner_add_right, sub_add_cancel]
    rw [hadd]
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hre : Tendsto (fun n => (inner ℂ (u n-f) f).re) l (𝓝 0) := by
    simpa using (Complex.continuous_re.tendsto (0:ℂ)).comp hwf
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hm : -(ε^2)/2 < 0 := by nlinarith
  filter_upwards [hre.eventually (lt_mem_nhds hm)] with n hn
  rw [dist_eq_norm]
  have eq := @norm_sub_sq ℂ _ _ _ _ (u n) f
  rw [inner_sub_left,inner_self_eq_norm_sq_to_K] at hn
  change ‖u n-f‖ < ε
  have hb := pow_le_pow_left₀ (norm_nonneg _) (hub n) 2
  by_contra! hh
  have hsq := pow_le_pow_left₀ hε.le hh 2
  have hRealPow : ((‖f‖:ℂ)^2).re=‖f‖^2 := by
    simp [pow_two,Complex.mul_re]
  change -(ε^2)/2 < ((inner ℂ (u n) f)-((‖f‖:ℂ)^2)).re at hn
  rw [Complex.sub_re,hRealPow] at hn
  change ‖u n-f‖^2 = ‖u n‖^2-2*(inner ℂ (u n) f).re+‖f‖^2 at eq
  nlinarith

#print axioms dense_primitive_tests
#print axioms finiteFeedbackFamily.tendsto_scaled_resolvent
end MZResidue
