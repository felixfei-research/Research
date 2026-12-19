import MZUnrestrictedDatumFinal

open Set Filter MeasureTheory MZResidue
open scoped Topology BoundedContinuousFunction ENNReal
noncomputable section
namespace MZFeedbackUnrestricted
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "F2" => HorizonL2 E

theorem datumPrimitiveL2_eq_horizonPrimitive (T : ℝ) (f : F2 T) :
    datumPrimitiveL2 T (extendHorizon T f) (lp_locally_integrable _) =
      horizonPrimitive T f := by
  apply Lp.ext
  exact (datumPrimitiveL2_ae T _ _).trans (horizonPrimitive_ae T f).symm

theorem datumDyson_iff_unprimitive_range
    (L : H →ₗ.[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hL : L.IsClosed) (hPL : (datumObservedOperator L J).IsClosable)
    (U : ℝ→H→L[ℂ] H) (hU : MZRawDyson.SemigroupOnPositive U)
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖) (hgen : MZRawDyson.GeneratedBy L U)
    (T : ℝ) (hT : 0<T) (g : H) (hg : J.toContinuousLinearMap.adjoint g=0)
    (f : F2 T) (A : ClosedFeedbackFamily U J T g) (a : Friction) :
    Nonempty (DatumDysonMotion L J U T g (extendHorizon T f)) ↔ A.r a=A.R a f := by
  have hLd := actual_feedback_dissipative L U hgen hU hc
  rw [datumDyson_iff_range L J hL hPL U hU hc hgen T hT g hg _ (lp_locally_integrable _) A a,
    datumPrimitiveL2_eq_horizonPrimitive,
    ← closedFeedbackFamily.primitive_commutes hT hgen hLd hU.1 hc hU.2.2 hU.2.1 A a f]
  exact (datumPrimitive_injective T hT).eq_iff

theorem datumDyson_L2_iff_bounded
    (L : H →ₗ.[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hL : L.IsClosed) (hPL : (datumObservedOperator L J).IsClosable)
    (U : ℝ→H→L[ℂ] H) (hU : MZRawDyson.SemigroupOnPositive U)
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖) (hgen : MZRawDyson.GeneratedBy L U)
    (T : ℝ) (hT : 0<T) (g : H) (hg : J.toContinuousLinearMap.adjoint g=0)
    (A : ClosedFeedbackFamily U J T g) :
    (∃ f : F2 T, Nonempty (DatumDysonMotion L J U T g (extendHorizon T f))) ↔
      (∃ a : ℕ→Friction, Tendsto (fun n => (a n).1) atTop atTop ∧
        ∃ C : ℝ, ∀ n, ‖((a n).1:ℂ) • A.r (a n)‖≤C) := by
  let b : Friction := ⟨1,by norm_num⟩
  have hLd := actual_feedback_dissipative L U hgen hU hc
  constructor
  · rintro ⟨f,hf⟩
    have hfb := (datumDyson_iff_unprimitive_range L J hL hPL U hU hc hgen T hT g hg f A b).mp hf
    have hAll (a : Friction) := closedFeedbackFamily.readout_range_propagates hT hgen hLd hc hU.2.1
      A A.r (closedFeedbackFamily.initial_resolvent_identity hT hgen hLd A) b a f hfb
    let a (n : ℕ) : Friction := ⟨(n:ℝ)+1,by positivity⟩
    refine ⟨a,?_,‖f‖,fun n=>?_⟩
    · exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    · have hp : 0<(a n).1 := (a n).2
      rw [hAll,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
      exact (mul_le_mul_of_nonneg_left (A.boundR _ _) hp.le).trans_eq (by field_simp)
  · rintro ⟨a,ha,C,hC⟩
    obtain ⟨f,hf⟩ := closedFeedbackFamily.readout_range_of_bounded A A.r
      (closedFeedbackFamily.initial_resolvent_identity hT hgen hLd A) ha C hC b
    exact ⟨f,(datumDyson_iff_unprimitive_range L J hL hPL U hU hc hgen T hT g hg f A b).mpr hf⟩

theorem datumDyson_L2_actual_strong
    (L : H →ₗ.[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hL : L.IsClosed) (hPL : (datumObservedOperator L J).IsClosable)
    (U : ℝ→H→L[ℂ] H) (hU : MZRawDyson.SemigroupOnPositive U)
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖) (hgen : MZRawDyson.GeneratedBy L U)
    (T : ℝ) (hT : 0<T) (g : H) (hg : J.toContinuousLinearMap.adjoint g=0)
    (A : ClosedFeedbackFamily U J T g) (f : F2 T)
    (hf : Nonempty (DatumDysonMotion L J U T g (extendHorizon T f))) :
    Tendsto (fun x : ℝ=>((datumFriction x).1:ℂ) • A.r (datumFriction x)) atTop (𝓝 f) := by
  let b : Friction := ⟨1,by norm_num⟩
  have hLd := actual_feedback_dissipative L U hgen hU hc
  exact (closedFeedbackFamily.readout_range_iff_strong hT hgen hLd hU.1 hc hU.2.2 hU.2.1 A _
    (closedFeedbackFamily.initial_resolvent_identity hT hgen hLd A) b f).mp
      ((datumDyson_iff_unprimitive_range L J hL hPL U hU hc hgen T hT g hg f A b).mp hf)

#print axioms datumDyson_L2_iff_bounded
#print axioms datumDyson_L2_actual_strong
end MZFeedbackUnrestricted
