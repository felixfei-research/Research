import MZSingleDatumFinal

open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction ENNReal
noncomputable section
namespace MZResidue
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I
local notation "F2" => HorizonL2 I

theorem datumPrimitiveL2_eq_horizonPrimitive (T : ℝ) (f : F2 T) :
    datumPrimitiveL2 T (extendHorizon T f) (feedback_lp_locally_integrable _) =
      horizonPrimitive T f := by
  apply Lp.ext
  exact (datumPrimitiveL2_ae T _ _).trans (horizonPrimitive_ae T f).symm

theorem datumDyson_iff_unprimitive_range
    (L : H →ₗ.[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hL : L.IsClosed) (hPL : (datumObservedOperator L J).IsClosable)
    (U : ℝ→H→L[ℂ] H) (hU : MZRawDyson.SemigroupOnPositive U)
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖) (hgen : MZRawDyson.GeneratedBy L U)
    (T : ℝ) (hT : 0<T) (g : H) (hg : J.toContinuousLinearMap.adjoint g=0)
    (f : F2 T) (A : FiniteFeedbackFamily U J T g) (a : Friction) :
    Nonempty (DatumDysonMotion L J U T g (extendHorizon T f)) ↔ A.r a=A.R a f := by
  rw [datumDyson_iff_range L J hL hPL U hU hc hgen T hT g hg _ (feedback_lp_locally_integrable _) A a,
    datumPrimitiveL2_eq_horizonPrimitive,
    ← finiteFeedbackFamily.primitive_commutes hT hU.1 hc hU.2.2 hU.2.1 A a f]
  exact (datumPrimitive_injective T hT).eq_iff

theorem datumDyson_L2_iff_bounded
    (L : H →ₗ.[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hL : L.IsClosed) (hPL : (datumObservedOperator L J).IsClosable)
    (U : ℝ→H→L[ℂ] H) (hU : MZRawDyson.SemigroupOnPositive U)
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖) (hgen : MZRawDyson.GeneratedBy L U)
    (T : ℝ) (hT : 0<T) (g : H) (hg : J.toContinuousLinearMap.adjoint g=0)
    (A : FiniteFeedbackFamily U J T g) :
    (∃ f : F2 T, Nonempty (DatumDysonMotion L J U T g (extendHorizon T f))) ↔
      (∃ a : ℕ→Friction, Tendsto (fun n => (a n).1) atTop atTop ∧
        ∃ C : ℝ, ∀ n, ‖((a n).1:ℂ) • A.r (a n)‖≤C) := by
  let b : Friction := ⟨1,by norm_num⟩
  constructor
  · rintro ⟨f,hf⟩
    have hfb := (datumDyson_iff_unprimitive_range L J hL hPL U hU hc hgen T hT g hg f A b).mp hf
    have hAll (a : Friction) := finiteFeedbackFamily.readout_range_propagates hT hc hU.2.1
      A A.r (finiteFeedbackFamily.initial_resolvent_identity hT hc hU.2.1 A) b a f hfb
    let a (n : ℕ) : Friction := ⟨(n:ℝ)+1,by positivity⟩
    refine ⟨a,?_,‖f‖,fun n=>?_⟩
    · exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    · have hp : 0<(a n).1 := (a n).2
      rw [hAll,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
      exact (mul_le_mul_of_nonneg_left (A.boundR _ _) hp.le).trans_eq (by field_simp)
  · rintro ⟨a,ha,C,hC⟩
    obtain ⟨f,hf⟩ := finiteFeedbackFamily.readout_range_of_bounded A A.r
      (finiteFeedbackFamily.initial_resolvent_identity hT hc hU.2.1 A) ha C hC b
    exact ⟨f,(datumDyson_iff_unprimitive_range L J hL hPL U hU hc hgen T hT g hg f A b).mpr hf⟩

theorem datumDyson_L2_actual_strong
    (L : H →ₗ.[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hL : L.IsClosed) (hPL : (datumObservedOperator L J).IsClosable)
    (U : ℝ→H→L[ℂ] H) (hU : MZRawDyson.SemigroupOnPositive U)
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖) (hgen : MZRawDyson.GeneratedBy L U)
    (T : ℝ) (hT : 0<T) (g : H) (hg : J.toContinuousLinearMap.adjoint g=0)
    (A : FiniteFeedbackFamily U J T g) (f : F2 T)
    (hf : Nonempty (DatumDysonMotion L J U T g (extendHorizon T f))) :
    Tendsto (fun x : ℝ=>((datumFriction x).1:ℂ) • A.r (datumFriction x)) atTop (𝓝 f) := by
  let b : Friction := ⟨1,by norm_num⟩
  exact (finiteFeedbackFamily.readout_range_iff_strong hT hU.1 hc hU.2.2 hU.2.1 A _
    (finiteFeedbackFamily.initial_resolvent_identity hT hc hU.2.1 A) b f).mp
      ((datumDyson_iff_unprimitive_range L J hL hPL U hU hc hgen T hT g hg f A b).mp hf)

#print axioms datumDyson_L2_iff_bounded
#print axioms datumDyson_L2_actual_strong
end MZResidue
