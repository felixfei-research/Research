import MZSingleDatumL2Criterion

open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction ENNReal
noncomputable section
namespace MZResidue
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I
local notation "F2" => HorizonL2 I

def DatumDysonMotion.ae_replace
    {L : H →ₗ.[ℂ] H} {J : E →ₗᵢ[ℂ] H} {U : ℝ→H→L[ℂ] H}
    {T : ℝ} {g : H} {h h' : ℝ→E}
    (M : DatumDysonMotion L J U T g h) (he : h'=ᵐ[HorizonMeasure T] h) :
    DatumDysonMotion L J U T g h' := by
  refine ⟨M.w,M.continuous_w,M.integrable_h.congr he.symm,?_,?_⟩
  · filter_upwards [he,M.graph_output] with t ht hg
    rwa [ht]
  · intro t ht
    rw [M.equation t ht]
    congr 1
    unfold MZRawDyson.forcingU
    rw [intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1]
    apply integral_congr_ae
    filter_upwards [he.filter_mono (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl))]
      with s hs
    rw [hs]

set_option maxHeartbeats 1500000 in
theorem actual_finite_observation_single_datum_criterion
    (L : H →ₗ.[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hL : L.IsClosed) (hPL : (datumObservedOperator L J).IsClosable)
    (U : ℝ→H→L[ℂ] H) (hU : MZRawDyson.SemigroupOnPositive U)
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖) (hgen : MZRawDyson.GeneratedBy L U)
    (T : ℝ) (hT : 0<T) (g : H) (hg : J.toContinuousLinearMap.adjoint g=0) :
    ∃ A : FiniteFeedbackFamily U J T g,
     let D := ∃ h : ℝ→E, Nonempty (DatumDysonMotion L J U T g h)
     let R := ∃ (a : Friction) (h : ℝ→E) (hh : LocallyIntegrable h volume),
        horizonPrimitive T (A.r a)=A.R a (datumPrimitiveL2 T h hh)
     let S := ∃ (h : ℝ→E) (hh : LocallyIntegrable h volume),
        Tendsto (fun x : ℝ=>((datumFriction x).1:ℂ) • horizonPrimitive T (A.r (datumFriction x))) atTop
          (𝓝 (datumPrimitiveL2 T h hh))
     (D ↔ R) ∧ (R ↔ S) ∧
     (∀ (a : ℕ→Friction), Tendsto (fun n=>(a n).1) atTop atTop →
        (∃ C : ℝ, ∀ n, ‖((a n).1:ℂ) • horizonPrimitive T (A.r (a n))‖≤C) →
        ∃ k : F2 T, ∀ b : Friction, horizonPrimitive T (A.r b)=A.R b k ∧
          Tendsto (fun x : ℝ=>((datumFriction x).1:ℂ) • horizonPrimitive T (A.r (datumFriction x))) atTop (𝓝 k)) ∧
     ((∃ f : F2 T, Nonempty (DatumDysonMotion L J U T g (extendHorizon T f))) ↔
        (∃ a : ℕ→Friction, Tendsto (fun n => (a n).1) atTop atTop ∧
          ∃ C : ℝ, ∀ n, ‖((a n).1:ℂ) • A.r (a n)‖≤C)) ∧
     (∀ f : F2 T, Nonempty (DatumDysonMotion L J U T g (extendHorizon T f)) →
       Tendsto (fun x : ℝ=>((datumFriction x).1:ℂ) • A.r (datumFriction x)) atTop (𝓝 f)) := by
  obtain ⟨A⟩ := finiteFeedbackFamily_nonempty U J hU.1 hc hU.2.2 hU.2.1 T g hg
  refine ⟨A,?_,?_,?_,
    datumDyson_L2_iff_bounded L J hL hPL U hU hc hgen T hT g hg A,
    datumDyson_L2_actual_strong L J hL hPL U hU hc hgen T hT g hg A⟩
  · constructor
    · rintro ⟨h,⟨M⟩⟩
      let h' := (Ioc 0 T).indicator h
      have hi : Integrable h' volume := (integrable_indicator_iff measurableSet_Ioc).mpr M.integrable_h
      let a : Friction := ⟨1,by norm_num⟩
      have h'ae : h'=ᵐ[HorizonMeasure T] h := indicator_ae_eq_restrict measurableSet_Ioc
      refine ⟨a,h',hi.locallyIntegrable,?_⟩
      exact (datumDyson_iff_range L J hL hPL U hU hc hgen T hT g hg h' hi.locallyIntegrable A a).mp
        ⟨M.ae_replace h'ae⟩
    · rintro ⟨a,h,hh,ha⟩
      exact ⟨h,(datumDyson_iff_range L J hL hPL U hU hc hgen T hT g hg h hh A a).mpr ha⟩
  · constructor
    · rintro ⟨a,h,hh,ha⟩
      exact ⟨h,hh,(datumDyson_iff_strong_and_range L J hL hPL U hU hc hgen T hT g hg h hh A a).2.mp ha⟩
    · rintro ⟨h,hh,hl⟩
      let a : Friction := ⟨1,by norm_num⟩
      exact ⟨a,h,hh,(datumDyson_iff_strong_and_range L J hL hPL U hU hc hgen T hT g hg h hh A a).2.mpr hl⟩
  · rintro a ha ⟨C,hC⟩
    let b₀ : Friction := ⟨1,by norm_num⟩
    have he := finiteFeedbackFamily.primitive_initial_resolvent_identity
      hT hU.1 hc hU.2.2 hU.2.1 A
    obtain ⟨k,hk⟩ := finiteFeedbackFamily.readout_range_of_bounded A _ he ha C hC b₀
    exact ⟨k,fun b=> ⟨
      finiteFeedbackFamily.readout_range_propagates hT hc hU.2.1 A _ he b₀ b k hk,
      (finiteFeedbackFamily.readout_range_iff_strong hT hU.1 hc hU.2.2 hU.2.1 A _ he b₀ k).mp hk⟩⟩

#print axioms actual_finite_observation_single_datum_criterion
end MZResidue
