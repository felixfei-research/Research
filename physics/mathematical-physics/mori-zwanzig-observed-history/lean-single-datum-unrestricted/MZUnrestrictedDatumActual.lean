import MZUnrestrictedDatumL2Criterion

open Set Filter MeasureTheory MZResidue
open scoped Topology BoundedContinuousFunction ENNReal
noncomputable section
namespace MZFeedbackUnrestricted
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "F2" => HorizonL2 E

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
theorem actual_closed_observation_single_datum_criterion
    (K : Submodule ℂ H) [CompleteSpace K] [K.HasOrthogonalProjection]
    (L : H →ₗ.[ℂ] H)
    (hPL : (datumObservedOperator L (J K)).IsClosable)
    (U : ℝ→H→L[ℂ] H) (hU : MZRawDyson.SemigroupOnPositive U)
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖) (hgen : MZRawDyson.GeneratedBy L U)
    (T : ℝ) (hT : 0<T) (g : K) :
    ∃ A : ClosedFeedbackFamily U (J K) T (g:H),
     let D := ∃ h : ℝ→(Kᗮ : Type _), Nonempty (DatumDysonMotion L (J K) U T (g:H) h)
     let R := ∃ (a : Friction) (h : ℝ→(Kᗮ : Type _)) (hh : LocallyIntegrable h volume),
        horizonPrimitive T (A.r a)=A.R a (datumPrimitiveL2 T h hh)
     let S := ∃ (h : ℝ→(Kᗮ : Type _)) (hh : LocallyIntegrable h volume),
        Tendsto (fun x : ℝ=>((datumFriction x).1:ℂ) • horizonPrimitive T (A.r (datumFriction x))) atTop
          (𝓝 (datumPrimitiveL2 T h hh))
     (D ↔ R) ∧ (R ↔ S) ∧
     (∀ (a : ℕ→Friction), Tendsto (fun n=>(a n).1) atTop atTop →
        (∃ C : ℝ, ∀ n, ‖((a n).1:ℂ) • horizonPrimitive T (A.r (a n))‖≤C) →
        ∃ k : HorizonL2 (Kᗮ : Type _) T, ∀ b : Friction, horizonPrimitive T (A.r b)=A.R b k ∧
          Tendsto (fun x : ℝ=>((datumFriction x).1:ℂ) • horizonPrimitive T (A.r (datumFriction x))) atTop (𝓝 k)) ∧
     ((∃ f : HorizonL2 (Kᗮ : Type _) T, Nonempty (DatumDysonMotion L (J K) U T (g:H) (extendHorizon T f))) ↔
        (∃ a : ℕ→Friction, Tendsto (fun n => (a n).1) atTop atTop ∧
          ∃ C : ℝ, ∀ n, ‖((a n).1:ℂ) • A.r (a n)‖≤C)) ∧
     (∀ f : HorizonL2 (Kᗮ : Type _) T, Nonempty (DatumDysonMotion L (J K) U T (g:H) (extendHorizon T f)) →
       Tendsto (fun x : ℝ=>((datumFriction x).1:ℂ) • A.r (datumFriction x)) atTop (𝓝 f)) := by
  have hg := J_adj_on_K K g
  have hLd := actual_feedback_dissipative L U hgen hU hc
  have hL : L.IsClosed := by
    obtain ⟨V,hV⟩ := MZResidue.unrestricted_original_lift U L hU hgen hc 1 (by norm_num)
    have hs : Function.Surjective (MZYosida.shift L 1) := by
      intro k
      obtain ⟨v,hv,hLv⟩ := L.mem_graph_iff.mp (hV k)
      refine ⟨v,?_⟩
      rw [MZYosida.shift_apply,hv,hLv]
      change (1:ℂ) • V k-((1:ℂ) • V k-k)=k
      exact sub_sub_cancel _ _
    exact MZYosida.graph_closed_of_range L hLd (by norm_num) hs
  obtain ⟨A⟩ := closedFeedbackFamily_nonempty K L U hgen hU hc T g
  refine ⟨A,?_,?_,?_,
    datumDyson_L2_iff_bounded L (J K) hL hPL U hU hc hgen T hT (g:H) hg A,
    datumDyson_L2_actual_strong L (J K) hL hPL U hU hc hgen T hT (g:H) hg A⟩
  · constructor
    · rintro ⟨h,⟨M⟩⟩
      let h' := (Ioc 0 T).indicator h
      have hi : Integrable h' volume := (integrable_indicator_iff measurableSet_Ioc).mpr M.integrable_h
      let a : Friction := ⟨1,by norm_num⟩
      have h'ae : h'=ᵐ[HorizonMeasure T] h := indicator_ae_eq_restrict measurableSet_Ioc
      refine ⟨a,h',hi.locallyIntegrable,?_⟩
      exact (datumDyson_iff_range L (J K) hL hPL U hU hc hgen T hT (g:H) hg h' hi.locallyIntegrable A a).mp
        ⟨M.ae_replace h'ae⟩
    · rintro ⟨a,h,hh,ha⟩
      exact ⟨h,(datumDyson_iff_range L (J K) hL hPL U hU hc hgen T hT (g:H) hg h hh A a).mpr ha⟩
  · constructor
    · rintro ⟨a,h,hh,ha⟩
      exact ⟨h,hh,(datumDyson_iff_strong_and_range L (J K) hL hPL U hU hc hgen T hT (g:H) hg h hh A a).2.mp ha⟩
    · rintro ⟨h,hh,hl⟩
      let a : Friction := ⟨1,by norm_num⟩
      exact ⟨a,h,hh,(datumDyson_iff_strong_and_range L (J K) hL hPL U hU hc hgen T hT (g:H) hg h hh A a).2.mpr hl⟩
  · rintro a ha ⟨C,hC⟩
    let b₀ : Friction := ⟨1,by norm_num⟩
    have he := closedFeedbackFamily.primitive_initial_resolvent_identity
      hT hgen hLd hU.1 hc hU.2.2 hU.2.1 A
    obtain ⟨k,hk⟩ := closedFeedbackFamily.readout_range_of_bounded A _ he ha C hC b₀
    exact ⟨k,fun b=> ⟨
      closedFeedbackFamily.readout_range_propagates hT hgen hLd hc hU.2.1 A _ he b₀ b k hk,
      (closedFeedbackFamily.readout_range_iff_strong hT hgen hLd hU.1 hc hU.2.2 hU.2.1 A _ he b₀ k).mp hk⟩⟩

#print axioms actual_closed_observation_single_datum_criterion
end MZFeedbackUnrestricted
