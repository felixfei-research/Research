import SpanActualTransfer
import SpanLowerExponent
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace BrownianSpanGlobal
open BrownianSpan

theorem span_subtype_iff {W : ℝ → ℝ} {y : Lag} : y ∈ spanSet W ↔ (y:ℝ) ∈ spans W := by
  constructor
  · rintro ⟨s,hs,he⟩
    have hss : s ∈ Icc (0:ℝ) 1 := ⟨hs.1,by linarith [hs.2,y.2.1]⟩
    have htt : s+(y:ℝ) ∈ Icc (0:ℝ) 1 := ⟨by linarith [hs.1,y.2.1],by linarith [hs.2]⟩
    have hh : (s,s+(y:ℝ)) ∈ pairs W := by
      refine ⟨⟨⟨hss,htt⟩,?_⟩,?_⟩
      · change s≤s+(y:ℝ); linarith [y.2.1]
      · change W s = W (s+(y:ℝ))
        change W (s+(y:ℝ))-W s=0 at he
        linarith
    exact ⟨_,hh,by unfold lag; dsimp; ring⟩
  · rintro ⟨⟨s,t⟩,⟨⟨⟨hs,ht⟩,hst⟩,he⟩,hl⟩
    change t-s=(y:ℝ) at hl
    change W s=W t at he
    refine ⟨s,⟨hs.1,?_⟩,?_⟩
    · change s≤1-(y:ℝ)
      linarith [ht.2]
    · change W (s+(y:ℝ))-W s=0
      rw [show s+(y:ℝ)=t by linarith,he]
      ring

theorem real_boundary_in_ambient {W : ℝ → ℝ} (hW : Continuous W)
    {x : ℝ} (hx : x ∈ realLagBoundary W) : x ∈ frontier (spans W) := by
  rcases hx with ⟨z,hz,rfl⟩
  have hsClosed : IsClosed (spans W) := ((compact_pairs hW).image lag_cont).isClosed
  have he : spanSet W = (Subtype.val : Lag → ℝ) ⁻¹' spans W :=
    Set.ext fun _ => span_subtype_iff
  have hc : IsClosed (spanSet W) := he ▸ hsClosed.preimage continuous_subtype_val
  have hzs : z ∈ spanSet W := by simpa only [hc.closure_eq] using hz.1
  refine ⟨subset_closure (span_subtype_iff.mp hzs),?_⟩
  intro hi
  apply hz.2
  apply interior_maximal (t := Subtype.val ⁻¹' interior (spans W))
  · exact fun u hu => span_subtype_iff.mpr (interior_subset hu)
  · exact isOpen_interior.preimage continuous_subtype_val
  · exact hi

end BrownianSpanGlobal
