import SpanRankInverse
import SpanDiagonal
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace SpanRanking

noncomputable def scaleTag : Option (Bool×ℕ)→ℝ
  | none => 1
  | some (true,k) => 1+stepFrac k
  | some (false,k) => 1-stepFrac k

theorem scaleTag_pos (t : Option (Bool×ℕ)) : 0<scaleTag t := by
  rcases t with _|⟨b,k⟩
  · norm_num [scaleTag]
  cases b
  · exact sub_pos.mpr (stepFrac_lt_one k)
  · exact add_pos (by norm_num) (stepFrac_pos k)

noncomputable def positiveRat (x : ℚ) : ℝ := if 0<x then (x:ℝ) else 1

theorem positiveRat_pos (x : ℚ) : 0<positiveRat x := by
  unfold positiveRat
  split
  · exact_mod_cast ‹0<x›
  · norm_num

theorem threshold_tends {x : ℝ} (hx : 0<x) :
    Tendsto (threshold x) atTop (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,Eventually.of_forall (threshold_pos hx)⟩
  have h : Tendsto rankScale atTop atTop := tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have h₂ : Tendsto (fun n=>rankScale n^2) atTop atTop := by simpa [pow_two] using h.atTop_mul_atTop₀ h
  exact h₂.const_div_atTop x

theorem threshold_tag_tends {x : ℝ} (hx : 0<x) (tag : Option (Bool×ℕ)) :
    Tendsto (fun n=>scaleTag tag*threshold x n) atTop (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,Eventually.of_forall (fun n=>mul_pos (scaleTag_pos tag) (threshold_pos hx n))⟩
  have h := (threshold_tends hx).mono_right nhdsWithin_le_nhds
  simpa only [mul_zero] using h.const_mul (scaleTag tag)

/-- Joint extraction from the actual two truncated-length statistics in Brownian
span Part III. No independence between positive and complementary components. -/
theorem joint_rank_extraction {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (classes : Bool→Ω→RankedLengths) (L : Ω→ℝ) (κ : Bool→ℝ)
    (hκ : ∀ b,0<κ b) (hL : ∀ᵐ ω ∂μ,0<L ω)
    (hMass : ∀ b,TendstoInMeasure μ
      (fun t ω=>truncatedMass (classes b ω) t/Real.sqrt t) (𝓝[>] 0) (fun ω=>κ b*L ω))
    (f : ℕ→ℕ) (hf : StrictMono f) :
    ∃ s : ℕ→ℕ, StrictMono s ∧
      ∀ᵐ ω ∂μ,∀ b,Tendsto (fun n=>(rankScale (f (s n)))^2*(classes b ω).value (f (s n)))
        atTop (𝓝 ((κ b*L ω/2)^2)) := by
  let t (q : ℚ) (tag : Option (Bool×ℕ)) n := scaleTag tag*threshold (positiveRat q) (f n)
  let Y (i : Bool×ℚ×Option (Bool×ℕ)) (n : ℕ) (ω : Ω) :=
    truncatedMass (classes i.1 ω) (t i.2.1 i.2.2 n)/Real.sqrt (t i.2.1 i.2.2 n)
  let Z (i : Bool×ℚ×Option (Bool×ℕ)) (ω : Ω) := κ i.1*L ω
  have hsY i : TendstoInMeasure μ (Y i) atTop (Z i) :=
    (hMass i.1).comp ((threshold_tag_tends (positiveRat_pos i.2.1) i.2.2).comp hf.tendsto_atTop)
  obtain ⟨s,hs,hAll⟩ := all_subseq_ae_encodable μ hsY
  refine ⟨s,hs,?_⟩
  filter_upwards [hAll,hL] with ω hω hωL
  intro b
  apply inverse_ranks_path (classes b ω) (fun n=>f (s n)) (mul_pos (hκ _) hωL)
  intro x hx
  have hx' : (0:ℝ)<(x:ℝ) := by exact_mod_cast hx
  let τ := fun n=>threshold (x:ℝ) (f (s n))
  refine trunc_to_count_path (classes b ω) τ (κ b*L ω)
    (fun _=>threshold_pos hx' _) ?_ ?_ ?_
  · simpa [Y,Z,t,scaleTag,positiveRat,hx,τ] using hω (b,x,none)
  · intro k
    simpa [Y,Z,t,scaleTag,positiveRat,hx,τ] using hω (b,x,some (true,k))
  · intro k
    simpa [Y,Z,t,scaleTag,positiveRat,hx,τ] using hω (b,x,some (false,k))

theorem brownian_span_both_ranked_laws {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (outside inside : Ω→RankedLengths) (L : Ω→ℝ) (κplus κminus : ℝ)
    (hκp : 0<κplus) (hκm : 0<κminus) (hL : ∀ᵐ ω ∂μ,0<L ω)
    (hmP : TendstoInMeasure μ (fun t ω=>truncatedMass (outside ω) t/Real.sqrt t)
      (𝓝[>] 0) (fun ω=>κplus*L ω))
    (hmM : TendstoInMeasure μ (fun t ω=>truncatedMass (inside ω) t/Real.sqrt t)
      (𝓝[>] 0) (fun ω=>κminus*L ω))
    (ho : ∀ n,AEStronglyMeasurable (fun ω=>(outside ω).value n) μ)
    (hi : ∀ n,AEStronglyMeasurable (fun ω=>(inside ω).value n) μ) :
    TendstoInMeasure μ (fun n ω=>(rankScale n)^2*(outside ω).value n) atTop
      (fun ω=>(κplus*L ω/2)^2) ∧
    TendstoInMeasure μ (fun n ω=>(rankScale n)^2*(inside ω).value n) atTop
      (fun ω=>(κminus*L ω/2)^2) ∧
    TendstoInMeasure μ (fun n ω=>(outside ω).value n/(inside ω).value n) atTop
      (fun _=>(κplus/κminus)^2) := by
  let classes (b : Bool) := if b then outside else inside
  let κ (b : Bool) := if b then κplus else κminus
  have hk (b) : 0<κ b := by cases b <;> assumption
  have hm (b) : TendstoInMeasure μ
      (fun t ω=>truncatedMass (classes b ω) t/Real.sqrt t) (𝓝[>] 0) (fun ω=>κ b*L ω) := by
    cases b <;> assumption
  have ex f hf := joint_rank_extraction μ classes L κ hk hL hm f hf
  refine ⟨?_,?_,?_⟩
  · refine (exists_seq_tendstoInMeasure_atTop_iff (fun n=>(ho n).const_mul _)).2 ?_
    intro f hf
    obtain ⟨s,hs,h⟩ := ex f hf
    exact ⟨s,hs,h.mono (fun _ hω=>hω true)⟩
  · refine (exists_seq_tendstoInMeasure_atTop_iff (fun n=>(hi n).const_mul _)).2 ?_
    intro f hf
    obtain ⟨s,hs,h⟩ := ex f hf
    exact ⟨s,hs,h.mono (fun _ hω=>hω false)⟩
  · refine (exists_seq_tendstoInMeasure_atTop_iff (fun n=>((ho n).aemeasurable.div (hi n).aemeasurable).aestronglyMeasurable)).2 ?_
    intro f hf
    obtain ⟨s,hs,h⟩ := ex f hf
    refine ⟨s,hs,?_⟩
    filter_upwards [h,hL] with ω hω hωL
    have A : Tendsto (fun n=>(rankScale (f (s n)))^2*(outside ω).value (f (s n))) atTop
      (𝓝 ((κplus*L ω/2)^2)) := hω true
    have B : Tendsto (fun n=>(rankScale (f (s n)))^2*(inside ω).value (f (s n))) atTop
      (𝓝 ((κminus*L ω/2)^2)) := hω false
    have hh := A.div B (by positivity)
    have hEq : (κplus*L ω/2)^2/(κminus*L ω/2)^2=(κplus/κminus)^2 := by
      field_simp [hωL.ne',hκm.ne']
    rw [hEq] at hh
    refine hh.congr' (Eventually.of_forall (fun n=>?_))
    change ((rankScale (f (s n)))^2*(outside ω).value (f (s n)))/
      ((rankScale (f (s n)))^2*(inside ω).value (f (s n))) =
      (outside ω).value (f (s n))/(inside ω).value (f (s n))
    have hR := (rankScale_pos (f (s n))).ne'
    by_cases hZ : (inside ω).value (f (s n))=0
    · simp [hZ]
    · field_simp [hR,hZ]
end SpanRanking
