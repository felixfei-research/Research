import MZFeedbackCompleteExistence

open Set Filter MeasureTheory
open scoped Topology ENNReal BoundedContinuousFunction
noncomputable section
namespace MZFeedbackUnrestricted
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "L2" => Lp E 2 (volume : Measure ℝ)
local notation "BC" => ℝ →ᵇ H

theorem FeedbackRel.zero (L : H →ₗ.[ℂ] H) (J : E →ₗᵢ[ℂ] H) (ρ : ℝ) :
    FeedbackRel L J ρ 0 0 0 0 := by
  refine ⟨by simp,by simp,?_,?_⟩
  · filter_upwards [(Lp.coeFn_zero E 2 volume : ((0:L2):ℝ→E)=ᵐ[volume] 0)] with t ht _
    exact ht
  · intro t ht
    simpa using L.graph.zero_mem

theorem FeedbackRel.add {L : H →ₗ.[ℂ] H} {J : E →ₗᵢ[ℂ] H} {ρ : ℝ}
    {g g' : H} {f f' r r' : L2} {q q' : BC}
    (h : FeedbackRel L J ρ g f q r) (h' : FeedbackRel L J ρ g' f' q' r') :
    FeedbackRel L J ρ (g+g') (f+f') (q+q') (r+r') := by
  simpa only [zero_sub,sub_neg_eq_add] using h.sub ((FeedbackRel.zero L J ρ).sub h')

theorem FeedbackRel.smul {L : H →ₗ.[ℂ] H} {J : E →ₗᵢ[ℂ] H} {ρ : ℝ}
    {g : H} {f r : L2} {q : BC} (h : FeedbackRel L J ρ g f q r) (c : ℂ) :
    FeedbackRel L J ρ (c • g) (c • f) (c • q) (c • r) := by
  refine ⟨by simp [h.1],fun t=>by simp [h.2.1 t],?_,?_⟩
  · filter_upwards [Lp.coeFn_smul c r,h.2.2.1] with t he hh ht
    rw [he,Pi.smul_apply,hh ht,smul_zero]
  · intro t ht
    have hh := L.graph.smul_mem c (h.2.2.2 t ht)
    convert hh using 1
    apply Prod.ext
    · simp
    · simp only [BoundedContinuousFunction.smul_apply,map_smul]
      change _ = c • (q t-g+J ((ρ:ℂ) • l2Primitive t r-l2Primitive t f))
      have hJ : J ((c • ((ρ:ℂ) • l2Primitive t r))-c • l2Primitive t f) =
          c • J ((ρ:ℂ) • l2Primitive t r-l2Primitive t f) := by
        change J.toContinuousLinearMap _ = c • J.toContinuousLinearMap _
        rw [← J.toContinuousLinearMap.map_smul,smul_sub]
      rw [smul_add,smul_sub,smul_comm (ρ:ℂ) c ((l2Primitive t) r),hJ]

def CausalSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    Submodule ℂ (Lp E 2 (volume : Measure ℝ)) where
  carrier := {p | Causal p}
  zero_mem' := by
    filter_upwards [(Lp.coeFn_zero E 2 volume : ((0:Lp E 2 (volume : Measure ℝ)):ℝ→E)=ᵐ[volume] 0)] with t ht _
    exact ht
  add_mem' := by
    intro p q hp hq
    change Causal p at hp
    change Causal q at hq
    filter_upwards [Lp.coeFn_add p q,hp,hq] with t he hp hq ht
    rw [he,Pi.add_apply,hp ht,hq ht,add_zero]
  smul_mem' := by
    intro c p hp
    change Causal p at hp
    filter_upwards [Lp.coeFn_smul c p,hp] with t he hp ht
    rw [he,Pi.smul_apply,hp ht,smul_zero]

theorem FeedbackRel.unique_nonnegative {L : H →ₗ.[ℂ] H} {U : ℝ → H →L[ℂ] H}
    (hgen : MZRawDyson.GeneratedBy L U) (hU : MZRawDyson.SemigroupOnPositive U)
    (hc : ∀ t≥0,∀ x,‖U t x‖≤‖x‖) {J : E →ₗᵢ[ℂ] H} {ρ : ℝ} (hρ : 0<ρ)
    {g : H} {F r r' : L2} {q q' : BC}
    (h : FeedbackRel L J ρ g F q r) (h' : FeedbackRel L J ρ g F q' r') :
    (∀ t≥0,q t=q' t) ∧ r=r' := by
  have he := h.sub h'
  rw [sub_self,sub_self] at he
  obtain ⟨hq,hr⟩ := he.zero_initial_bounds hgen hU hc hρ
  refine ⟨fun t ht => ?_,sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _)))⟩
  · have h := hq t ht
    simp only [norm_zero,zero_div,BoundedContinuousFunction.sub_apply] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
  · simpa using hr

theorem feedback_forced_operators {L : H →ₗ.[ℂ] H} {U : ℝ → H →L[ℂ] H}
    (hgen : MZRawDyson.GeneratedBy L U) (hU : MZRawDyson.SemigroupOnPositive U)
    (hc : ∀ t≥0,∀ x,‖U t x‖≤‖x‖) {J : E →ₗᵢ[ℂ] H} {ρ : ℝ} (hρ : 0<ρ)
    (he : ∀ F : CausalSpace E, ∃ q : BC, ∃ r : L2, FeedbackRel L J ρ 0 F q r ∧
      ∀ t≤0,q t=0) :
    ∃ C : CausalSpace E →L[ℂ] BC, ∃ R : CausalSpace E →L[ℂ] L2,
      ‖C‖≤(Real.sqrt (2*ρ))⁻¹ ∧ ‖R‖≤ρ⁻¹ ∧
      ∀ F : CausalSpace E, FeedbackRel L J ρ 0 F (C F) (R F) ∧ ∀ t≤0,C F t=0 := by
  choose q r hrel hzero using he
  have hu {F : CausalSpace E} {q' : BC} {r' : L2}
      (h : FeedbackRel L J ρ 0 F q' r') (hz : ∀ t≤0,q' t=0) :
      q'=q F ∧ r'=r F := by
    obtain ⟨hpos,hr⟩ := h.unique_nonnegative hgen hU hc hρ (hrel F)
    refine ⟨?_,hr⟩
    ext t
    by_cases ht : 0≤t
    · exact hpos t ht
    · rw [hz t (le_of_lt (not_le.mp ht)),hzero F t (le_of_lt (not_le.mp ht))]
  have ha (F G : CausalSpace E) : (q F+q G=q (F+G)) ∧ (r F+r G=r (F+G)) := by
    refine hu (F:=F+G) ?_ ?_
    · simpa using (hrel F).add (hrel G)
    · intro t ht
      simp [hzero F t ht,hzero G t ht]
  have hs (c : ℂ) (F : CausalSpace E) : (c • q F=q (c • F)) ∧ (c • r F=r (c • F)) := by
    refine hu (F:=c • F) ?_ ?_
    · simpa using (hrel F).smul c
    · intro t ht
      simp [hzero F t ht]
  let C : CausalSpace E →ₗ[ℂ] BC :=
    { toFun := q
      map_add' := fun F G => (ha F G).1.symm
      map_smul' := fun c F => (hs c F).1.symm }
  let R : CausalSpace E →ₗ[ℂ] L2 :=
    { toFun := r
      map_add' := fun F G => (ha F G).2.symm
      map_smul' := fun c F => (hs c F).2.symm }
  have hC (F : CausalSpace E) : ‖C F‖≤(Real.sqrt (2*ρ))⁻¹*‖F‖ := by
    have hb := ((hrel F).zero_initial_bounds hgen hU hc hρ).1
    apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
    intro t
    by_cases ht : 0≤t
    · simpa [C,div_eq_mul_inv,mul_comm] using hb t ht
    · change ‖q F t‖≤_
      rw [hzero F t (le_of_lt (not_le.mp ht)),norm_zero]
      positivity
  have hR (F : CausalSpace E) : ‖R F‖≤ρ⁻¹*‖F‖ := by
    simpa [R,div_eq_mul_inv,mul_comm] using ((hrel F).zero_initial_bounds hgen hU hc hρ).2
  exact ⟨C.mkContinuous _ hC,R.mkContinuous _ hR,
    C.mkContinuous_norm_le (by positivity) hC,R.mkContinuous_norm_le (by positivity) hR,
    fun F => ⟨hrel F,hzero F⟩⟩

end MZFeedbackUnrestricted
