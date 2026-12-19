import MZUnrestrictedDatumRange
import MZRawRangeNecessity

open Set Filter MeasureTheory MZResidue
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace MZFeedbackUnrestricted
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "F2" => HorizonL2 E

theorem feedback_image_closedBall_isClosed
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (B : V →L[ℂ] V) (C : ℝ) : IsClosed (B '' Metric.closedBall 0 C) := by
  let F : (V×V) →L[ℂ] V := B.comp (ContinuousLinearMap.snd ℂ V V)-ContinuousLinearMap.fst ℂ V V
  let G := LinearMap.ker F.toLinearMap
  have hG : IsClosed (G:Set (V×V)) := isClosed_singleton.preimage F.continuous
  convert MZRaw.weakGraph_boundedRange_closed G hG C using 1
  ext x
  constructor
  · rintro ⟨y,hy,hxy⟩
    refine ⟨y,by simpa [Metric.mem_closedBall] using hy,?_⟩
    change B y-x=0
    rw [hxy,sub_self]
  · rintro ⟨y,hy,hxy⟩
    change B y-x=0 at hxy
    exact ⟨y,by simpa [Metric.mem_closedBall] using hy,sub_eq_zero.mp hxy⟩

theorem closedFeedbackFamily.readout_range_of_bounded
    {U : ℝ → H →L[ℂ] H} {J : E →ₗᵢ[ℂ] H} {T : ℝ} {g : H}
    (A : ClosedFeedbackFamily U J T g) (v : Friction → F2 T)
    (hv : ∀ a b, v a-v b = ((b.1-a.1:ℝ):ℂ) • A.R a (v b))
    {α : Type*} {l : Filter α} [l.NeBot] {a : α → Friction}
    (ha : Tendsto (fun n => (a n).1) l atTop)
    (C : ℝ) (hC : ∀ n, ‖((a n).1:ℂ) • v (a n)‖≤C) (b : Friction) :
    ∃ h : F2 T, v b=A.R b h := by
  let w := fun n => ((a n).1:ℂ) • v (a n)
  let B := A.R b
  have hinv : Tendsto (fun n => ((a n).1)⁻¹) l (𝓝 0) := tendsto_inv_atTop_zero.comp ha
  have hs : Tendsto (fun n => ((a n).1:ℂ)⁻¹) l (𝓝 0) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto (0:ℝ)).comp hinv
  have hsmall (D : F2 T →L[ℂ] F2 T) :
      Tendsto (fun n => ((a n).1:ℂ)⁻¹ • D (w n)) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hb : Tendsto (fun n => ‖((a n).1:ℂ)⁻¹‖*(‖D‖*C)) l (𝓝 0) := by
      simpa only [zero_mul] using (tendsto_zero_iff_norm_tendsto_zero.mp hs).mul_const (‖D‖*C)
    apply squeeze_zero (fun _=>norm_nonneg _) _ hb
    intro n
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left
      ((D.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC n) (norm_nonneg _))) (norm_nonneg _)
  have hV : ∀ n, v (a n) = ((a n).1:ℂ)⁻¹ • w n := by
    intro n
    have hne : ((a n).1:ℂ)≠0 := by exact_mod_cast (a n).2.ne'
    change v (a n)=((a n).1:ℂ)⁻¹ • (((a n).1:ℂ) • v (a n))
    rw [smul_smul,inv_mul_cancel₀ hne,one_smul]
  have hzero : Tendsto (fun n => v (a n)) l (𝓝 0) := by
    simpa only [hV,ContinuousLinearMap.id_apply] using hsmall (ContinuousLinearMap.id ℂ (F2 T))
  have hr : Tendsto (fun n => (b.1:ℂ) • (((a n).1:ℂ)⁻¹ • B (w n))) l (𝓝 0) := by
    simpa only [smul_zero] using (hsmall B).const_smul (b.1:ℂ)
  have he : ∀ n, B (w n)=v b-v (a n)+(b.1:ℂ) • (((a n).1:ℂ)⁻¹ • B (w n)) := by
    intro n
    have hh := hv b (a n)
    push_cast at hh
    rw [sub_smul] at hh
    have hd : ((a n).1:ℂ)⁻¹ • B (w n)=B (v (a n)) := by
      rw [← map_smul,(hV n).symm]
    rw [hd,hh]
    simp only [B,w,map_smul,sub_add_cancel]
  have hl : Tendsto (fun n => B (w n)) l (𝓝 (v b)) := by
    have hh := ((tendsto_const_nhds (x:=v b)).sub hzero).add hr
    simpa only [sub_zero,add_zero,← he] using hh
  have hp : v b∈B '' Metric.closedBall 0 C :=
    (feedback_image_closedBall_isClosed B C).mem_of_tendsto hl
      (.of_forall (fun n=> ⟨w n,by simpa [Metric.mem_closedBall] using hC n,rfl⟩))
  obtain ⟨h,-,hh⟩ := hp
  exact ⟨h,hh.symm⟩

/-- The actual finite-window readout, either before or after taking the
Bochner MZRaw.prim, converges on the complete positive-friction family
from a single bounded diverging choice. -/
theorem closedFeedbackFamily.full_limit_of_bounded
    {U : ℝ → H →L[ℂ] H} {J : E →ₗᵢ[ℂ] H} {T : ℝ} (hT : 0<T)
    {L : H →ₗ.[ℂ] H} (hgen : MZRawDyson.GeneratedBy L U) (hLd : MZYosida.Dissipative L)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) {g : H}
    (A : ClosedFeedbackFamily U J T g) (usePrimitive : Bool)
    {α : Type*} {l : Filter α} [l.NeBot] {a : α → Friction}
    (ha : Tendsto (fun n => (a n).1) l atTop)
    (C : ℝ)
    (hC : ∀ n, ‖((a n).1:ℂ) •
      (if usePrimitive then horizonPrimitive T (A.r (a n)) else A.r (a n))‖≤C) :
    ∃ h : F2 T,
      (∀ b, (if usePrimitive then horizonPrimitive T (A.r b) else A.r b)=A.R b h) ∧
      (∀ {β : Type*} {l' : Filter β} {b : β→Friction},
        Tendsto (fun n => (b n).1) l' atTop →
        Tendsto (fun n => ((b n).1:ℂ) •
          (if usePrimitive then horizonPrimitive T (A.r (b n)) else A.r (b n))) l' (𝓝 h)) := by
  let v := fun b : Friction => if usePrimitive then horizonPrimitive T (A.r b) else A.r b
  have hv (b c : Friction) : v b-v c=((c.1-b.1:ℝ):ℂ) • A.R b (v c) := by
    cases usePrimitive
    · simpa [v] using closedFeedbackFamily.initial_resolvent_identity hT hgen hLd A b c
    · simpa [v] using closedFeedbackFamily.primitive_initial_resolvent_identity hT hgen hLd hU hc hu h0 A b c
  let b₀ : Friction := ⟨1,by norm_num⟩
  obtain ⟨h,hh⟩ := closedFeedbackFamily.readout_range_of_bounded A v hv ha C hC b₀
  have hhere (b : Friction) : v b=A.R b h :=
    closedFeedbackFamily.readout_range_propagates hT hgen hLd hc h0 A v hv b₀ b h hh
  refine ⟨h,hhere,?_⟩
  intro β l' b hb
  change Tendsto (fun n => ((b n).1:ℂ) • v (b n)) l' (𝓝 h)
  simpa only [hhere] using closedFeedbackFamily.tendsto_scaled_resolvent hT L hLd hU hc hu h0 A h hb

#print axioms closedFeedbackFamily.readout_range_of_bounded
#print axioms closedFeedbackFamily.full_limit_of_bounded
end MZFeedbackUnrestricted
