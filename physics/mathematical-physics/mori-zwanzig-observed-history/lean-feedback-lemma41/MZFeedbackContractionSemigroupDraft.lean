import MZFeedbackInitializedH23Draft

open MeasureTheory Set Filter
open scoped Topology ENNReal BoundedContinuousFunction
noncomputable section
namespace MZResidue
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I
local notation "L2" => MeasureTheory.Lp E 2 (volume : Measure ℝ)

omit [DecidableEq I] in
theorem OriginalFeedbackHistory.smul
    {U : ℝ → H →L[ℂ] H} {J : E →ₗᵢ[ℂ] H} {ρ : ℝ}
    {g : H} {F r : ℝ → E} {q : ℝ → H}
    (h : OriginalFeedbackHistory U J ρ g F r q) (c : ℂ) :
    OriginalFeedbackHistory U J ρ (c • g) (c • F) (c • r) (c • q) := by
  obtain ⟨hq,hq0,hr,hf,ho,hG⟩ := h
  refine ⟨hq.const_smul c,by simp [hq0],hr.smul c,hf.smul c,
    (fun t=>by simp [Pi.smul_apply,ho]),?_⟩
  intro t ht
  have hg := hG t ht
  have hfun : (fun s => (c • q) s+J ((c • r) s)) = c • (fun s=>q s+J (r s)) := by
    funext s
    change c • q s+J.toContinuousLinearMap (c • r s)=c • (q s+J.toContinuousLinearMap (r s))
    rw [map_smul, smul_add]
  have hpH (f : ℝ → H) : primitive (c • f) t=c • primitive f t :=
    intervalIntegral.integral_smul c f
  have hpE (f : ℝ → E) : primitive (c • f) t=c • primitive f t :=
    intervalIntegral.integral_smul c f
  rw [hfun,hpH,hpE,hpE]
  have hy : (c • q) t-c • g+J ((ρ:ℂ) • (c • primitive r t)-c • primitive F t) =
      c • (q t-g+J ((ρ:ℂ) • primitive r t-primitive F t)) := by
    change c • q t-c • g+J.toContinuousLinearMap
      ((ρ:ℂ) • (c • primitive r t)-c • primitive F t) = _
    rw [smul_comm (ρ:ℂ) c]
    change c • q t-c • g+J.toContinuousLinearMap (c • ((ρ:ℂ) • primitive r t)-c • primitive F t) =
      c • (q t-g+J.toContinuousLinearMap ((ρ:ℂ) • primitive r t-primitive F t))
    simp only [map_sub,map_smul,smul_add,smul_sub]
  rw [hy]
  unfold InGeneratorGraph at hg ⊢
  convert hg.const_smul c using 1
  ext s
  rw [map_smul]
  rfl

def FeedbackState (J : E →ₗᵢ[ℂ] H) : Submodule ℂ H :=
  LinearMap.ker (J.toContinuousLinearMap.adjoint : H →ₗ[ℂ] E)

set_option maxHeartbeats 1500000 in
theorem original_feedback_hidden_contraction_semigroup
    (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) (ρ : ℝ) (hρ : 0<ρ) :
    ∃ S : ℝ → FeedbackState J →L[ℂ] FeedbackState J,
      (∀ t, ‖S t‖≤1) ∧
      (∀ g, Continuous (fun t=>S t g)) ∧
      (∀ g, S 0 g=g) ∧
      (∀ t≥0,∀ s≥0,∀ g,S t (S s g)=S (t+s) g) ∧
      (∀ g : FeedbackState J, ∃ r : L2, Causal r ∧ ‖r‖≤‖(g:H)‖/Real.sqrt (2*ρ) ∧
        OriginalFeedbackHistory U J ρ (g:H) 0 r (fun t=>(S t g : H))) := by
  let K := FeedbackState J
  have ex (g : K) := original_feedback_arbitrary_initial_zero_input U J hU hc hu h0 ρ hρ
    (g:H) g.property
  choose q r hcr hH hq hr using ex
  let V (t : ℝ) (g : K) : K :=
    ⟨q g (max t 0), (hH g).2.2.2.2.1 _⟩
  have ha (t : ℝ) (g k : K) : V t (g+k)=V t g+V t k := by
    apply Subtype.ext
    have hSum : OriginalFeedbackHistory U J ρ ((g+k:K):H) 0
        ((r g : ℝ → E)+(r k : ℝ → E)) ((q g : ℝ → H)+(q k : ℝ → H)) := by
      simpa only [add_zero] using (hH g).add (hH k)
    exact ((hH (g+k)).unique hρ hc h0 hSum).1 _ (le_max_right _ _)
  have hs (t : ℝ) (c : ℂ) (g : K) : V t (c • g)=c • V t g := by
    apply Subtype.ext
    have hSmul : OriginalFeedbackHistory U J ρ ((c • g:K):H) 0
        (c • (r g : ℝ → E)) (c • (q g : ℝ → H)) := by
      simpa only [smul_zero] using (hH g).smul c
    exact ((hH (c • g)).unique hρ hc h0 hSmul).1 _ (le_max_right _ _)
  let A (t : ℝ) : K →ₗ[ℂ] K := { toFun := V t, map_add' := ha t, map_smul' := hs t }
  have hA (t : ℝ) (g : K) : ‖A t g‖≤1*‖g‖ := by
    exact ((q g).norm_coe_le_norm _).trans (by simpa using hq g)
  let S (t : ℝ) : K →L[ℂ] K := (A t).mkContinuous 1 (hA t)
  refine ⟨S,fun t=>LinearMap.mkContinuous_norm_le _ (by norm_num) _,?_,?_,?_,?_⟩
  · intro g
    exact ((q g).continuous.comp (continuous_id.max continuous_const)).subtype_mk _
  · intro g
    apply Subtype.ext
    change q g (max (0:ℝ) 0)=(g:H)
    rw [max_self,(hH g).2.1]
  · intro t ht s hs' g
    apply Subtype.ext
    change q (V s g) (max t 0)=q g (max (t+s) 0)
    have hH' : OriginalFeedbackHistory U J ρ ((V s g:K):H) 0 (fun x=>r g (x+s)) (fun x=>q g (x+s)) := by
      simpa [V,max_eq_left hs'] using (hH g).shift_zero s hs'
    have hEq := ((hH (V s g)).unique hρ hc h0 hH').1 t ht
    simpa [max_eq_left ht,max_eq_left (show 0≤t+s by linarith)] using hEq
  · intro g
    refine ⟨r g,hcr g,hr g,⟨?_,?_,(hH g).2.2.1,(hH g).2.2.2.1,?_,?_⟩⟩
    · exact (q g).continuous.comp (continuous_id.max continuous_const)
    · change q g (max (0:ℝ) 0)=(g:H)
      rw [max_self,(hH g).2.1]
    · exact fun t=>(hH g).2.2.2.2.1 (max t 0)
    · intro t ht
      change InGeneratorGraph U (primitive (fun s=>q g (max s 0)+J (r g s)) t)
        (q g (max t 0)-(g:H)+J ((ρ:ℂ) • primitive (r g : ℝ → E) t-primitive 0 t))
      rw [max_eq_left ht]
      have he : primitive (fun s=>q g (max s 0)+J (r g s)) t =
          primitive (fun s=>q g s+J (r g s)) t := by
        unfold primitive
        apply intervalIntegral.integral_congr
        intro s hs'
        change q g (max s 0)+J (r g s)=q g s+J (r g s)
        rw [max_eq_left ((show s∈Icc (0:ℝ) t by simpa [uIcc_of_le ht] using hs').1)]
      rw [he]
      exact (hH g).2.2.2.2.2 t ht

#print axioms original_feedback_hidden_contraction_semigroup
end MZResidue
