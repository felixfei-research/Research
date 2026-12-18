import LyonsPairTransport
import SignatureShuffle
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace LyonsTransport

variable {Ω Θ A : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
variable {μ : Measure Ω} {ν : Measure Θ}

theorem integral_word_sum (q : Ω → List A → ℝ)
    (hq : ∀ w, Integrable (fun ω => q ω w) μ) (l : List (List A)) :
    Integrable (fun ω => (l.map (q ω)).sum) μ ∧
      (∫ ω, (l.map (q ω)).sum ∂μ) = (l.map fun w => ∫ ω, q ω w ∂μ).sum := by
  induction l with
  | nil => simp
  | cons w l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact ⟨(hq w).add ih.1,(integral_add (hq w) ih.1).trans (congrArg (_+·) ih.2)⟩

theorem word_memLp (q : Ω → List A → ℝ)
    (hq : ∀ w, Integrable (fun ω => q ω w) μ)
    (hs : ∀ᵐ ω ∂μ, SignatureShuffle.GroupLike (q ω)) (w : List A) :
    MemLp (fun ω => (q ω w : ℂ)) 2 μ := by
  apply MemLp.ofReal
  apply (memLp_two_iff_integrable_sq (hq w).aestronglyMeasurable).2
  refine (integral_word_sum q hq (SignatureShuffle.shuffles w w)).1.congr ?_
  filter_upwards [hs] with ω hh
  exact (hh.2 w w).symm.trans (by ring)

def wordLp (q : Ω → List A → ℝ)
    (hq : ∀ w, Integrable (fun ω => q ω w) μ)
    (hs : ∀ᵐ ω ∂μ, SignatureShuffle.GroupLike (q ω)) (w : List A) : L2 Ω μ :=
  (word_memLp q hq hs w).toLp _

theorem wordLp_empty (q : Ω → List A → ℝ)
    (hq : ∀ w, Integrable (fun ω => q ω w) μ)
    (hs : ∀ᵐ ω ∂μ, SignatureShuffle.GroupLike (q ω)) [IsProbabilityMeasure μ] :
    wordLp q hq hs [] = Lp.const 2 μ (1:ℂ) := by
  apply Lp.ext
  filter_upwards [(word_memLp q hq hs []).coeFn_toLp,
    Lp.coeFn_const (p:=2) (μ:=μ) (c:=(1:ℂ)), hs] with x hx hy hz
  simpa [wordLp, hy, hz.1] using hx

theorem word_gram (q : Ω → List A → ℝ)
    (hq : ∀ w, Integrable (fun ω => q ω w) μ)
    (hs : ∀ᵐ ω ∂μ, SignatureShuffle.GroupLike (q ω)) (a b : List A) :
    ⟪wordLp q hq hs a, wordLp q hq hs b⟫_ℂ =
      ((SignatureShuffle.shuffles a b).map fun w => (∫ ω, q ω w ∂μ)).sum := by
  rw [L2.inner_def]
  calc
    _ = ∫ ω, ((q ω a * q ω b : ℝ) : ℂ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [(word_memLp q hq hs a).coeFn_toLp,
        (word_memLp q hq hs b).coeFn_toLp] with ω ha hb
      change wordLp q hq hs a ω = _ at ha
      change wordLp q hq hs b ω = _ at hb
      rw [ha,hb]
      simp [RCLike.inner_apply, mul_comm]
    _ = ∫ ω, (↑(((SignatureShuffle.shuffles a b).map (q ω)).sum) : ℂ) ∂μ := by
      apply integral_congr_ae
      exact hs.mono fun ω hω => congrArg Complex.ofReal (hω.2 a b)
    _ = _ := (integral_ofReal (𝕜:=ℂ) (f:=fun ω => ((SignatureShuffle.shuffles a b).map (q ω)).sum)).trans
      (congrArg Complex.ofReal (integral_word_sum q hq _).2)

#print axioms word_gram
