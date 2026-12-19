import MakCutoffTuning
import MakAnnealedTrace

open MeasureTheory Filter Set
open scoped ENNReal Topology InnerProductSpace
namespace MakWindow
open WiredTransfer
variable {Ω V E I : Type*} [MeasurableSpace Ω] [DecidableEq V] [DecidableEq E]
variable [Fintype I] {μ : Measure Ω} [IsFiniteMeasure μ]

noncomputable def εSeq (k : ℕ) : ℝ := 1/((k:ℝ)+1)

theorem εSeq_pos (k : ℕ) : 0<εSeq k := by unfold εSeq; positivity
theorem εSeq_tendsto : Tendsto εSeq atTop (𝓝[>] (0:ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · unfold εSeq
    simpa [one_div] using
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds).inv_tendsto_atTop
  · exact Filter.Eventually.of_forall εSeq_pos

/-- True WSF transfer-current approximation on the original observed edges.
The enumeration is allowed to depend on the whole underlying network. -/
theorem wired_observed_in_measure (N : Ω → Network V E) (edge : Ω → I → E)
    (hMeas : ∀ k, AEStronglyMeasurable
      (fun ω i j => regularizedKernel (N ω) (εSeq k) (edge ω i) (edge ω j)) μ) :
    TendstoInMeasure μ
      (fun k ω i j => regularizedKernel (N ω) (εSeq k) (edge ω i) (edge ω j))
      atTop (fun ω i j => wiredKernel (N ω) (edge ω i) (edge ω j)) := by
  apply tendstoInMeasure_of_tendsto_ae hMeas
  apply Eventually.of_forall
  intro ω
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  exact ((((vertexEval E (edge ω i)).continuous.continuousAt).tendsto.comp
    (wired_transfer_strong_limit (N ω) (vertexDelta (edge ω j)))).comp εSeq_tendsto)

theorem select_finite_loss_scale (Q : ℕ → ℝ → ℝ) (Q₀ : ℝ → ℝ)
    (hLimit : ∀ ε>0, Tendsto (fun n => Q n ε) atTop (𝓝 (Q₀ ε)))
    (hZero : Tendsto Q₀ (𝓝[>] (0:ℝ)) (𝓝 0))
    (δ : ℝ) (hδ : 0<δ) :
    ∀ᶠ k in atTop, ∀ᶠ n in atTop, Q n (εSeq k) < δ := by
  have he := (hZero.comp εSeq_tendsto).eventually (gt_mem_nhds hδ)
  filter_upwards [he] with k hk
  exact (hLimit _ (εSeq_pos _)).eventually (gt_mem_nhds hk)
end MakWindow
