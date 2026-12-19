import MZFeedbackL2Primitive
import MZUnrestrictedEnergyH2

open Set Filter MeasureTheory
open scoped Topology ENNReal BoundedContinuousFunction
noncomputable section
namespace MZFeedbackUnrestricted
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "L2" => Lp E 2 (volume : Measure ℝ)
local notation "BC" => ℝ →ᵇ H

def bcfPrimitive (t : ℝ) (ht : 0≤t) : BC →L[ℂ] H := by
  let A : BC →ₗ[ℂ] H :=
    { toFun := fun q => MZRaw.prim (q : ℝ → H) t
      map_add' := fun q v => intervalIntegral.integral_add
        (q.continuous.intervalIntegrable _ _) (v.continuous.intervalIntegrable _ _)
      map_smul' := fun c q => by unfold MZRaw.prim; rw [←intervalIntegral.integral_smul]; rfl }
  refine A.mkContinuous t ?_
  intro q
  change ‖∫ s in (0:ℝ)..t,q s‖ ≤_
  exact (intervalIntegral.norm_integral_le_of_norm_le_const
    (fun s _ => q.norm_coe_le_norm s)).trans_eq (by rw [sub_zero,abs_of_nonneg ht,mul_comm])

theorem bcfPrimitive_apply (t : ℝ) (ht : 0≤t) (q : BC) :
    bcfPrimitive t ht q = MZRaw.prim (q : ℝ → H) t := rfl

/-- Closed Hilbert graph relation for actual feedback data, in an unweighted
state/port topology. Input and readout use causal representatives. -/
def FeedbackRel (L : H →ₗ.[ℂ] H) (J : E →ₗᵢ[ℂ] H) (ρ : ℝ)
    (g : H) (F : L2) (q : BC) (r : L2) : Prop :=
  q 0=g ∧ (∀ t, J.toContinuousLinearMap.adjoint (q t)=0) ∧ Causal r ∧
  ∀ t (ht : 0≤t),
    (bcfPrimitive t ht q + J (l2Primitive t r),
      q t-g+J ((ρ:ℂ) • l2Primitive t r - l2Primitive t F)) ∈ L.graph

theorem FeedbackRel.limit
    (L : H →ₗ.[ℂ] H) (hLc : L.IsClosed) (J : E →ₗᵢ[ℂ] H) (ρ : ℝ)
    (g : ℕ → H) (F : ℕ → L2) (q : ℕ → BC) (r : ℕ → L2)
    {g₀ : H} {F₀ : L2} {q₀ : BC} {r₀ : L2}
    (hg : Tendsto g atTop (𝓝 g₀)) (hF : Tendsto F atTop (𝓝 F₀))
    (hq : Tendsto q atTop (𝓝 q₀)) (hr : Tendsto r atTop (𝓝 r₀))
    (h : ∀ n,FeedbackRel L J ρ (g n) (F n) (q n) (r n)) :
    FeedbackRel L J ρ g₀ F₀ q₀ r₀ := by
  have hqev (s : ℝ) : Tendsto (fun n => q n s) atTop (𝓝 (q₀ s)) :=
    BoundedContinuousFunction.continuous_eval_const.continuousAt.tendsto.comp hq
  refine ⟨tendsto_nhds_unique ((hqev 0).congr (fun n => (h n).1)) hg,?_,?_,?_⟩
  · intro t
    have hp := J.toContinuousLinearMap.adjoint.continuous.continuousAt.tendsto.comp (hqev t)
    exact tendsto_nhds_unique hp (tendsto_const_nhds.congr (fun n => ((h n).2.1 t).symm))
  · exact isClosed_causal.mem_of_tendsto hr (Eventually.of_forall fun n => (h n).2.2.1)
  · intro t ht
    have hleft := (bcfPrimitive t ht).continuous.continuousAt.tendsto.comp hq
    have hrr := (l2Primitive t).continuous.continuousAt.tendsto.comp hr
    have hff := (l2Primitive t).continuous.continuousAt.tendsto.comp hF
    have hj := J.continuous
    exact (show IsClosed (L.graph : Set (H×H)) from hLc).mem_of_tendsto
      ((hleft.add (hj.continuousAt.tendsto.comp hrr)).prodMk_nhds
        (((hqev t).sub hg).add (hj.continuousAt.tendsto.comp ((tendsto_const_nhds.smul hrr).sub hff))))
      (Eventually.of_forall fun n => (h n).2.2.2 t ht)

end MZFeedbackUnrestricted
