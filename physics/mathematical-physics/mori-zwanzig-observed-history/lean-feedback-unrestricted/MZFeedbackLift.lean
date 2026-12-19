import MZFeedbackUnrestrictedGraph

open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace MZFeedbackUnrestricted
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (K : Submodule ℂ H) [CompleteSpace K] [K.HasOrthogonalProjection]

def hiddenLift (R : H →L[ℂ] H) (ρ : ℝ) (x a : K) : H :=
  R ((ρ:ℂ) • (x:H)-(a:H))

theorem hiddenLift_projection (R : H →L[ℂ] H) (ρ : ℝ) {x a : K}
    (h : (x,a) ∈ graph K R ρ) : Q K (hiddenLift K R ρ x a)=x := by
  obtain ⟨k,hk,ha⟩ := (graph_mem K R ρ x a).mp h
  have hka : (ρ:ℂ) • x-a=k := by rw [←ha,sub_sub_cancel]
  have he := congrArg (fun z : K => (z:H)) hka
  change (ρ:ℂ) • (x:H)-(a:H)=(k:H) at he
  unfold hiddenLift
  rw [he]
  exact hk

theorem hiddenLift_original_graph (L : H →ₗ.[ℂ] H) (R : H →L[ℂ] H) (ρ : ℝ)
    (hR : ∀ k : H, (R k,(ρ:ℂ) • R k-k) ∈ L.graph) (x a : K) :
    (hiddenLift K R ρ x a, (a:H)+(ρ:ℂ) • (hiddenLift K R ρ x a-(x:H))) ∈ L.graph := by
  have h := hR ((ρ:ℂ) • (x:H)-(a:H))
  change (hiddenLift K R ρ x a, (ρ:ℂ) • hiddenLift K R ρ x a-((ρ:ℂ) • (x:H)-(a:H))) ∈ L.graph at h
  rw [show (ρ:ℂ) • hiddenLift K R ρ x a-((ρ:ℂ) • (x:H)-(a:H)) =
      (a:H)+(ρ:ℂ) • (hiddenLift K R ρ x a-(x:H)) by rw [smul_sub]; abel] at h
  exact h

/-- Exact pointwise lifted forced dynamics on the original graph. The only inputs
are the classical trajectory of the graph-generated hidden semigroup and the smooth physical force. -/
theorem classical_feedback_lift (L : H →ₗ.[ℂ] H) (R : H →L[ℂ] H) (ρ : ℝ)
    (hR : ∀ k : H, (R k,(ρ:ℂ) • R k-k) ∈ L.graph)
    (F d d' : ℝ → H) (hF : ∀ t, F t ∈ Kᗮ)
    (hd : ∀ t, d t = R (F t))
    (hdd : ∀ t, HasDerivAt d (d' t) t)
    (y a : ℝ → K) (hG : ∀ t≥0, (y t,a t) ∈ graph K R ρ)
    (hy : ∀ t≥0, HasDerivAt y (a t + Q K ((ρ:ℂ) • d t - F t - d' t)) t) :
    ∃ q : ℝ → K, ∃ r : ℝ → H,
      q = (fun t => y t+Q K (d t)) ∧
      r = (fun t => hiddenLift K R ρ (y t) (a t)+d t-(q t:H)) ∧
      (∀ t≥0, r t ∈ Kᗮ) ∧
      ∀ t≥0, ∃ z : H,
        ((q t:H)+r t,z) ∈ L.graph ∧
        z=(Q K z:H)+(ρ:ℂ) • r t-F t ∧
        HasDerivAt q (Q K z) t := by
  let q : ℝ → K := fun t => y t+Q K (d t)
  let v : ℝ → H := fun t => hiddenLift K R ρ (y t) (a t)+d t
  let r := fun t => v t-(q t:H)
  have hv (t : ℝ) (ht : 0≤t) : Q K (v t)=q t := by
    simp [v,q,map_add,hiddenLift_projection K R ρ (hG t ht)]
  refine ⟨q,r,rfl,rfl,fun t ht => ?_,?_⟩
  · simpa only [hv t ht] using remainder_in_perp K (v t)
  · intro t ht
    let z₁ := (a t:H)+(ρ:ℂ) • (hiddenLift K R ρ (y t) (a t)-(y t:H))
    let z₂ := (ρ:ℂ) • d t-F t
    have hZ₁ := hiddenLift_original_graph K L R ρ hR (y t) (a t)
    have hZ₂ : (d t,z₂) ∈ L.graph := by simpa only [hd t,z₂] using hR (F t)
    have hprop₁ : Q K z₁=a t := by
      change Q K ((a t:H)+(ρ:ℂ) • (hiddenLift K R ρ (y t) (a t)-(y t:H)))=a t
      simp only [map_add,map_smul,map_sub,Q_coe,hiddenLift_projection K R ρ (hG t ht),
        sub_self,smul_zero,add_zero]
    have hQF : Q K (F t)=0 := by
      apply Subtype.ext
      change K.starProjection (F t)=0
      exact K.starProjection_apply_eq_zero_iff.mpr (hF t)
    have hprop₂ : Q K z₂=(ρ:ℂ) • Q K (d t) := by
      change Q K ((ρ:ℂ) • d t-F t)=(ρ:ℂ) • Q K (d t)
      rw [map_sub,map_smul,hQF,sub_zero]
    have hz : Q K (z₁+z₂)=a t+(ρ:ℂ) • Q K (d t) := by rw [map_add,hprop₁,hprop₂]
    refine ⟨z₁+z₂,?_,?_,?_⟩
    · convert L.graph.add_mem hZ₁ hZ₂ using 1
      change ((q t:H)+r t,z₁+z₂)=(v t,z₁+z₂)
      congr 1
      dsimp [r]; abel
    · rw [hz]
      dsimp [z₁,z₂,r,v,q]
      push_cast
      simp only [smul_add,smul_sub]
      abel
    · have hdQ := ((Q K).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hdd t)
      have hd' := (hy t ht).add (by simpa using hdQ)
      convert hd' using 1
      rw [hz]
      simp [map_sub,hQF]
      abel

end MZFeedbackUnrestricted
