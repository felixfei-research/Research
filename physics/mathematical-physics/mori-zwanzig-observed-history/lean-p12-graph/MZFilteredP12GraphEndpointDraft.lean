import MZFilteredGraphContinuationDraft

open MeasureTheory Set Filter Matrix
open scoped ENNReal Matrix.Norms.L2Operator
noncomputable section
namespace MZResidue
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
local notation "E" => EuclideanSpace ℂ I
local notation "L2" => MeasureTheory.Lp E 2 (volume : Measure ℝ)

def ZeroInitialGraphHistory (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H) (ρ : ℝ)
    (f r : ℝ → E) (q : ℝ → H) : Prop :=
  Continuous q ∧ (∀ t≤0,q t=0) ∧ (∀ t,J.toContinuousLinearMap.adjoint (q t)=0) ∧
    (∀ t≥0, InGeneratorGraph U (primitive (fun s => q s+J (r s)) t)
      (q t+J ((ρ:ℂ) • primitive r t-primitive f t)))

def halfLineWeightedNorm (a : ℝ) (r : ℝ → E) : ℝ :=
  Real.sqrt (∫ t in Ioi (0:ℝ), ‖Real.exp (-a*t) • r t‖^2)

theorem weightedHalf_of_unweight (a : ℝ) (p : L2) :
    weightedHalf a (unweight a p) = (Ioi (0:ℝ)).indicator p := by
  funext t
  by_cases ht : t∈Ioi (0:ℝ)
  · rw [weightedHalf,indicator_of_mem ht,indicator_of_mem ht]
    change Real.exp (-a*t) • (Real.exp (a*t) • p t)=_
    rw [smul_smul,← Real.exp_add,show -a*t+a*t=0 by ring,Real.exp_zero,one_smul]
  · rw [weightedHalf,indicator_of_notMem ht,indicator_of_notMem ht]

theorem weighted_halfline_norm_eq (a : ℝ) (p q : L2) (hp : Causal p) (hq : Causal q) :
    halfLineWeightedNorm a (fun t => unweight a p t-unweight a q t)=‖p-q‖ := by
  let r := fun t => unweight a p t-unweight a q t
  have ha : weightedHalf a r =ᵐ[volume] ((p-q : L2) : ℝ → E) := by
    have hne : ∀ᵐ t : ℝ ∂volume, t≠0 := by rw [ae_iff]; simp
    filter_upwards [hp,hq,Lp.coeFn_sub p q,hne] with t hp' hq' he hne
    simp only [Pi.sub_apply] at he
    by_cases ht : t∈Ioi (0:ℝ)
    · rw [weightedHalf,indicator_of_mem ht,he]
      change Real.exp (-a*t) • (Real.exp (a*t) • p t-Real.exp (a*t) • q t)=p t-q t
      rw [← smul_sub,smul_smul,← Real.exp_add,show -a*t+a*t=0 by ring,Real.exp_zero,one_smul]
    · have hn : t<0 := lt_of_le_of_ne (le_of_not_gt ht) hne
      rw [weightedHalf,indicator_of_notMem ht,he,hp' hn,hq' hn,sub_zero]
  have hM : MemLp (weightedHalf a r) 2 volume := (Lp.memLp (p-q)).ae_eq ha.symm
  have hP : hM.toLp (weightedHalf a r)=p-q := by
    apply Lp.ext
    exact hM.coeFn_toLp.trans ha
  have hN := norm_sq_toLp (weightedHalf a r) hM
  rw [hP] at hN
  unfold halfLineWeightedNorm
  change Real.sqrt (∫ t in Ioi (0:ℝ), ‖Real.exp (-a*t) • r t‖^2)=_
  rw [← integral_indicator measurableSet_Ioi]
  have he :
      (Ioi (0:ℝ)).indicator (fun t => ‖Real.exp (-a*t) • r t‖^2) =
        fun t => ‖weightedHalf a r t‖^2 := by
    funext t
    by_cases ht : t∈Ioi (0:ℝ) <;> simp [weightedHalf,ht]
  rw [he,←hN,Real.sqrt_sq (norm_nonneg _)]

set_option maxHeartbeats 1200000 in
theorem P12_actual_graph_history_sobolev_stability
    (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (V : ℝ → H' →L[ℂ] H') (K : E →ₗᵢ[ℂ] H')
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hV : ∀ v, ContinuousOn (fun s => V s v) (Ici 0))
    (hUc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖) (hVc : ∀ s≥0,∀ v, ‖V s v‖≤‖v‖)
    (hUs : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (hVs : ∀ t≥0,∀ s≥0,∀ v,V t (V s v)=V (t+s) v)
    (hU0 : ∀ v,U 0 v=v) (hV0 : ∀ v,V 0 v=v)
    (ε a ρ s : ℝ) (hε : 0≤ε) (ha : 0<a) (hρ : 0<ρ) (hs : 0<s) (hs' : s≤2)
    (hall : ∀ t≥0, ‖actualC V K t-actualC U J t‖≤ε)
    (f W : L2) (hf : Causal f)
    (hw : ∀ᵐ ξ : ℝ ∂volume, W ξ = hzWeight s ξ • (MZVectorLine.FourierL2 f) ξ) :
    ∃ (r₀ r₁ : L2) (q₀ : ℝ → H) (q₁ : ℝ → H'),
      Causal r₀ ∧ Causal r₁ ∧
      ZeroInitialGraphHistory U J ρ (unweight a f) (unweight a r₀) q₀ ∧
      ZeroInitialGraphHistory V K ρ (unweight a f) (unweight a r₁) q₁ ∧
      halfLineWeightedNorm a (fun t => unweight a r₁ t-unweight a r₀ t) ≤ p12Coefficient a ρ ε s * ‖W‖ := by
  let p := filteredLineMap U J hU hUc hUs hU0 a ρ ha hρ f
  let q := filteredLineMap V K hV hVc hVs hV0 a ρ ha hρ f
  obtain ⟨p',q',hp',hq',hpL,hqL,hN⟩ := p12_causal_filtered_line_responses
    U J V K hU hV hUc hVc hUs hVs hU0 hV0 ε a ρ s hε ha hρ hs.le hs' hall f W hf hw
  have hpEq : p'=p := filteredLineMap_unique U J hU hUc hUs hU0 a ρ ha hρ f p' hpL
  have hqEq : q'=q := filteredLineMap_unique V K hV hVc hVs hV0 a ρ ha hρ f q' hqL
  obtain ⟨x,hx⟩ := actual_causal_graph_history_all_weighted U J hU hUc hUs hU0 a ρ ha hρ f hf
  obtain ⟨y,hy⟩ := actual_causal_graph_history_all_weighted V K hV hVc hVs hV0 a ρ ha hρ f hf
  simp only [hpEq,hqEq] at hp' hq' hN
  refine ⟨p,q,x,y,hp',hq',hx,hy,?_⟩
  rw [weighted_halfline_norm_eq a q p hq' hp']
  exact hN

#print axioms P12_actual_graph_history_sobolev_stability
end MZResidue
