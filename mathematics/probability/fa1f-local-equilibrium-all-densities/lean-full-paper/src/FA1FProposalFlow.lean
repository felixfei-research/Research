import FA1FFiniteProposalSemigroup
import FA1FFiniteReversible
import FA1FFiniteProductInequality
noncomputable section
open scoped BigOperators
namespace FA1FLine
open FA1FFront (End)

theorem proposalP_state_hasDerivAt {V X : Type*} [Fintype V] [Fintype X]
    (q : ℝ) (U : ProposalRule V X) (f : X→ℝ) (x : X) (t : ℝ) :
    HasDerivAt (fun s=>proposalP q s U f x)
      (proposalGeneratorMap q U (proposalP q t U f) x) t := by
  let ev : End (FiniteObs X)→L[ℝ]ℝ :=
    (ContinuousLinearMap.proj (R:=ℝ) x).comp
      (ContinuousLinearMap.apply ℝ (FiniteObs X) f)
  have H := (ev.hasFDerivAt).comp_hasDerivAt t
    (hasDerivAt_exp_smul_const' (proposalGeneratorMap q U) t)
  exact H

theorem proposalP_zero_apply {V X : Type*} [Fintype V] [Fintype X]
    (q : ℝ) (U : ProposalRule V X) (f : X→ℝ) (x : X) :
    proposalP q 0 U f x=f x := by simp [proposalP]

theorem proposalP_state_continuous {V X : Type*} [Fintype V] [Fintype X]
    (q : ℝ) (U : ProposalRule V X) (f : X→ℝ) (x : X) :
    Continuous (fun s=>proposalP q s U f x) :=
  continuous_iff_continuousAt.mpr fun t=>(proposalP_state_hasDerivAt q U f x t).continuousAt

theorem proposal_weighted_ibp {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℝ) (U : ProposalRule V (V→Bool)) (π : (V→Bool)→ℝ)
    (r : V→(V→Bool)→ℝ) (hb : ∀ i x,π (toggle i x)*r i (toggle i x)=π x*r i x)
    (HG : ∀ g x,proposalGeneratorMap q U g x=∑ i,r i x*(g (toggle i x)-g x))
    (f g : (V→Bool)→ℝ) :
    weightedMean π (fun x=>f x*proposalGeneratorMap q U g x) =
      -reversibleBilinear (fun i x=>π x*r i x) toggle f g := by
  rw [←reversible_bilinear_ibp _ _ toggle_involutive hb]
  unfold weightedMean
  simp_rw [HG,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro x _
  apply Finset.sum_congr rfl;intro i _
  ring

theorem proposal_weighted_mean_invariant {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℝ) (U : ProposalRule V (V→Bool)) (π : (V→Bool)→ℝ)
    (r : V→(V→Bool)→ℝ) (hb : ∀ i x,π (toggle i x)*r i (toggle i x)=π x*r i x)
    (HG : ∀ g x,proposalGeneratorMap q U g x=∑ i,r i x*(g (toggle i x)-g x))
    (f : (V→Bool)→ℝ) (t : ℝ) :
    weightedMean π (proposalP q t U f)=weightedMean π f := by
  let H (s : ℝ) := weightedMean π (proposalP q s U f)
  have D (s : ℝ) : HasDerivAt H 0 s := by
    have E := HasDerivAt.fun_sum (u:=Finset.univ)
      (fun x _=>(proposalP_state_hasDerivAt q U f x s).const_mul (π x))
    have K : ∑ x,π x*proposalGeneratorMap q U (proposalP q s U f) x=0 := by
      have P := proposal_weighted_ibp q U π r hb HG (fun _=>1) (proposalP q s U f)
      simpa [weightedMean,reversibleBilinear] using P
    rw [K] at E
    exact E
  have C : ∀ s,deriv H s=0 := fun s=>(D s).deriv
  have A : Monotone H := monotone_of_deriv_nonneg (fun s=>(D s).differentiableAt) (by intro s;rw [C])
  have B : Antitone H := antitone_of_deriv_nonpos (fun s=>(D s).differentiableAt) (by intro s;rw [C])
  have E0 : H t=H 0 := by
    rcases le_total t 0 with h|h
    · exact le_antisymm (A h) (B h)
    · exact le_antisymm (B h) (A h)
  simpa [H,weightedMean,proposalP_zero_apply] using E0

theorem proposalP_lower_bound {V X : Type*} [Fintype V] [Nonempty V] [Fintype X]
    {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t) (U : ProposalRule V X)
    (f : X→ℝ) {c : ℝ} (H : ∀ x,c≤f x) (x : X) :
    c≤proposalP q t U f x := by
  simpa only [proposalP_const] using proposalP_mono hq hQ ht U (fun _=>c) f H x

theorem proposalP_abs_le {V X : Type*} [Fintype V] [Nonempty V] [Fintype X]
    {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t) (U : ProposalRule V X)
    (f : X→ℝ) (x : X) :
    |proposalP q t U f x|≤proposalP q t U (fun x=>|f x|) x := by
  rw [abs_le]
  constructor
  · have H := proposalP_mono hq hQ ht U (fun x=> -|f x|) f (fun x=>neg_abs_le _) x
    change proposalP q t U (-(fun x=>|f x|)) x≤_ at H
    simpa only [map_neg,Pi.neg_apply] using H
  · exact proposalP_mono hq hQ ht U f (fun x=>|f x|) (fun x=>le_abs_self _) x

#print axioms proposalP_state_hasDerivAt
#print axioms proposal_weighted_ibp
#print axioms proposal_weighted_mean_invariant
#print axioms proposalP_abs_le
end FA1FLine
