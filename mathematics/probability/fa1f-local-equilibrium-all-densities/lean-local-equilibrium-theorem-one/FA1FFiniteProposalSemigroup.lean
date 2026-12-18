import FA1FRingGoodBlocks
open scoped BigOperators
noncomputable section
namespace FA1FLine
open FA1FFront (End clock_exponential_uniformized)
variable {V X : Type*} [Fintype V] [Fintype X]

abbrev FiniteObs (X : Type*) := X→ℝ
abbrev ProposalRule (V X : Type*) := V→Bool→X→X

def finiteObsPull (u : X→X) : End (FiniteObs X) :=
  ContinuousLinearMap.pi (fun x=>ContinuousLinearMap.proj (R:=ℝ) (u x))

@[simp] lemma finiteObsPull_apply (u : X→X) (f : FiniteObs X) (x : X) :
    finiteObsPull u f x=f (u x) := rfl

def proposalStepMap (q : ℝ) (U : ProposalRule V X) : End (FiniteObs X) :=
  ∑ a : V×Bool,lineWeight q a • finiteObsPull (U a.1 a.2)

def proposalGeneratorMap (q : ℝ) (U : ProposalRule V X) : End (FiniteObs X) :=
  (Fintype.card V:ℝ) • (proposalStepMap q U - 1)

def proposalP (q t : ℝ) (U : ProposalRule V X) : End (FiniteObs X) :=
  NormedSpace.exp ℝ (t • proposalGeneratorMap q U)

lemma proposalStepMap_apply (q : ℝ) (U : ProposalRule V X) (f : FiniteObs X) (x : X) :
    proposalStepMap q U f x=∑ a : V×Bool,lineWeight q a * f (U a.1 a.2 x) := by
  simp [proposalStepMap,ContinuousLinearMap.sum_apply,Finset.sum_apply]

lemma proposal_generator_literal [Nonempty V] [DecidableEq V] (q : ℝ) (U : ProposalRule V (V→Bool))
    (f : FiniteObs (V→Bool)) (x : V→Bool) :
    proposalGeneratorMap q U f x=finiteProposalGenerator q U f x := by
  let m : ℝ := Fintype.card V
  have hm : m≠0 := by unfold m; exact_mod_cast (Fintype.card_pos (α:=V)).ne'
  have K : m * ((∑ a : V×Bool,lineWeight q a*f (U a.1 a.2 x))-f x) =
      ∑ a : V×Bool,spinWeight q a.2*(f (U a.1 a.2 x)-f x) := by
    have W (a : V×Bool) : m*lineWeight q a=spinWeight q a.2 := by
      unfold lineWeight spinWeight m
      field_simp
    simp_rw [←W,mul_sub,Finset.sum_sub_distrib,mul_assoc,←Finset.mul_sum,←Finset.sum_mul,lineWeight_sum,one_mul]
  simp only [proposalGeneratorMap,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.one_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,proposalStepMap_apply]
  change m * (_-f x)=_
  rw [K,Fintype.sum_prod_type]
  rfl

private lemma proposalStepMap_power_mono [Nonempty V] {q : ℝ} (hq : 0≤q) (hQ : q≤1)
    (U : ProposalRule V X) (f g : FiniteObs X) (H : ∀ x,f x≤g x) (n : ℕ) (x : X) :
    ((proposalStepMap q U)^n) f x≤((proposalStepMap q U)^n) g x := by
  induction n generalizing x with
  | zero => exact H x
  | succ n ih =>
    rw [pow_succ',ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
      proposalStepMap_apply,proposalStepMap_apply]
    exact Finset.sum_le_sum (fun a _=>mul_le_mul_of_nonneg_left (ih _) (lineWeight_nonneg hq hQ a))

private lemma proposalStepMap_power_const [Nonempty V] (q : ℝ)
    (U : ProposalRule V X) (k : ℝ) (n : ℕ) (x : X) :
    ((proposalStepMap q U)^n) (fun _=>k) x=k := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',ContinuousLinearMap.mul_apply,proposalStepMap_apply]
    simp only [ih,←Finset.sum_mul,lineWeight_sum,one_mul]

private lemma proposal_smul_pow_apply (v : ℝ) (P : End (FiniteObs X)) (n : ℕ)
    (f : FiniteObs X) : ((v • P)^n) f = v^n • (P^n) f := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',pow_succ' P,pow_succ' v,ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.mul_apply,ih,ContinuousLinearMap.smul_apply,map_smul,smul_smul]

lemma proposal_uniformized (q t : ℝ) (U : ProposalRule V X) (f : FiniteObs X) (x : X) :
    proposalP q t U f x=Real.exp (-((Fintype.card V:ℝ)*t)) *
      ∑' n : ℕ, (((Fintype.card V:ℝ)*t)^n/(n.factorial:ℝ))*((proposalStepMap q U)^n) f x := by
  let v : ℝ := (Fintype.card V:ℝ)*t
  let P := proposalStepMap q U
  let ev : End (FiniteObs X) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R:=ℝ) x).comp (ContinuousLinearMap.apply ℝ (FiniteObs X) f)
  unfold proposalP proposalGeneratorMap
  rw [smul_smul,mul_comm t,clock_exponential_uniformized]
  change Real.exp (-v)*ev (NormedSpace.exp ℝ (v • P))=_
  rw [congrFun (NormedSpace.exp_eq_tsum (𝕂:=ℝ) (𝔸:=End (FiniteObs X))),
    ev.map_tsum (NormedSpace.expSeries_summable' (𝕂:=ℝ) (v • P))]
  congr 1
  apply tsum_congr
  intro n
  change (n.factorial:ℝ)⁻¹*(((v • P)^n) f x)=_
  rw [proposal_smul_pow_apply,Pi.smul_apply,smul_eq_mul]
  ring

private lemma proposal_uniformized_summable (q t : ℝ) (U : ProposalRule V X)
    (f : FiniteObs X) (x : X) :
    Summable (fun n : ℕ=>(((Fintype.card V:ℝ)*t)^n/(n.factorial:ℝ))*((proposalStepMap q U)^n) f x) := by
  let v : ℝ := (Fintype.card V:ℝ)*t
  let P := proposalStepMap q U
  let ev : End (FiniteObs X) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R:=ℝ) x).comp (ContinuousLinearMap.apply ℝ (FiniteObs X) f)
  apply ((NormedSpace.expSeries_summable' (𝕂:=ℝ) (v • P)).map ev ev.continuous).congr
  intro n
  change (n.factorial:ℝ)⁻¹*(((v • P)^n) f x)=_
  rw [proposal_smul_pow_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem proposalP_mono [Nonempty V] {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t)
    (U : ProposalRule V X) (f g : FiniteObs X) (H : ∀ x,f x≤g x) (x : X) :
    proposalP q t U f x ≤ proposalP q t U g x := by
  rw [proposal_uniformized,proposal_uniformized]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  exact Summable.tsum_le_tsum
    (fun n=>mul_le_mul_of_nonneg_left (proposalStepMap_power_mono hq hQ U f g H n x) (by positivity))
    (proposal_uniformized_summable q t U f x) (proposal_uniformized_summable q t U g x)

theorem proposalP_const [Nonempty V] (q t : ℝ) (U : ProposalRule V X) (k : ℝ) (x : X) :
    proposalP q t U (fun _=>k) x=k := by
  rw [proposal_uniformized]
  simp only [proposalStepMap_power_const]
  rw [tsum_mul_right,←congrFun (NormedSpace.exp_eq_tsum_div (𝕂:=ℝ) (𝔸:=ℝ))
    ((Fintype.card V:ℝ)*t),←Real.exp_eq_exp_ℝ,←mul_assoc,←Real.exp_add]
  simp

theorem proposalP_norm_contraction [Nonempty V] {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t)
    (U : ProposalRule V X) (f : FiniteObs X) : ‖proposalP q t U f‖≤‖f‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg f)]
  intro x
  rw [Real.norm_eq_abs,abs_le]
  constructor
  · have H := proposalP_mono hq hQ ht U (fun _=> -‖f‖) f
      (fun y=>by have A := norm_le_pi_norm f y; rw [Real.norm_eq_abs] at A; exact (abs_le.mp A).1) x
    simpa only [proposalP_const] using H
  · have H := proposalP_mono hq hQ ht U f (fun _=> ‖f‖)
      (fun y=>by have A := norm_le_pi_norm f y; rw [Real.norm_eq_abs] at A; exact (abs_le.mp A).2) x
    simpa only [proposalP_const] using H
private lemma proposal_ring_word {m l : ℤ} (hm : 0<m) (q : ℝ) (n : ℕ)
    (f : FiniteObs (CyclicLayout m l)) (x : CyclicLayout m l) :
    ((proposalStepMap q (cyclicFiniteRefresh (l:=l) hm))^n) f x =
      wordExpectation (fun i : cyclicSites m l=>i.val) q n (fun tape=>f (cyclicFiniteRun hm tape x)) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',ContinuousLinearMap.mul_apply,proposalStepMap_apply]
    simp only [ih,wordExpectation,cyclicFiniteRun,eventOf]
    apply Finset.sum_congr rfl
    intro a _
    rw [dif_pos a.1.property]

theorem actual_ring_proposal_semigroup_exact {m l : ℤ} (hm : 0<m) (q t : ℝ)
    (f : LayoutObs) (x : CyclicLayout m l) :
    proposalP q t (cyclicFiniteRefresh (l:=l) hm) (fun z=>f (cyclicLift m l hm z)) x =
      cyclicP m l q t f (cyclicLift m l hm x) := by
  rw [actual_cyclic_P_apply hm,proposal_uniformized,clockExpectation]
  simp_rw [proposal_ring_word hm]

#print axioms actual_ring_proposal_semigroup_exact
#print axioms proposalP_norm_contraction
end FA1FLine
