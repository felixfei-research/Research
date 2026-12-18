import MZBernsteinPolesDraft
import MZBernsteinForcedChainDraft

open Set MeasureTheory
open scoped Interval Topology BigOperators

namespace MZResidue.FiniteAuxiliary
set_option maxHeartbeats 1200000

section DirectSum
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

noncomputable def parallelGenerator (A : V →L[ℝ] V) (B : W →L[ℝ] W) :
    (V × W) →L[ℝ] (V × W) :=
  (A.comp (ContinuousLinearMap.fst ℝ V W)).prod (B.comp (ContinuousLinearMap.snd ℝ V W))

theorem parallel_flow (A : V →L[ℝ] V) (B : W →L[ℝ] W) (v : V) (w : W) (t : ℝ) (ht : 0≤t) :
    flow (parallelGenerator A B) t (v,w) = (flow A t v,flow B t w) := by
  let Y := fun s => (flow A s v,flow B s w)
  have hY (s : ℝ) : HasDerivAt Y (parallelGenerator A B (Y s)) s := by
    have hA := (flow_derivative A s).clm_apply (hasDerivAt_const s v)
    have hB := (flow_derivative B s).clm_apply (hasDerivAt_const s w)
    simpa [Y,parallelGenerator,ContinuousLinearMap.prod_apply,ContinuousLinearMap.mul_apply] using
      hA.prodMk hB
  have hh := duhamel (parallelGenerator A B) Y (fun _=>0) t ht
    (fun s _ => by simpa using hY s) continuousOn_const
  simpa [Y,flow_zero] using hh.symm

end DirectSum

variable {J V : Type*} [Fintype J]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [FiniteDimensional ℂ V] [CompleteSpace V]

abbrev BernsteinState (R : J → V →L[ℂ] V) (n : ℕ) :=
  V × (PoleState R × (Fin (n+1) → V))

noncomputable def bernsteinHidden (R : J → V →L[ℂ] V) (ω : J → ℂ) (β : ℝ) (n : ℕ) :
    (PoleState R × (Fin (n+1) → V)) →L[ℝ] (PoleState R × (Fin (n+1) → V)) :=
  parallelGenerator (poleGenerator R ω) (Bernstein.chainGenerator β n)

noncomputable def bernsteinInput (R : J → V →L[ℂ] V) (n : ℕ) :
    V →L[ℝ] (PoleState R × (Fin (n+1) → V)) :=
  (poleInput R).prod (Bernstein.chainInput n)

noncomputable def bernsteinOutput (R : J → V →L[ℂ] V) (n : ℕ) (T : ℝ → V →L[ℂ] V) :
    (PoleState R × (Fin (n+1) → V)) →L[ℝ] V :=
  (poleOutput R).comp (ContinuousLinearMap.fst _ _ _) +
    (Bernstein.chainOutput n (fun s => (T s).restrictScalars ℝ)).comp (ContinuousLinearMap.snd _ _ _)

noncomputable def explicitBernsteinKernel (R : J → V →L[ℂ] V)
    (ω : J → ℂ) (β : ℝ) (n : ℕ) (T : ℝ → V →L[ℂ] V) (t : ℝ) : V →L[ℂ] V :=
  (∑ j : J, Complex.exp (ω j*(t:ℂ)) • R j)+Bernstein.reducedKernel β n T t

theorem split_bernstein_impulse (R : J → V →L[ℂ] V) (ω : J → ℂ) (β : ℝ)
    (n : ℕ) (T : ℝ → V →L[ℂ] V) (v : V) (t : ℝ) (ht : 0≤t) :
    memoryFeedbackKernel (bernsteinHidden R ω β n) (bernsteinInput R n)
      (bernsteinOutput R n T) t v = explicitBernsteinKernel R ω β n T t v := by
  dsimp only [memoryFeedbackKernel,ContinuousLinearMap.comp_apply,bernsteinHidden,bernsteinInput,
    ContinuousLinearMap.prod_apply]
  rw [parallel_flow _ _ _ _ t ht]
  simp only [bernsteinOutput,ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst,ContinuousLinearMap.coe_snd,explicitBernsteinKernel,
    ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply]
  congr 1
  · exact exact_pole_kernel R ω v t ht
  · change Bernstein.chainOutput n (fun s => (T s).restrictScalars ℝ)
        (flow (Bernstein.chainGenerator β n) t (Bernstein.chainInput n v)) = _
    rw [Bernstein.actual_chain_homogeneous_flow β n v t ht,Bernstein.actual_chain_output_impulse]
    simp only [Bernstein.reducedKernel,
      ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply] <;> rfl

/-- Actual autonomous finite-state rollout. The only modes are the residue
ranges and the n+1 forced chain coordinates. -/
theorem exact_finite_bernstein_model (D : V →L[ℂ] V) (R : J → V →L[ℂ] V) (ω : J → ℂ)
    (β : ℝ) (n : ℕ) (T : ℝ → V →L[ℂ] V) :
    ∃ M : BernsteinState R n →L[ℝ] BernsteinState R n,
      ∀ v : V,
        let X := fun t => (flow M t (v,0)).1
        X 0=v ∧ Continuous X ∧
        ∀ t≥0, HasDerivAt X
          (D (X t)-∫ s in 0..t,explicitBernsteinKernel R ω β n T (t-s) (X s)) t := by
  let A := bernsteinHidden R ω β n
  let P := bernsteinInput R n
  let Q := bernsteinOutput R n T
  refine ⟨feedbackGenerator (D.restrictScalars ℝ) A P Q,?_⟩
  intro v X
  obtain ⟨h0,_,hc,_,_,hd⟩ := feedback_exact_memory (D.restrictScalars ℝ) A P Q v
  refine ⟨h0,hc,?_⟩
  intro t ht
  have he : (∫ s in 0..t,memoryFeedbackKernel A P Q (t-s) (X s)) =
      ∫ s in 0..t,explicitBernsteinKernel R ω β n T (t-s) (X s) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht] at hs
    exact split_bernstein_impulse R ω β n T (X s) (t-s) (sub_nonneg.mpr hs.2)
  have hh := hd t ht
  change HasDerivAt X (D (X t)-∫ s in 0..t,memoryFeedbackKernel A P Q (t-s) (X s)) t at hh
  rwa [he] at hh

theorem bernstein_state_finrank (R : J → V →L[ℂ] V) (n : ℕ) :
    Module.finrank ℂ (BernsteinState R n) = Module.finrank ℂ V
      +(∑ j : J,Module.finrank ℂ (LinearMap.range (R j).toLinearMap))
        +(n+1)*Module.finrank ℂ V := by
  simp only [BernsteinState,Module.finrank_prod,pole_state_finrank,Module.finrank_pi_fintype,Fintype.card_fin,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,add_assoc]
  simp

#print axioms exact_finite_bernstein_model
#print axioms bernstein_state_finrank

end MZResidue.FiniteAuxiliary
