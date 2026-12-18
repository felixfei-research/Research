import AABRepairExpected

open scoped BigOperators
open Set Filter MeasureTheory ProbabilityTheory SimpleGraph
namespace AABRepair

noncomputable def decayWidth (η : ℝ) (j : ℕ) : ℝ := η/2^j

noncomputable def stagePrice (n : ℕ) (η q : ℝ) (j : ℕ) : ℝ :=
  choosePrice q/(n*decayWidth η j)

def anyBad {Ω : Type*} {n : ℕ} (η : ℝ) (J : ℕ)
    (U : ℕ → Ω → SimpleGraph (Fin n)) : Set Ω :=
  ⋃ j ∈ Finset.range (J+1), {ω | ¬goodStart (decayWidth η j) (U j ω)}

structure GenuineRepair
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (n J : ℕ) (η q : ℝ) where
  A : ℕ → Ω → SimpleGraph (Fin n)
  U : ℕ → Ω → SimpleGraph (Fin n)
  order : ℕ → Ω → List (PaidOffer (Fin n))
  endOrder : Ω → List (PaidOffer (Fin n))
  physical : ∀ j<J, ∀ ω,
    A (j+1) ω = runStage (U (j+1) ω) (A j ω) ((order j ω).map PaidOffer.offer)
  startProtected : ∀ ω, (A 0 ω ⊔ U 0 ω).Connected
  allRemaining : ∀ j<J, ∀ ω,
    U j ω = U (j+1) ω ⊔ OfferGraph ((order j ω).map PaidOffer.offer)
  endRemaining : ∀ ω, U J ω = OfferGraph ((endOrder ω).map PaidOffer.offer)
  priceRange : ∀ j<J, ∀ ω o, o∈order j ω → o.cost≤1
  priceCheap : ∀ j<J, ∀ ω o, o∈order j ω → o.offer.cheap=true → o.cost≤stagePrice n η q j
  endOnly : ∀ ω o, o∈endOrder ω → o.offer.cheap=false
  endPrice : ∀ ω o, o∈endOrder ω → o.cost≤1
  model : ∀ j : ℕ, ∀ ω : Ω, FrozenStage n (decayWidth η j) q (A j ω) (U j ω) Ω
  tower : ∀ j<J,
    (∫ ω, residual (A (j+1) ω) ∂μ) = ∫ ω, (∫ y, ((model j ω).r y:ℝ) ∂(model j ω).law) ∂μ
  residualIntegrable : ∀ j≤J, Integrable (fun ω => residual (A j ω)) μ
  spendIntegrable : ∀ j<J, Integrable
     (fun ω => stageSpend (U (j+1) ω) (A j ω) (order j ω)) μ
  endIntegrable : Integrable (fun ω => stageSpend ⊥ (A J ω) (endOrder ω)) μ
  markChernoff : ∀ j≤J, ∀ S : Finset (Fin n), 1≤S.card → S.card≤n/2 →
    μ.real {ω | (cutFor (U j ω) S).card < decayWidth η j*S.card*(n-S.card:ℕ)/2}
      ≤ Real.exp (-decayWidth η j*S.card*(n-S.card:ℕ)/8)
  bad_meas : MeasurableSet (anyBad η J U)

theorem finished_spans {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n J : ℕ} {η q : ℝ}
    (T : GenuineRepair μ n J η q) (ω : Ω) :
    (runStage ⊥ (T.A J ω) ((T.endOrder ω).map PaidOffer.offer)).Connected := by
  have prot (j) (hj:j≤J) : (T.A j ω ⊔ T.U j ω).Connected := by
    induction j with
    | zero => exact T.startProtected ω
    | succ j ih =>
      rw [T.physical j (by omega) ω]
      refine stage_protected _ _ _ ?_
      rw [sup_assoc, ← T.allRemaining j (by omega) ω]
      exact ih (by omega)
  have hx := prot J le_rfl
  rw [T.endRemaining ω] at hx
  have hh := stage_protected (⊥ : SimpleGraph (Fin n)) (T.A J ω)
    ((T.endOrder ω).map PaidOffer.offer) (by simpa using hx)
  simpa using hh

/-- Actual expected cost through all stages and the final safeguard round.
The cutoff parameters retain the manuscript's dyadic schedule. The RHS
has the leading residual budget plus explicit cutoff and bad-start terms. -/
theorem genuine_repair_expected_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n J : ℕ} {η q : ℝ} (hn : 2≤n) (hη : 0<η)
    (hq : 0<q) (hq1 : q<1/8)
    (hscale : ∀ j≤J, 80*Real.log n ≤ decayWidth η j*n)
    (hprice : ∀ j<J, stagePrice n η q j≤1)
    (T : GenuineRepair μ n J η q) :
    let E₀ := ∫ ω, residual (T.A 0 ω) ∂μ
    let P := (J+1)*(2*(n:ℝ)⁻¹^4)
    let b := choosePrice q
    (∫ ω,
       (∑ j ∈ Finset.range J, stageSpend (T.U (j+1) ω) (T.A j ω) (T.order j ω)) +
        stageSpend ⊥ (T.A J ω) (T.endOrder ω) ∂μ) ≤
      b*E₀/(n*η*(1-4*q)) +
      (b*((n:ℝ)*P)/(n*η*(1-2*q)))*((2:ℝ)^J-1) +
      J*n*P + (2*q)^J*E₀ + n*P/(1-2*q) := by
  classical
  letI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  let R (j) := ∫ ω, residual (T.A j ω) ∂μ
  let P : ℝ := (J+1)*(2*(n:ℝ)⁻¹^4)
  let b := choosePrice q
  let bad := anyBad η J T.U
  have hδ (j : ℕ) : 0 < decayWidth η j := by unfold decayWidth; positivity
  have hb : 0 < b := choosePrice_pos hq (by linarith)
  have hP : μ.real bad ≤ P :=
    all_stage_good_probability μ hn J (decayWidth η) T.U (fun j _ => (hδ j).le) hscale T.markChernoff
  have hRM (j) (hj:j<J) : R (j+1) ≤ (2*q)*R j+n*P := by
    change (∫ ω, residual (T.A (j+1) ω) ∂μ) ≤ _
    rw [T.tower j hj]
    have hE : Integrable (fun ω => (2*q) * residual (T.A j ω)) μ :=
      (T.residualIntegrable j (by omega)).const_mul _
    have hI : Integrable (bad.indicator (fun _ : Ω => (n:ℝ))) μ :=
      (integrable_const _).indicator T.bad_meas
    calc
      _ ≤ ∫ ω, (2*q)*residual (T.A j ω) +(bad.indicator (fun _ => (n:ℝ)) ω) ∂μ := by
        apply integral_mono_of_nonneg (ae_of_all _ (fun _ => integral_nonneg (by intro; positivity)))
          (hE.add hI)
        apply ae_of_all
        intro ω
        change (∫ y, ((T.model j ω).r y:ℝ) ∂(T.model j ω).law) ≤
          (2*q)*residual (T.A j ω) + bad.indicator (fun _ => (n:ℝ)) ω
        by_cases hw : ω∈bad
        · rw [indicator_of_mem hw]
          exact (frozen_residual_le_volume (T.model j ω)).trans (by
            have hh : 0 ≤ 2*q*residual (T.A j ω) := mul_nonneg (by positivity) (residual_nonneg _)
            linarith)
        · have hg : goodStart (decayWidth η j) (T.U j ω) := by
            by_contra hg
            exact hw (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨Finset.mem_range.mpr (by omega),hg⟩⟩)
          rw [indicator_of_notMem hw,add_zero]
          refine expected_frozen_residual (show 0<n by omega) (hδ j) hq hq1 ?_ _ hg
          have hh := hprice j hj
          change b/(n*decayWidth η j)≤1 at hh
          have hp : 0 < (n:ℝ)*decayWidth η j := by have := hδ j; positivity
          have hh' := (div_le_iff₀ hp).mp hh
          apply (div_le_iff₀ (show 0<(2:ℝ)*n*decayWidth η j by nlinarith only [hp])).mpr
          nlinarith only [hh',hp]
      _ ≤ _ := by
        rw [integral_add hE hI,integral_const_mul,integral_indicator T.bad_meas,integral_const]
        simp only [smul_eq_mul,measureReal_restrict_apply_univ]
        exact add_le_add_left (by
          rw [mul_comm (n:ℝ) P]
          exact mul_le_mul_of_nonneg_right hP (by positivity)) _
  have hSpend (j) (hj:j<J) :
      (∫ ω, stageSpend (T.U (j+1) ω) (T.A j ω) (T.order j ω) ∂μ) ≤
      stagePrice n η q j * R j + n*P := by
    have hp : 0≤stagePrice n η q j := div_nonneg hb.le (by have := hδ j; positivity)
    have hE : Integrable (fun ω => stagePrice n η q j * residual (T.A j ω)) μ :=
      (T.residualIntegrable j (by omega)).const_mul _
    have hI : Integrable (bad.indicator (fun _ : Ω => (n:ℝ))) μ :=
      (integrable_const _).indicator T.bad_meas
    calc
      _ ≤ ∫ ω, stagePrice n η q j * residual (T.A j ω) +
           bad.indicator (fun _ => (n:ℝ)) ω ∂μ := by
        refine integral_mono (T.spendIntegrable j hj) (hE.add hI) ?_
        intro ω
        change stageSpend _ _ _ ≤ stagePrice n η q j * residual (T.A j ω) +
          bad.indicator (fun _ => (n:ℝ)) ω
        by_cases hw : ω∈bad
        · rw [indicator_of_mem hw]
          have hh := stage_cost_from_residual (T.U (j+1) ω) (T.A j ω) (T.order j ω)
            1 zero_le_one (fun o ho => Or.inl (T.priceRange j hj ω o ho))
          rw [one_mul] at hh
          exact hh.trans ((residual_size _).trans (by
            have : 0 ≤ stagePrice n η q j * residual (T.A j ω) :=
              mul_nonneg hp (residual_nonneg _)
            linarith))
        · rw [indicator_of_notMem hw,add_zero]
          have hg : goodStart (decayWidth η (j+1)) (T.U (j+1) ω) := by
            by_contra hg
            exact hw (mem_iUnion.mpr ⟨j+1,mem_iUnion.mpr ⟨Finset.mem_range.mpr (by omega),hg⟩⟩)
          exact any_stage_spend_bound (T.A j ω) (T.U (j+1) ω) (T.order j ω)
            _ hp (fun o ho => T.priceCheap j hj ω o ho)
            (hδ (j+1)) hg
      _ ≤ _ := by
        rw [integral_add hE hI,integral_const_mul,integral_indicator T.bad_meas,integral_const]
        simp only [smul_eq_mul,measureReal_restrict_apply_univ]
        exact add_le_add_left (by
          rw [mul_comm (n:ℝ) P]
          exact mul_le_mul_of_nonneg_right hP (by positivity)) _
  have hEnd : (∫ ω, stageSpend ⊥ (T.A J ω) (T.endOrder ω) ∂μ) ≤ R J := by
    apply integral_mono T.endIntegrable (T.residualIntegrable J le_rfl)
    intro ω
    simpa [residual] using stage_cost_from_residual (⊥ : SimpleGraph (Fin n)) (T.A J ω)
      (T.endOrder ω) 1 zero_le_one (fun o ho => Or.inl (T.endPrice ω o ho))
  let Rcap (j) := if j≤J then R j else 0
  have hRp (j) : 0≤R j := integral_nonneg (fun _ => residual_nonneg _)
  have hRc (j) : 0≤Rcap j := by unfold Rcap; split <;> first | exact hRp _ | exact le_rfl
  have hP' : 0≤P := by unfold P; positivity
  have hRec : ∀ j, Rcap (j+1) ≤ (2*q)*Rcap j+n*P := by
    intro j
    by_cases hj : j<J
    · have hj' : j+1≤J := by omega
      simpa [Rcap,hj.le,hj'] using hRM j hj
    · have hj' : ¬j+1≤J := by omega
      change (if j+1≤J then _ else _) ≤ _
      rw [if_neg hj']
      exact add_nonneg (mul_nonneg (by positivity) (hRc j)) (by positivity)
  have hzero : Rcap 0=R 0 := by simp [Rcap]
  have hlast : Rcap J=R J := by simp [Rcap]
  have htail := residual_bound Rcap (show 0≤2*q by positivity) (show 2*q<1 by linarith)
    (show 0≤(n:ℝ)*P by positivity) hRec J
  rw [hzero,hlast] at htail
  have hbudget := budget_stage_sum Rcap (q:=2*q) (E:=(n:ℝ)*P) (n:=(n:ℝ)) (η:=η) (b:=b) J
    (by positivity) (by linarith) (by positivity) hη (by exact_mod_cast (show 0<n by omega))
    hb.le (hRc 0) hRec
  rw [hzero,show (2:ℝ)*(2*q)=4*q by ring] at hbudget
  have hsum : (∑ j ∈ Finset.range J, ∫ ω, stageSpend (T.U (j+1) ω) (T.A j ω) (T.order j ω) ∂μ) ≤
      (∑ j ∈ Finset.range J, b*Rcap j/(n*η/2^j)) + J*n*P := by
    have hconst : (∑ _j ∈ Finset.range J, (n:ℝ)*P) = (J:ℝ)*n*P := by
      simp [mul_assoc]
    rw [← hconst, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hh := hSpend j hj'
    have hw : Rcap j = R j := if_pos hj'.le
    rw [hw]
    have heq : b*R j/(n*η/2^j) = stagePrice n η q j * R j := by
      unfold stagePrice decayWidth b
      have hn' : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
      field_simp [hn',hη.ne']
    rw [heq]
    exact hh
  dsimp only
  have hstageIntegrable : Integrable
      (fun ω => ∑ j ∈ Finset.range J, stageSpend (T.U (j+1) ω) (T.A j ω) (T.order j ω)) μ :=
    integrable_finset_sum _ fun j hj => T.spendIntegrable j (Finset.mem_range.mp hj)
  rw [integral_add hstageIntegrable T.endIntegrable,
      integral_finset_sum _ (fun j hj => T.spendIntegrable j (Finset.mem_range.mp hj))]
  change _ ≤ b*R 0/(n*η*(1-4*q)) + (b*((n:ℝ)*P)/(n*η*(1-2*q)))*((2:ℝ)^J-1) +
    J*n*P + (2*q)^J*R 0 + n*P/(1-2*q)
  linarith only [hsum,hbudget,hEnd,htail]

end AABRepair
