import AABPoissonCompletionGeometry
import AABPoissonCompletionIntensity
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators Interval Topology
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1300000
variable {n : ℕ}

def completionRate (G : SimpleGraph (Fin n)) : ℝ := (4/(n:ℝ))*Fintype.card (CrossEdge G)

def completionMerge (G : SimpleGraph (Fin n)) (e : CrossEdge G) : SimpleGraph (Fin n) :=
  G ⊔ singletonEdge e.val.val.1 e.val.val.2

def normalizedPoissonCompletionCost : ℕ → SimpleGraph (Fin n) → ℝ
  | 0,_ => 0
  | b+1,G =>
      (∑ e : CrossEdge G, ∫ s, ∫ w, Real.exp s *
        ((4/(n:ℝ))*w + normalizedPoissonCompletionCost b (completionMerge G e)) ∂unitUniform
          ∂expMeasure (completionRate G)) / Fintype.card (CrossEdge G)

theorem unitUniform_integrable_value : Integrable id unitUniform := by
  apply Integrable.of_bound measurable_id.aestronglyMeasurable 1
  filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Icc
    (s:=Set.Icc (0:ℝ) 1)] with x hx
  rw [id_eq,Real.norm_eq_abs,abs_of_nonneg hx.1]
  exact hx.2

theorem unitUniform_integral_value : (∫ w, w ∂unitUniform) = 1/2 := by
  have h := unitUniform_word_price_integral (q:=1) (by norm_num) (by norm_num)
  have he : (Set.Iic (1:ℝ)).indicator id =ᵐ[unitUniform] id := by
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Icc
      (s:=Set.Icc (0:ℝ) 1)] with x hx
    exact indicator_of_mem (show x ∈ Set.Iic (1:ℝ) from hx.2) id
  rw [integral_congr_ae he] at h
  simpa using h

theorem normalizedPoissonCompletionCost_succ {G : SimpleGraph (Fin n)}
    (b : ℕ) (hRate : 1 < completionRate G) :
    normalizedPoissonCompletionCost (b+1) G =
      (∑ e : CrossEdge G, (completionRate G/(completionRate G-1)) *
        (2/(n:ℝ) + normalizedPoissonCompletionCost b (completionMerge G e))) /
          Fintype.card (CrossEdge G) := by
  rw [normalizedPoissonCompletionCost]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  let C := normalizedPoissonCompletionCost b (completionMerge G e)
  have h (s : ℝ) : (∫ w, Real.exp s * ((4/(n:ℝ))*w+C) ∂unitUniform) =
      Real.exp s * (2/(n:ℝ)+C) := by
    have hi : Integrable (fun x : ℝ => (4/(n:ℝ))*x) unitUniform := unitUniform_integrable_value.const_mul _
    rw [integral_const_mul, integral_add hi (integrable_const C),
      integral_const_mul,unitUniform_integral_value,integral_const]
    have hμ : unitUniform.real Set.univ = 1 := by simp [Measure.real]
    rw [hμ,one_smul]
    congr 1
    ring
  change (∫ s, ∫ w, Real.exp s * ((4/(n:ℝ))*w+C) ∂unitUniform ∂expMeasure (completionRate G)) = _
  simp_rw [h]
  rw [integral_mul_const,expMeasure_exp_moment hRate]

theorem completionRate_lower {G : SimpleGraph (Fin n)} (hn : 0<n) :
    2*((components G - 1:ℕ):ℝ) ≤ completionRate G := by
  have hN : (0:ℝ)<n := by exact_mod_cast hn
  have hC : (n:ℝ)*((components G - 1:ℕ):ℝ) ≤ 2*(Fintype.card (CrossEdge G):ℝ) := by
    exact_mod_cast cross_count_card_lower G
  unfold completionRate
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hN).mpr
  nlinarith only [hC]

theorem exactPoissonPhysicalCompletion_cost {n : ℕ} (hn : 0<n) (b : ℕ)
    (G : SimpleGraph (Fin n)) (hG : components G = b+1) :
    normalizedPoissonCompletionCost b G ≤ 4*(b:ℝ)/n := by
  induction b generalizing G with
  | zero => simp [normalizedPoissonCompletionCost]
  | succ b ih =>
    have hn0 : (0:ℝ)<n := by exact_mod_cast hn
    have hh : components G - 1 = b+1 := by omega
    have hRate := completionRate_lower (G:=G) hn
    rw [hh] at hRate
    have hRate' : 2*((b:ℝ)+1) ≤ completionRate G := by exact_mod_cast hRate
    have hRate1 : 1 < completionRate G := by linarith
    have hc : 0 < (Fintype.card (CrossEdge G):ℝ) := by
      by_contra! hc
      have hv : (Fintype.card (CrossEdge G):ℝ)=0 := le_antisymm hc (Nat.cast_nonneg _)
      have hw : completionRate G=0 := by unfold completionRate; rw [hv,mul_zero]
      linarith
    rw [normalizedPoissonCompletionCost_succ b hRate1]
    apply (div_le_iff₀ hc).mpr
    have H (e : CrossEdge G) :
        (completionRate G/(completionRate G-1)) *
          (2/(n:ℝ)+normalizedPoissonCompletionCost b (completionMerge G e)) ≤ 4*((b:ℝ)+1)/n := by
      have hs := components_crossMerge_exact G e
      have he : components (completionMerge G e)=b+1 := by
        unfold completionMerge
        omega
      have he' := ih _ he
      calc
        _ ≤ (completionRate G/(completionRate G-1)) * (2/(n:ℝ)+4*(b:ℝ)/n) :=
          mul_le_mul_of_nonneg_left (add_le_add_left he' _) (div_nonneg (by linarith) (by linarith))
        _ ≤ _ := by
          have hp : 0 < completionRate G-1 := by linarith
          have heq : completionRate G / (completionRate G - 1) * (2/(n:ℝ)+4*(b:ℝ)/n)
              = ((2+4*(b:ℝ))*completionRate G)/((n:ℝ)*(completionRate G-1)) := by
            field_simp [hn0.ne',hp.ne']
            <;> ring
          rw [heq]
          apply (div_le_div_iff₀ (mul_pos hn0 hp) hn0).mpr
          nlinarith only [mul_le_mul_of_nonneg_left hRate' hn0.le]
    have he := Finset.sum_le_sum (fun e (_ : e ∈ Finset.univ) => H e)
    convert he using 1
    simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_add, mul_comm]

theorem exactPoissonPhysicalCompletion_cost_in_reserve {n : ℕ} (hn : 0<n) {η : ℝ} (hη : 0<η)
    (b : ℕ) (G : SimpleGraph (Fin n)) (hG : components G = b+1) :
    normalizedPoissonCompletionCost b G / η ≤ 4*(b:ℝ)/(n*η) := by
  rw [← div_div]
  exact div_le_div_of_nonneg_right (exactPoissonPhysicalCompletion_cost hn b G hG) hη.le

#print axioms exactPoissonPhysicalCompletion_cost_in_reserve

/-- Physical expected cost under the independent, freshly marked next-race kernel.
The horizon updates to the actual remaining physical time at the next arrival. -/
def poissonCompletionExpectedCost : ℕ → SimpleGraph (Fin n) → ℝ → ℝ
  | 0,_,_ => 0
  | b+1,G,η =>
      (∑ e : CrossEdge G, ∫ s, ∫ w,
        (4/((n:ℝ)*(η*Real.exp (-s))))*w +
          poissonCompletionExpectedCost b (completionMerge G e) (η*Real.exp (-s))
          ∂unitUniform ∂expMeasure (completionRate G)) / Fintype.card (CrossEdge G)

theorem poissonCompletionExpected_normalized {n : ℕ} (b : ℕ) (G : SimpleGraph (Fin n))
    {η : ℝ} (hη : 0<η) :
    poissonCompletionExpectedCost b G η = normalizedPoissonCompletionCost b G / η := by
  induction b generalizing G η with
  | zero => simp [poissonCompletionExpectedCost,normalizedPoissonCompletionCost]
  | succ b ih =>
    rw [poissonCompletionExpectedCost,normalizedPoissonCompletionCost]
    have H (e : CrossEdge G) (s w : ℝ) :
        (4/((n:ℝ)*(η*Real.exp (-s))))*w +
          poissonCompletionExpectedCost b (completionMerge G e) (η*Real.exp (-s)) =
        (Real.exp s * ((4/(n:ℝ))*w + normalizedPoissonCompletionCost b (completionMerge G e)))/η := by
      rw [ih _ (by positivity),Real.exp_neg]
      by_cases hn : n=0
      · simp [hn]
        field_simp [hη.ne',(Real.exp_pos s).ne']
        <;> ring
      · have hN : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
        field_simp [hN,hη.ne',(Real.exp_pos s).ne']
        <;> ring
    simp_rw [H,integral_div]
    rw [← Finset.sum_div]
    rw [div_div,div_div,mul_comm]

theorem poissonCompletionExpected_reserve_bound {n : ℕ} (hn : 0<n) {η : ℝ} (hη : 0<η)
    (b : ℕ) (G : SimpleGraph (Fin n)) (hG : components G = b+1) :
    poissonCompletionExpectedCost b G η ≤ 4*(b:ℝ)/(n*η) := by
  rw [poissonCompletionExpected_normalized b G hη]
  exact exactPoissonPhysicalCompletion_cost_in_reserve hn hη b G hG

inductive PhysicalCompletionPath (n : ℕ) : ℕ → SimpleGraph (Fin n) → Type
  | stop (G) : PhysicalCompletionPath n 0 G
  | merge {b G} (e : CrossEdge G) (s w : ℝ) (hs : 0<s) (hw : w∈Set.Icc 0 1)
      (next : PhysicalCompletionPath n b (completionMerge G e)) :
      PhysicalCompletionPath n (b+1) G

def physicalCompletionFinal {n : ℕ} {b : ℕ} {G : SimpleGraph (Fin n)} :
    PhysicalCompletionPath n b G → SimpleGraph (Fin n)
  | .stop G => G
  | .merge _ _ _ _ _ next => physicalCompletionFinal next

theorem physicalCompletionFinal_components {n : ℕ} {b : ℕ} {G : SimpleGraph (Fin n)}
    (p : PhysicalCompletionPath n b G) (hG : components G = b+1) :
    components (physicalCompletionFinal p) = 1 := by
  induction p with
  | stop G => exact hG
  | @merge b G e s w hs hw next ih =>
    apply ih
    have H := components_crossMerge_exact G e
    change components (completionMerge G e)+1 = _ at H
    omega

theorem physicalCompletionFinal_acyclic {n : ℕ} {b : ℕ} {G : SimpleGraph (Fin n)}
    (p : PhysicalCompletionPath n b G) (hG : G.IsAcyclic) :
    (physicalCompletionFinal p).IsAcyclic := by
  induction p with
  | stop G => exact hG
  | @merge b G e s w hs hw next ih =>
    exact ih (single_intercomponent_forest hG e.prop)

#print axioms poissonCompletionExpected_reserve_bound
#print axioms physicalCompletionFinal_components
#print axioms physicalCompletionFinal_acyclic

def physicalCompletionElapsed {n : ℕ} {b : ℕ} {G : SimpleGraph (Fin n)} :
    PhysicalCompletionPath n b G → ℝ
  | .stop _ => 0
  | .merge _ s _ _ _ next => s + physicalCompletionElapsed next

theorem physicalCompletion_finishes_by_one {n : ℕ} (hn : 0<n) {b : ℕ} {G : SimpleGraph (Fin n)}
    (p : PhysicalCompletionPath n b G) (hG : components G = b+1) (hF : G.IsAcyclic) {η : ℝ}
    (hη : 0<η) :
    (physicalCompletionFinal p).IsTree ∧ (1-η*Real.exp (-(physicalCompletionElapsed p)) : ℝ) < 1 := by
  refine ⟨⟨?_,physicalCompletionFinal_acyclic p hF⟩,?_⟩
  · let Q := physicalCompletionFinal p
    have hQ : Nat.card Q.ConnectedComponent = 1 := physicalCompletionFinal_components p hG
    have hsub := (Nat.card_eq_one_iff_unique.mp hQ).1
    have a : Fin n := ⟨0,hn⟩
    exact (connected_iff_exists_forall_reachable Q).mpr
      ⟨a,fun b => ConnectedComponent.exact (hsub.elim _ _)⟩
  · exact sub_lt_self _ (mul_pos hη (Real.exp_pos _))

#print axioms physicalCompletion_finishes_by_one
