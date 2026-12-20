import FermionicRecovery.LiteralKeptLostPhysicalStates
import FermionicRecovery.PhysicalDeficitFisher
import FermionicRecovery.ActualMinimumSlackFisher

/-!
# The actual deficit root of the literal kept state
Both squares of each genuinely lost complex state are retained in the
finite Hilbert-fiber root, and the exact scalar slack is added as an
actual first component. This is exactly target density minus literal
kept density on physical Lebesgue volume; it is not a supplied identity.
-/
open MeasureTheory Set Filter Function
open scoped BigOperators ContDiff Topology
namespace FermionicRecovery
open FermionicCompactness FermionicReservoir
set_option maxHeartbeats 1650000

variable {d n : ℕ}

noncomputable def actualFiniteLostComponents
    (δ ε : ℝ) (a b : PhysicalPoint d → ℝ) (ψ : PhysicalConfig d n → ℂ)
    (l : Fin (Fintype.card (Fin (n+1) × Fin 2))) (X : PhysicalConfig d n) : ℝ :=
  let p := (Fintype.equivFin (Fin (n+1) × Fin 2)).symm l
  Fin.cases (literalPhysicalLost δ ε a b ψ p.1.val X).re
    (fun _ => (literalPhysicalLost δ ε a b ψ p.1.val X).im) p.2

theorem actualFiniteLostComponents_label
    (δ ε : ℝ) (a b : PhysicalPoint d → ℝ) (ψ : PhysicalConfig d n → ℂ)
    (j : Fin (n+1)) (i : Fin 2) (X : PhysicalConfig d n) :
    actualFiniteLostComponents δ ε a b ψ (Fintype.equivFin (Fin (n+1) × Fin 2) (j,i)) X =
      Fin.cases (literalPhysicalLost δ ε a b ψ j.val X).re
        (fun _ => (literalPhysicalLost δ ε a b ψ j.val X).im) i := by
  simp only [actualFiniteLostComponents,Equiv.symm_apply_apply]

theorem actualFiniteLostComponents_zero
    (δ ε : ℝ) (a b : PhysicalPoint d → ℝ) (ψ : PhysicalConfig d n → ℂ) (j : Fin (n+1)) :
    actualFiniteLostComponents δ ε a b ψ (Fintype.equivFin (Fin (n+1) × Fin 2) (j,0)) =
      (fun X => (literalPhysicalLost δ ε a b ψ j.val X).re) := by
  funext X
  simpa only [Fin.cases_zero] using actualFiniteLostComponents_label δ ε a b ψ j 0 X

theorem actualFiniteLostComponents_succ
    (δ ε : ℝ) (a b : PhysicalPoint d → ℝ) (ψ : PhysicalConfig d n → ℂ) (j : Fin (n+1)) (i : Fin 1) :
    actualFiniteLostComponents δ ε a b ψ (Fintype.equivFin (Fin (n+1) × Fin 2) (j,i.succ)) =
      (fun X => (literalPhysicalLost δ ε a b ψ j.val X).im) := by
  funext X
  simpa only [Fin.cases_succ] using actualFiniteLostComponents_label δ ε a b ψ j i.succ X

theorem actualFiniteLostComponents_one
    (δ ε : ℝ) (a b : PhysicalPoint d → ℝ) (ψ : PhysicalConfig d n → ℂ) (j : Fin (n+1)) :
    actualFiniteLostComponents δ ε a b ψ (Fintype.equivFin (Fin (n+1) × Fin 2) (j,1)) =
      (fun X => (literalPhysicalLost δ ε a b ψ j.val X).im) := by
  have hOne : (1:Fin 2) = (0:Fin 1).succ := by decide
  rw [hOne]
  exact actualFiniteLostComponents_succ δ ε a b ψ j 0

noncomputable def literalPhysicalDeficitRoot
    (δ ε : ℝ) (a b : PhysicalPoint d → ℝ) (ψ : PhysicalConfig d n → ℂ)
    (x : PhysicalPoint d) : ℝ :=
  actualPhysicalDeficitRoot (fun y => minimumSlackRoot ε (a y) (b y))
    (actualFiniteLostComponents δ ε a b ψ) x

private theorem actual_gate_lists_measurable
    (δ ε : ℝ) (a b : PhysicalPoint d → ℝ) (ha : Measurable a) (hb : Measurable b)
    (j : ℕ) :
    Measurable (literalKeepGateList (n := n) δ ε a b j) ∧
      Measurable (literalLostGateList (n := n) δ ε a b j) := by
  have hM : Measurable (fun x => minimumKeep ε (a x) (b x)) :=
    measurable_const.mul (measurable_const.sub (actual_minimum_defect_ratio_measurable ha hb))
  have hZ : Measurable (fun x => minimumLost ε (a x) (b x)) :=
    Real.continuous_sqrt.measurable.comp (measurable_const.sub (hM.pow_const 2))
  by_cases h : j<n+1
  · have hKeep :
        literalKeepGateList (n := n) δ ε a b j = fun X =>
          Fin.cases (rationalCollisionKeep δ X)
            (fun i => minimumKeep ε (a (X i.succ)) (b (X i.succ))) (⟨j,h⟩ : Fin (n+1)) := by
      funext X
      simp only [literalKeepGateList,dif_pos h]
    have hLost :
        literalLostGateList (n := n) δ ε a b j = fun X =>
          Fin.cases (rationalCollisionLost δ X)
            (fun i => minimumLost ε (a (X i.succ)) (b (X i.succ))) (⟨j,h⟩ : Fin (n+1)) := by
      funext X
      simp only [literalLostGateList,dif_pos h]
    rw [hKeep,hLost]
    generalize (⟨j,h⟩ : Fin (n+1)) = k
    refine Fin.cases ?_ (fun i => ?_) k
    · exact ⟨(rationalCollision_gates_smooth δ).1.continuous.measurable,
        (rationalCollision_gates_smooth δ).2.continuous.measurable⟩
    · exact ⟨hM.comp (measurable_pi_apply _), hZ.comp (measurable_pi_apply _)⟩
  · have hKeep : literalKeepGateList (n := n) δ ε a b j = (fun _ => 1) := by
      funext X
      simp only [literalKeepGateList,dif_neg h]
    have hLost : literalLostGateList (n := n) δ ε a b j = (fun _ => 0) := by
      funext X
      simp only [literalLostGateList,dif_neg h]
    rw [hKeep,hLost]
    exact ⟨measurable_const,measurable_const⟩

theorem literal_physical_kept_lost_measurable
    (δ ε : ℝ) (a b : PhysicalPoint d → ℝ) (ψ : PhysicalConfig d n → ℂ)
    (ha : Measurable a) (hb : Measurable b) (hψ : Measurable ψ) :
    Measurable (literalPhysicalKept δ ε a b ψ) ∧
    ∀ j, Measurable (literalPhysicalLost δ ε a b ψ j) := by
  have hM : Measurable (fun x => minimumKeep ε (a x) (b x)) :=
    measurable_const.mul (measurable_const.sub (actual_minimum_defect_ratio_measurable ha hb))
  constructor
  · unfold literalPhysicalKept
    exact (Complex.continuous_ofReal.measurable.comp
      ((rationalCollision_gates_smooth δ).1.continuous.measurable.mul
        (Finset.measurable_prod _ (fun j _ => hM.comp (measurable_pi_apply j))))).mul hψ
  · intro j
    unfold literalPhysicalLost
    exact (Complex.continuous_ofReal.measurable.comp
      (((measurable_const.mul (hM.comp (measurable_pi_apply 0))).mul
        (Finset.measurable_prod _ (fun k _ => (actual_gate_lists_measurable δ ε a b ha hb k).1))).mul
        (actual_gate_lists_measurable δ ε a b ha hb j).2)).mul hψ

theorem literal_physical_deficit_exact_at_target
    (δ : ℝ) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (a b : PhysicalPoint d → ℝ) (ψ : PhysicalConfig d n → ℂ)
    (ha : Measurable a) (hb : Measurable b) (hψ : Measurable ψ)
    (ha₀ : ∀ x, 0 ≤ a x) (hb₀ : ∀ x, 0 ≤ b x)
    (hb₂ : Integrable (fun x => b x^2) volume)
    (hI : Integrable (complexConfigurationProbability ψ) volume)
    (hρ : actualComplexPhysicalDensity ψ =ᵐ[volume] (fun x => a x^2)) :
    Measurable (literalPhysicalDeficitRoot δ ε a b ψ) ∧
    (∀ x, 0 ≤ literalPhysicalDeficitRoot δ ε a b ψ x) ∧
    Integrable (fun x => (literalPhysicalDeficitRoot δ ε a b ψ x)^2) volume ∧
    Integrable (complexConfigurationProbability (literalPhysicalKept δ ε a b ψ)) volume ∧
    (fun x => actualComplexPhysicalDensity (literalPhysicalKept δ ε a b ψ) x+
      (literalPhysicalDeficitRoot δ ε a b ψ x)^2) =ᵐ[volume] fun x => b x^2 := by
  classical
  let P := complexConfigurationProbability ψ
  let Z := literalPhysicalKept δ ε a b ψ
  let L := literalPhysicalLost δ ε a b ψ
  let F := actualFiniteLostComponents δ ε a b ψ
  let D (x : PhysicalPoint d) := minimumSlackRoot ε (a x) (b x)
  let M (x : PhysicalPoint d) := minimumKeep ε (a x) (b x)
  let N : ℝ := ((n+1:ℕ):ℝ)
  have hN : 0 < N := by dsimp [N]; positivity
  have hM := literal_physical_kept_lost_measurable δ ε a b ψ ha hb hψ
  have hMs (x : PhysicalPoint d) : M x^2 ≤ 1 := by
    have h := literal_minimum_mask_square_identities hε hε₁ (ha₀ x) (hb₀ x)
    linarith only [h.1,sq_nonneg (minimumLost ε (a x) (b x))]
  have hId (X : PhysicalConfig d n) :
      N*Complex.normSq (Z X)+∑ j ∈ Finset.range (n+1), Complex.normSq (L j X) =
      N*(M (X 0))^2*P X :=
    literal_physical_kept_probability_and_lost_fiber_sum δ hε hε₁ a b ha₀ hb₀ ψ X
  have hTot (X : PhysicalConfig d n) : N*(M (X 0))^2*P X ≤ N*P X := by
    simp only [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (hMs (X 0))
      (Complex.normSq_nonneg _)).trans_eq (one_mul _)) hN.le
  have hLI (j : Fin (n+1)) : Integrable (fun X => Complex.normSq (L j.val X)) volume := by
    apply (hI.const_mul N).mono'
      (Complex.continuous_normSq.measurable.comp (hM.2 j)).aestronglyMeasurable
    exact Eventually.of_forall fun X => by
      change ‖Complex.normSq (L j.val X)‖ ≤ N*P X
      rw [Real.norm_of_nonneg (Complex.normSq_nonneg (L j.val X))]
      have hV : Complex.normSq (L j.val X) ≤
          ∑ i ∈ Finset.range (n+1), Complex.normSq (L i X) :=
        Finset.single_le_sum (fun i _ => Complex.normSq_nonneg (L i X)) (Finset.mem_range.mpr j.isLt)
      exact hV.trans ((le_add_of_nonneg_left (mul_nonneg hN.le (Complex.normSq_nonneg _))).trans
        ((hId X).le.trans (hTot X)))
  have hZI : Integrable (complexConfigurationProbability Z) volume := by
    apply hI.mono' (Complex.continuous_normSq.measurable.comp hM.1).aestronglyMeasurable
    exact Eventually.of_forall fun X => by
      change ‖Complex.normSq (Z X)‖ ≤ P X
      rw [Real.norm_of_nonneg (Complex.normSq_nonneg _)]
      have hS : 0 ≤ ∑ i ∈ Finset.range (n+1), Complex.normSq (L i X) :=
        Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
      have hB := (le_add_of_nonneg_right hS).trans ((hId X).le.trans (hTot X))
      exact le_of_not_gt (fun hh => (not_lt_of_ge hB) (mul_lt_mul_of_pos_left hh hN))
  have hDM : Measurable D :=
    hb.mul (Real.continuous_sqrt.measurable.comp (measurable_const.add
      (measurable_const.mul ((measurable_const.mul (actual_minimum_defect_ratio_measurable hb ha)).sub
        ((actual_minimum_defect_ratio_measurable hb ha).pow_const 2)))))
  have hD₂ : Integrable (fun x => D x^2) volume := by
    apply hb₂.mono' (hDM.pow_const 2).aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h := (literal_minimum_mask_square_identities hε hε₁ (ha₀ x) (hb₀ x)).2.2.2.2.2.2
      exact (sq_le_sq₀ h.1 (hb₀ x)).mpr h.2
  let e := Fintype.equivFin (Fin (n+1) × Fin 2)
  have hFzero (j : Fin (n+1)) :
      F (e (j,0)) = fun X => (L j.val X).re :=
    actualFiniteLostComponents_zero δ ε a b ψ j
  have hFsucc (j : Fin (n+1)) (i : Fin 1) :
      F (e (j,i.succ)) = fun X => (L j.val X).im :=
    actualFiniteLostComponents_succ δ ε a b ψ j i
  have hFone (j : Fin (n+1)) :
      F (e (j,1)) = fun X => (L j.val X).im :=
    actualFiniteLostComponents_one δ ε a b ψ j
  have hFM (l : Fin (Fintype.card (Fin (n+1) × Fin 2))) : Measurable (F l) := by
    obtain ⟨⟨j,c⟩,rfl⟩ := e.surjective l
    cases c using Fin.cases with
    | zero =>
      rw [hFzero]
      exact Complex.continuous_re.measurable.comp (hM.2 j.val)
    | succ i =>
      rw [hFsucc]
      exact Complex.continuous_im.measurable.comp (hM.2 j.val)
  have hF₂ (l : Fin (Fintype.card (Fin (n+1) × Fin 2))) : Integrable (fun X => (F l X)^2) volume := by
    obtain ⟨⟨j,c⟩,rfl⟩ := e.surjective l
    apply (hLI j).mono' ((hFM _).pow_const 2).aestronglyMeasurable
    exact Eventually.of_forall fun X => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      change (F (e (j,c)) X)^2 ≤ Complex.normSq (L j.val X)
      cases c using Fin.cases with
      | zero =>
        rw [hFzero]
        exact (component_squares_le_complexProbability (L j.val X)).1
      | succ i =>
        rw [hFsucc]
        exact (component_squares_le_complexProbability (L j.val X)).2
  let T : (PhysicalPoint d × (Fin n → PhysicalPoint d)) ≃ᵐ PhysicalConfig d n :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => PhysicalPoint d) 0).symm
  let ν : Measure (Fin n → PhysicalPoint d) := volume
  have hT : MeasurePreserving T (volume.prod ν) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => PhysicalPoint d) 0).symm _
  have hTX (z : PhysicalPoint d × (Fin n → PhysicalPoint d)) : T z = Fin.cons z.1 z.2 := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j <;> simp [T,MeasurableEquiv.piFinSuccAbove]
  have hFP (x : PhysicalPoint d) (y : Fin n → PhysicalPoint d) :
      (∑ j, (F j (Fin.cons x y))^2) =
        ∑ j ∈ Finset.range (n+1), Complex.normSq (L j (Fin.cons x y)) := by
    rw [← Equiv.sum_comp e (fun j => (F j (Fin.cons x y))^2),Fintype.sum_prod_type,
      ← Fin.sum_univ_eq_sum_range (fun j : ℕ => Complex.normSq (L j (Fin.cons x y)))]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Fin.sum_univ_two,Function.comp_apply,hFzero,hFone,Complex.normSq_apply,pow_two]
  have hFI : ∀ᵐ x : PhysicalPoint d ∂volume, ∀ j, Integrable (fun y => (F j (Fin.cons x y))^2) ν := by
    apply ae_all_iff.mpr
    intro j
    have h := (hT.integrable_comp_of_integrable (hF₂ j)).prod_right_ae
    simpa only [Function.comp_apply,hTX] using h
  have hZI' : ∀ᵐ x : PhysicalPoint d ∂volume,
      Integrable (fun y => Complex.normSq (Z (Fin.cons x y))) ν := by
    simpa only [Function.comp_apply,hTX,complexConfigurationProbability] using
      (hT.integrable_comp_of_integrable hZI).prod_right_ae
  obtain ⟨r,hrM,hr₀,hr₂⟩ : ∃ r : PhysicalPoint d → ℝ, r = actualPhysicalDeficitRoot D F ∧
      Measurable r ∧ (∀ x, 0 ≤ r x) ∧ Integrable (fun x => r x^2) volume := by
    refine ⟨actualPhysicalDeficitRoot D F,rfl,?_,fun x => norm_nonneg _,?_⟩
    · change Measurable (actualDeficitRoot ν D (fun j => F j ∘ T))
      exact actualDeficitRoot_measurable ν D _ hDM (fun j => (hFM j).comp T.measurable)
    · change Integrable (fun x => (actualDeficitRoot ν D (fun j => F j ∘ T) x)^2) volume
      exact actualDeficitRoot_sq_integrable volume ν D _ hD₂ (fun j =>
        hT.integrable_comp_of_integrable (hF₂ j))
  rcases hrM with rfl
  refine ⟨hr₀,hr₂.1,hr₂.2,hZI,?_⟩
  filter_upwards [hρ,hFI,hZI'] with x hx hFx hZx
  rw [show literalPhysicalDeficitRoot δ ε a b ψ x = actualPhysicalDeficitRoot D F x from rfl,
    actualPhysicalDeficitRoot_sq]
  have hMove :
      N*(∫ y, Complex.normSq (Z (Fin.cons x y)) ∂ν)+(∑ j, ∫ y, (F j (Fin.cons x y))^2 ∂ν) =
      M x^2*(N*∫ y, P (Fin.cons x y) ∂ν) := by
    rw [← integral_finset_sum _ (fun j _ => hFx j),← integral_const_mul,
      ← integral_add (hZx.const_mul N) (integrable_finset_sum _ (fun j _ => hFx j)),
      ← integral_const_mul,← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      change N*Complex.normSq (Z (Fin.cons x y))+
          (∑ j, (F j (Fin.cons x y))^2) = M x^2*(N*P (Fin.cons x y))
      rw [hFP x y,hId (Fin.cons x y),Fin.cons_zero]
      ring
  change N*(∫ y, P (Fin.cons x y) ∂ν) = a x^2 at hx
  change N*(∫ y, Complex.normSq (Z (Fin.cons x y)) ∂ν)+
    (D x^2+∑ j, ∫ y, (F j (Fin.cons x y))^2 ∂ν) = b x^2
  rw [hx] at hMove
  have hD := (literal_minimum_mask_square_identities hε hε₁ (ha₀ x) (hb₀ x)).2.1
  change D x^2 + M x^2 * a x^2 = b x^2 at hD
  linarith only [hMove,hD]

end FermionicRecovery
