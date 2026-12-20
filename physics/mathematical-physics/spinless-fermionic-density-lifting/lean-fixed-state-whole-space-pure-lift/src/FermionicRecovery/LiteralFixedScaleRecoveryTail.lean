import FermionicRecovery.LiteralLostDeficitKineticCost
import FermionicRecovery.ActualScalarSlackStrongH1
import FermionicRecovery.LiteralRecoveryFromActualSmallSeeds
import FermionicRecovery.ActualMaskReferenceScale

/-!
# The actual fixed-scale small-seed tail, with explicit reference charge
All seed data come from the literal kept/lost masks, scalar slack and
exact finite physical Fisher root. The reference charge is evaluated
before choosing ε or δ; eventually every original target density
receives a seed, not only a preselected subsequence.
-/
open MeasureTheory Filter Set Function
open scoped Topology BigOperators ContDiff
namespace FermionicRecovery
open FermionicCompactness FermionicReservoir
set_option maxHeartbeats 1900000

structure LiteralRecoveryRootFamily (d n : ℕ) where
  a : PhysicalPoint d → ℝ
  b : ℕ → PhysicalPoint d → ℝ
  da : Fin (d+1) → PhysicalPoint d → ℝ
  db : ℕ → Fin (d+1) → PhysicalPoint d → ℝ
  aM : Measurable a
  bM : ∀ k, Measurable (b k)
  a₀ : ∀ x, 0 ≤ a x
  b₀ : ∀ k x, 0 ≤ b k x
  a₂ : Integrable (fun x => a x^2) volume
  b₂ : ∀ k, Integrable (fun x => (b k x)^2) volume
  daM : ∀ i, Measurable (da i)
  dbM : ∀ k i, Measurable (db k i)
  da₂ : ∀ i, Integrable (fun x => (da i x)^2) volume
  db₂ : ∀ k i, Integrable (fun x => (db k i x)^2) volume
  ax : ∀ i, IsWeakEuclidCoordDerivative i a (da i)
  bx : ∀ k i, IsWeakEuclidCoordDerivative i (b k) (db k i)
  m : ∀ k, (∫ x, (b k x)^2) = ((n+1:ℕ):ℝ)
  L : Tendsto (fun k => ∫ x, (b k x-a x)^2) atTop (𝓝 0)
  H : ∀ i, Tendsto (fun k => ∫ x, (db k i x-da i x)^2) atTop (𝓝 0)

variable {d n : ℕ}

noncomputable def exactScalarReservoirCharge
    (δ : ℝ) (a : PhysicalPoint d → ℝ) (q : Fin (d+1) → PhysicalPoint d → ℝ) : ℝ :=
  (∑ i, ∫ x, (q i x)^2)+(δ^2)⁻¹*(∫ x, a x^2)

theorem actual_scalar_L2_square_energy_tendsto
    (a : ℕ → PhysicalPoint d → ℝ) (b : PhysicalPoint d → ℝ)
    (ha : ∀ k, MemLp (a k) 2 volume) (hb : MemLp b 2 volume)
    (hS : Tendsto (fun k => ∫ x, (a k x-b x)^2) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, (a k x)^2) atTop (𝓝 (∫ x, b x^2)) := by
  have h := strong_real_L2_from_actual_square_difference a b ha hb hS
  simpa only [actual_realL2_norm_sq] using (h.norm.pow 2)

/-- The scalar slack converges to the actual rescaled reference reservoir
charge. Both mass and each coordinate energy come from strong L², so no
Fisher-continuity hypothesis is added to the physical seed theorem. -/
theorem literal_scalar_reservoir_charge_of_strong_slack
    (δ ε : ℝ) (hε : 0 ≤ ε)
    (D : ℕ → PhysicalPoint d → ℝ) (g : ℕ → Fin (d+1) → PhysicalPoint d → ℝ)
    (a : PhysicalPoint d → ℝ) (da : Fin (d+1) → PhysicalPoint d → ℝ)
    (hD : ∀ k, MemLp (D k) 2 volume) (ha : MemLp a 2 volume)
    (hg : ∀ k i, MemLp (g k i) 2 volume) (hda : ∀ i, MemLp (da i) 2 volume)
    (hMass : Tendsto (fun k => ∫ x, (D k x-√ε*a x)^2) atTop (𝓝 0))
    (hKin : ∀ i, Tendsto (fun k => ∫ x, (g k i x-√ε*da i x)^2) atTop (𝓝 0)) :
    Tendsto (fun k => exactScalarReservoirCharge δ (D k) (g k)) atTop
      (𝓝 (ε*exactScalarReservoirCharge δ a da)) := by
  have hInt (u : PhysicalPoint d → ℝ) : (∫ x, (√ε*u x)^2) = ε*(∫ x, u x^2) := by
    simp only [mul_pow,Real.sq_sqrt hε,integral_const_mul]
  have hM := actual_scalar_L2_square_energy_tendsto D (fun x => √ε*a x)
    hD (ha.const_smul (√ε)) hMass
  rw [hInt a] at hM
  have hG (i : Fin (d+1)) : Tendsto (fun k => ∫ x, (g k i x)^2) atTop
      (𝓝 (ε*(∫ x, (da i x)^2))) := by
    have h := actual_scalar_L2_square_energy_tendsto (fun k => g k i) (fun x => √ε*da i x)
      (fun k => hg k i) ((hda i).const_smul (√ε)) (hKin i)
    simpa only [hInt (da i)] using h
  have hSum := tendsto_finset_sum Finset.univ (fun i _ => hG i)
  have h := hSum.add (hM.const_mul ((δ^2)⁻¹))
  have hRef :
      (∑ i, ε*(∫ x, (da i x)^2))+(δ^2)⁻¹*(ε*(∫ x, a x^2)) =
        ε*exactScalarReservoirCharge δ a da := by
    rw [← Finset.mul_sum]
    unfold exactScalarReservoirCharge
    ring
  simpa only [hRef,exactScalarReservoirCharge] using h

noncomputable def literal_fixed_scale_recovery_reference_charge
    (F : LiteralRecoveryRootFamily d n) (δ ε : ℝ)
    (ψ Q S : PhysicalConfig d n → ℂ) (q qQ qS : PhysicalAxis d n → PhysicalConfig d n → ℂ) :=
  let C := ∏ _ : Fin (n+1), √(1-ε)
  let Cj (j : Fin (n+1)) := √((n+1:ℕ):ℝ)*(∏ l, equalRootMask (actualLostBodyKind j l) ε)
  4*((C-1)^2*actualPureH1DiffSq Q (fun _ => 0) qQ (fun _ _ => 0)+actualPureH1DiffSq Q ψ qQ q)+
    ε*exactScalarReservoirCharge δ F.a F.da+
    ∑ j, (Cj j)^2 * actualComplexLocalizationH1 δ
      (fun X => if j.val=0 then S X else Q X) (fun p X => if j.val=0 then qS p X else qQ p X)

theorem literal_fixed_scale_physical_seeds_on_a_tail
    (F : LiteralRecoveryRootFamily d n)
    (ψ : PhysicalConfig d n → ℂ) (q : PhysicalAxis d n → PhysicalConfig d n → ℂ)
    (hψ : ActualComplexStateWeakData ψ q) (hPerm : complexSpinlessAntisymmetric ψ)
    (hρ : actualComplexPhysicalDensity ψ =ᵐ[volume] (fun x => F.a x^2))
    {δ ε : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (qQ qS : PhysicalAxis d n → PhysicalConfig d n → ℂ)
    (hQ : ActualComplexStateWeakData (fun X => (rationalCollisionKeep δ X:ℂ)*ψ X) qQ)
    (hS : ActualComplexStateWeakData (fun X => (rationalCollisionLost δ X:ℂ)*ψ X) qS)
    (η : ℝ)
    (hη : literal_fixed_scale_recovery_reference_charge F δ ε ψ
      (fun X => (rationalCollisionKeep δ X:ℂ)*ψ X) (fun X => (rationalCollisionLost δ X:ℂ)*ψ X)
      q qQ qS < η) :
    ∀ᶠ k in atTop, Nonempty (ActualPhysicalRecoverySeed (F.b k) ψ q η) := by
  let Q (X : PhysicalConfig d n) := (rationalCollisionKeep δ X:ℂ)*ψ X
  let S (X : PhysicalConfig d n) := (rationalCollisionLost δ X:ℂ)*ψ X
  let K (k : ℕ) := literalPhysicalKept δ ε F.a (F.b k) ψ
  let L (k : ℕ) (j : Fin (n+1)) := literalPhysicalLost δ ε F.a (F.b k) ψ j.val
  let C := ∏ _ : Fin (n+1), √(1-ε)
  let Cj (j : Fin (n+1)) := √((n+1:ℕ):ℝ)*(∏ l, equalRootMask (actualLostBodyKind j l) ε)
  let T (j : Fin (n+1)) (X : PhysicalConfig d n) := if j.val=0 then S X else Q X
  let qT (j : Fin (n+1)) (p : PhysicalAxis d n) (X : PhysicalConfig d n) :=
    if j.val=0 then qS p X else qQ p X
  let D (k : ℕ) (x : PhysicalPoint d) := minimumSlackRoot ε (F.a x) (F.b k x)
  have hAnchor := literal_kept_lost_actual_fixed_scale_limits ψ hψ.2.1 hPerm δ qQ qS hQ hS
    F.a F.b F.da F.db F.aM F.bM F.a₀ F.b₀ F.a₂ F.b₂ F.daM F.dbM F.da₂ F.db₂ F.ax F.bx hρ F.L F.H hε hε₁
  obtain ⟨gK,hgK,hKT,gL,hgL,hLT⟩ := hAnchor
  have hScalar (i : Fin (d+1)) := literal_scalar_slack_fixed_scale_strongH1_axis hε hε₁ i F.a
    (F.da i) F.b (fun k => F.db k i) F.aM (F.daM i) F.bM (fun k => F.dbM k i)
    F.a₀ F.b₀ F.a₂ (F.da₂ i) F.b₂ (fun k => F.db₂ k i) (F.ax i) (fun k => F.bx k i) F.L (F.H i)
  choose dI hdI hdT using (fun i => (hScalar i).2)
  let gD (k : ℕ) (i : Fin (d+1)) := dI i k
  have hDM (k : ℕ) : Measurable (D k) :=
    (F.bM k).mul (Real.continuous_sqrt.measurable.comp (measurable_const.add
      (measurable_const.mul ((measurable_const.mul
      (actual_minimum_defect_ratio_measurable (F.bM k) F.aM)).sub
      ((actual_minimum_defect_ratio_measurable (F.bM k) F.aM).pow_const 2)))))
  have hD₂ (k : ℕ) : Integrable (fun x => (D k x)^2) volume := by
    apply (F.b₂ k).mono' ((hDM k).pow_const 2).aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h := (literal_minimum_mask_square_identities hε hε₁ (F.a₀ x) (F.b₀ k x)).2.2.2.2.2.2
      exact (sq_le_sq₀ h.1 (F.b₀ k x)).mpr h.2
  have hIX (k : ℕ) : ∃ g : Fin (d+1) → PhysicalPoint d → ℝ,
      Measurable (literalPhysicalDeficitRoot δ ε F.a (F.b k) ψ ∘ (axisSplit d).symm) ∧
      (∀ x, 0 ≤ literalPhysicalDeficitRoot δ ε F.a (F.b k) ψ ((axisSplit d).symm x)) ∧
      Integrable (fun x => (literalPhysicalDeficitRoot δ ε F.a (F.b k) ψ ((axisSplit d).symm x))^2) (AxisCellVolume d) ∧
      (∀ i, Measurable (g i) ∧ Integrable (fun x => (g i x)^2) volume ∧
        IsWeakEuclidCoordDerivative i (literalPhysicalDeficitRoot δ ε F.a (F.b k) ψ) (g i)) ∧
      actualRootKineticPlusLocalization δ (literalPhysicalDeficitRoot δ ε F.a (F.b k) ψ ∘ (axisSplit d).symm) g ≤
        exactScalarReservoirCharge δ (D k) (gD k)+∑ j, actualComplexLocalizationH1 δ (L k j) (gL j k) := by
    obtain ⟨hM,hN,hI,g,hg,hB⟩ := literal_physical_lost_deficit_cost δ ε F.a (F.b k) ψ (gD k) (fun j => gL j k)
      (hDM k) (hD₂ k) (fun i => hdI i k) (fun j => hgL j k)
    refine ⟨g,hM,hN,hI,?_,hB⟩
    intro i
    have hBack :
        ((literalPhysicalDeficitRoot δ ε F.a (F.b k) ψ ∘ (axisSplit d).symm) ∘ axisSplit d) =
          literalPhysicalDeficitRoot δ ε F.a (F.b k) ψ := by
      funext x
      simp only [Function.comp_apply,MeasurableEquiv.symm_apply_apply]
    have hi := hg i
    change Measurable (g i) ∧ Integrable (fun x => (g i x)^2) volume ∧
      IsWeakEuclidCoordDerivative i
        ((literalPhysicalDeficitRoot δ ε F.a (F.b k) ψ ∘ (axisSplit d).symm) ∘ axisSplit d) (g i) at hi
    rw [hBack] at hi
    exact hi
  choose gB hBM hBN hB₂ hgB hBCost using hIX
  have hDC : Tendsto (fun k => exactScalarReservoirCharge δ (D k) (gD k)) atTop
      (𝓝 (ε*exactScalarReservoirCharge δ F.a F.da)) :=
    literal_scalar_reservoir_charge_of_strong_slack δ ε hε.le D gD F.a F.da
      (fun k => (memLp_two_iff_integrable_sq (hDM k).aestronglyMeasurable).mpr (hD₂ k))
      ((memLp_two_iff_integrable_sq F.aM.aestronglyMeasurable).mpr F.a₂)
      (fun k i => (memLp_two_iff_integrable_sq (hdI i k).1.aestronglyMeasurable).mpr (hdI i k).2.1)
      (fun i => (memLp_two_iff_integrable_sq (F.daM i).aestronglyMeasurable).mpr (F.da₂ i))
      (hScalar 0).1 hdT
  have hT (j : Fin (n+1)) : ActualComplexStateWeakData (T j) (qT j) := by
    by_cases hj : j.val=0
    · simpa only [T,qT,hj,if_true] using hS
    · simpa only [T,qT,if_neg hj] using hQ
  have hLC (j : Fin (n+1)) : Tendsto (fun k => actualComplexLocalizationH1 δ (L k j) (gL j k))
      atTop (𝓝 ((Cj j)^2*actualComplexLocalizationH1 δ (T j) (qT j))) := by
    have hW := literal_actual_state_weak_data_scale (Cj j) (T j) (qT j) (hT j)
    have h := literal_actual_localization_H1_cost_converges δ (fun k => L k j) (gL j)
      (fun X => (Cj j:ℂ)*T j X) (fun p X => (Cj j:ℂ)*qT j p X)
      (fun k => actual_complex_power_memLp _ (hgL j k).1 (hgL j k).2.1)
      (actual_complex_power_memLp _ hW.1 hW.2.1)
      (fun k p => actual_complex_power_memLp _ ((hgL j k).2.2 p).1 ((hgL j k).2.2 p).2.1)
      (fun p => actual_complex_power_memLp _ (hW.2.2 p).1 (hW.2.2 p).2.1)
      (hLT j)
    simpa only [actualComplexLocalizationH1_real_scale] using h
  let B0 := 4*((C-1)^2*actualPureH1DiffSq Q (fun _ => 0) qQ (fun _ _ => 0)+actualPureH1DiffSq Q ψ qQ q)
  have hE (k : ℕ) : actualPureH1DiffSq (K k) ψ (gK k) q ≤
      2*actualPureH1DiffSq (K k) (fun X => (C:ℂ)*Q X) (gK k) (fun p X => (C:ℂ)*qQ p X)+B0 := by
    let V (X : PhysicalConfig d n) := (C:ℂ)*Q X
    let vQ (p : PhysicalAxis d n) (X : PhysicalConfig d n) := (C:ℂ)*qQ p X
    have hV : ActualComplexStateWeakData V vQ := literal_actual_state_weak_data_scale C Q qQ hQ
    have hVQ (p : PhysicalAxis d n) := actual_complex_power_memLp _ (hV.2.2 p).1 (hV.2.2 p).2.1
    have hQQ (p : PhysicalAxis d n) := actual_complex_power_memLp _ (hQ.2.2 p).1 (hQ.2.2 p).2.1
    have hψQ (p : PhysicalAxis d n) := actual_complex_power_memLp _ (hψ.2.2 p).1 (hψ.2.2 p).2.1
    have hv := actual_complex_power_memLp _ hV.1 hV.2.1
    have hq0 := actual_complex_power_memLp _ hQ.1 hQ.2.1
    have hψ0 := actual_complex_power_memLp _ hψ.1 hψ.2.1
    have hOne := actualPureH1DiffSq_triangle (K k) V ψ (gK k) vQ q
      (actual_complex_power_memLp _ (hgK k).1 (hgK k).2.1) hv hψ0
      (fun p => actual_complex_power_memLp _ ((hgK k).2.2 p).1 ((hgK k).2.2 p).2.1) hVQ hψQ
    have hTwo := actualPureH1DiffSq_triangle V Q ψ vQ qQ q hv hq0 hψ0 hVQ hQQ hψQ
    have hS : actualPureH1DiffSq V Q vQ qQ = (C-1)^2*actualPureH1DiffSq Q (fun _ => 0) qQ (fun _ _ => 0) :=
      literal_real_scaled_state_H1_error C Q qQ
    rw [hS] at hTwo
    change _ ≤ 2*actualPureH1DiffSq (K k) V (gK k) vQ+B0
    unfold B0
    linarith only [hOne,hTwo]
  let Bound (k : ℕ) :=
    2*actualPureH1DiffSq (K k) (fun X => (C:ℂ)*Q X) (gK k) (fun p X => (C:ℂ)*qQ p X)+B0+
      (exactScalarReservoirCharge δ (D k) (gD k)+∑ j, actualComplexLocalizationH1 δ (L k j) (gL j k))
  have hT : Tendsto Bound atTop (𝓝 (literal_fixed_scale_recovery_reference_charge F δ ε ψ Q S q qQ qS)) := by
    have ht := (((hKT.const_mul (2:ℝ)).add_const B0).add
      (hDC.add (tendsto_finset_sum Finset.univ (fun j _ => hLC j))))
    simpa only [Bound,literal_fixed_scale_recovery_reference_charge,B0,C,Cj,T,qT,mul_zero,zero_add,add_assoc] using ht
  filter_upwards [hT.eventually (gt_mem_nhds hη)] with k hk
  let B := literalPhysicalDeficitRoot δ ε F.a (F.b k) ψ ∘ (axisSplit d).symm
  obtain ⟨_,_,_,_,hDensity⟩ := literal_physical_deficit_exact_at_target δ hε hε₁ F.a (F.b k) ψ
    F.aM (F.bM k) hψ.1 F.a₀ (F.b₀ k) (F.b₂ k) hψ.2.1 hρ
  refine ⟨⟨δ,hδ,hδ₁,K k,gK k,(hgK k).1,(hgK k).2.1,
    literal_physical_kept_antisymmetry δ ε F.a (F.b k) ψ hPerm,(hgK k).2.2,
    Eventually.of_forall (fun X hX => literal_physical_kept_zero_on_actual_collision_ball hδ ε F.a (F.b k) ψ X hX),
    B,gB k,hBM k,hBN k,hB₂ k,fun i => (hgB k i).1,fun i => (hgB k i).2.1,?_,?_,?_⟩⟩
  · intro i
    change IsWeakEuclidCoordDerivative i (B ∘ axisSplit d) (gB k i)
    have hBack : B ∘ axisSplit d = literalPhysicalDeficitRoot δ ε F.a (F.b k) ψ := by
      funext x
      simp only [B,Function.comp_apply,MeasurableEquiv.symm_apply_apply]
    rw [hBack]
    exact (hgB k i).2.2
  · simpa only [B,Function.comp_apply,MeasurableEquiv.symm_apply_apply,K] using hDensity
  · exact (add_le_add (hE k) (hBCost k)).trans_lt hk

end FermionicRecovery
