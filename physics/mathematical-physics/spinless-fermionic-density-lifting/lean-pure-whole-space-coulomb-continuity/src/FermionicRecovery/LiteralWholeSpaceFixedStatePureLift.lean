import FermionicRecovery.LiteralFixedScaleRecoveryTail
import FermionicRecovery.CanonicalCutoffsActualRecovery
import FermionicRecovery.ActualMaskReferenceScale

/-!
# Literal whole-space fixed-state strong H¹ pure density lift

For N≥2 and a fixed normalized spinless antisymmetric complex H¹ state,
every sequence of admissible nonnegative density roots converging in
strong H¹ has one matching sequence of normalized pure states converging
strongly in H¹ to that very state. All density equalities are physical
Lebesgue first-marginal identities. No positive-density, bounded support,
pointwise convergence, or assumed recovery seed appears in the statement.

This is the pure whole-space strong lift. It is not a formalized
Dirichlet/mixed result, ground-state representability, or interaction
energy continuity in the original arbitrary potential class.
-/
open MeasureTheory Filter Set Function
open scoped Topology BigOperators ContDiff
namespace FermionicRecovery
open FermionicCompactness FermionicReservoir
set_option maxHeartbeats 1850000

variable {d n : ℕ}

private noncomputable def literalRecoveryScale (j : ℕ) : ℝ := 1/((j:ℝ)+1)
private theorem literalRecoveryScale_pos (j : ℕ) : 0 < literalRecoveryScale j := by
  unfold literalRecoveryScale
  positivity
private theorem literalRecoveryScale_le_one (j : ℕ) : literalRecoveryScale j ≤ 1 := by
  unfold literalRecoveryScale
  apply (div_le_iff₀ (by positivity : 0<(j:ℝ)+1)).mpr
  simp only [one_mul]
  exact le_add_of_nonneg_left (Nat.cast_nonneg _)
private theorem literalRecoveryScale_tendsto : Tendsto literalRecoveryScale atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private theorem literal_fixed_scale_recovery_charge_limit_zero_slack
    (F : LiteralRecoveryRootFamily d (n+1)) (δ : ℝ) (ψ Q S : PhysicalConfig d (n+1) → ℂ)
    (q qQ qS : PhysicalAxis d (n+1) → PhysicalConfig d (n+1) → ℂ) :
    Tendsto (fun ε : ℝ => literal_fixed_scale_recovery_reference_charge F δ ε ψ Q S q qQ qS)
      (𝓝 0) (𝓝 (4*actualPureH1DiffSq Q ψ qQ q+((n+2:ℕ):ℝ)*actualComplexLocalizationH1 δ S qS)) := by
  let C (ε : ℝ) := ∏ _ : Fin (n+2), √(1-ε)
  let Cj (j : Fin (n+2)) (ε : ℝ) := √((n+2:ℕ):ℝ)*(∏ l, equalRootMask (actualLostBodyKind j l) ε)
  let T (j : Fin (n+2)) (X : PhysicalConfig d (n+1)) := if j.val=0 then S X else Q X
  let qT (j : Fin (n+2)) (p : PhysicalAxis d (n+1)) (X : PhysicalConfig d (n+1)) :=
    if j.val=0 then qS p X else qQ p X
  have hCc : Continuous C := (exact_reference_mask_coefficients_continuous_zero (n := n+1)).1
  have hC0 : C 0=1 := (exact_reference_mask_coefficients_continuous_zero (n := n+1)).2.1
  have hC : Tendsto C (𝓝 0) (𝓝 1) := hC0 ▸ hCc.continuousAt.tendsto
  let A := actualPureH1DiffSq Q (fun _ => 0) qQ (fun _ _ => 0)
  let B := actualPureH1DiffSq Q ψ qQ q
  have hFirst : Tendsto (fun ε => 4*((C ε-1)^2*A+B)) (𝓝 0) (𝓝 (4*B)) := by
    have h := ((((hC.sub (tendsto_const_nhds (x := (1:ℝ)))).pow 2).mul_const A).add_const B).const_mul (4:ℝ)
    simpa only [sub_self,zero_pow (by decide : (2:ℕ)≠0),zero_mul,zero_add] using h
  have hScalar : Tendsto (fun ε : ℝ => ε*exactScalarReservoirCharge δ F.a F.da) (𝓝 0) (𝓝 0) := by
    simpa only [zero_mul] using ((tendsto_id : Tendsto (fun ε : ℝ => ε) (𝓝 0) (𝓝 0))).mul_const (exactScalarReservoirCharge δ F.a F.da)
  have hLost :
      Tendsto (fun ε : ℝ => ∑ j, (Cj j ε)^2*actualComplexLocalizationH1 δ (T j) (qT j))
        (𝓝 0) (𝓝 (((n+2:ℕ):ℝ)*actualComplexLocalizationH1 δ S qS)) := by
    simpa only [actualComplexLocalizationH1_real_scale,Cj,T,qT] using actual_lost_reference_cost_limit δ Q S qQ qS
  simpa only [literal_fixed_scale_recovery_reference_charge,C,Cj,T,qT,A,B,add_zero] using
    (hFirst.add hScalar).add hLost

/-- Actual pure whole-space fixed-state density recovery from the genuine H¹ roots. -/
theorem literal_whole_space_spinless_fixed_state_pure_H1_lift
    (F : LiteralRecoveryRootFamily d (n+1))
    (ψ : PhysicalConfig d (n+1) → ℂ) (q : PhysicalAxis d (n+1) → PhysicalConfig d (n+1) → ℂ)
    (hψ : LiteralNormalizedWeakPureAt F.a ψ q) :
    ∃ Ψ : ℕ → PhysicalConfig d (n+1) → ℂ, ∃ g : ℕ → PhysicalAxis d (n+1) → PhysicalConfig d (n+1) → ℂ,
      (∀ k, LiteralNormalizedWeakPureAt (F.b k) (Ψ k) (g k)) ∧
      Tendsto (fun k => actualPureH1DiffSq (Ψ k) ψ (g k) q) atTop (𝓝 0) := by
  let δ := literalRecoveryScale
  let Q (j : ℕ) (X : PhysicalConfig d (n+1)) := (rationalCollisionKeep (δ j) X : ℂ)*ψ X
  let S (j : ℕ) (X : PhysicalConfig d (n+1)) := (rationalCollisionLost (δ j) X : ℂ)*ψ X
  have hBase : ActualComplexStateWeakData ψ q := ⟨hψ.1,hψ.2.1,hψ.2.2.2.2.2⟩
  have hPerm := hψ.2.2.2.1
  have hρ := hψ.2.2.2.2.1
  obtain ⟨hQS,qQ,qS,hQQ,hSS,hQT,hST,hM⟩ :=
    literal_canonical_keep_lost_collision_convergence ψ q hBase.1 hBase.2.1 hPerm hBase.2.2
      δ literalRecoveryScale_pos literalRecoveryScale_tendsto
  have hSweighted := literal_lost_localization_cost_tendsto_zero δ literalRecoveryScale_pos S qS hST hM
  have hRef :
      Tendsto (fun j => 4*actualPureH1DiffSq (Q j) ψ (qQ j) q+
        ((n+2:ℕ):ℝ)*actualComplexLocalizationH1 (δ j) (S j) (qS j)) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using (hQT.const_mul (4:ℝ)).add (hSweighted.const_mul (((n+2:ℕ):ℝ)))
  have hTail (η : ℝ) (hη : 0<η) : ∀ᶠ k in atTop, Nonempty (ActualPhysicalRecoverySeed (F.b k) ψ q η) := by
    obtain ⟨j,hj⟩ := (hRef.eventually (gt_mem_nhds hη)).exists
    let H (ε : ℝ) := literal_fixed_scale_recovery_reference_charge F (δ j) ε ψ (Q j) (S j) q (qQ j) (qS j)
    have hH := literal_fixed_scale_recovery_charge_limit_zero_slack F (δ j) ψ (Q j) (S j) q (qQ j) (qS j)
    have hE : Tendsto (fun l => H (literalRecoveryScale l)) atTop
        (𝓝 (4*actualPureH1DiffSq (Q j) ψ (qQ j) q+
          ((n+2:ℕ):ℝ)*actualComplexLocalizationH1 (δ j) (S j) (qS j))) := hH.comp literalRecoveryScale_tendsto
    obtain ⟨l,hl⟩ := (hE.eventually (gt_mem_nhds hj)).exists
    exact literal_fixed_scale_physical_seeds_on_a_tail F ψ q hBase hPerm hρ
      (literalRecoveryScale_pos j) (literalRecoveryScale_le_one j)
      (literalRecoveryScale_pos l) (literalRecoveryScale_le_one l)
      (qQ j) (qS j) ⟨(hQS j).1,(hQS j).2.1,hQQ j⟩ ⟨(hQS j).2.2.1,(hQS j).2.2.2,hSS j⟩ η hl
  exact literal_fixed_state_pure_H1_recovery_from_small_physical_tails F.b F.db
    F.bM F.b₀ F.b₂ (fun k i => ⟨F.dbM k i,F.db₂ k i,F.bx k i⟩) F.m ψ q
    (actual_complex_power_memLp ψ hBase.1 hBase.2.1)
    (fun p => actual_complex_power_memLp (q p) (hBase.2.2 p).1 (hBase.2.2 p).2.1)
    hTail

end FermionicRecovery
