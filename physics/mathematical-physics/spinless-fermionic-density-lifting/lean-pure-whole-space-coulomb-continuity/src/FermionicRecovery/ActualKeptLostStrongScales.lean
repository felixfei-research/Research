import FermionicRecovery.LiteralComplexMinimumMaskConvergence
import FermionicRecovery.LiteralLostMaskFactorizations

/-!
# Fixed-scale strong H¹ limits for the very kept/lost states in the deficit
The scaling factor √N and the first-particle factor are explicit in the
literal loss architecture. The theorem outputs physical weak derivatives
of these exact complex states, in each label and coordinate.
-/
open MeasureTheory Filter Set Function
open scoped Topology BigOperators ContDiff
namespace FermionicRecovery
open FermionicCompactness FermionicReservoir
set_option maxHeartbeats 1400000

variable {d n : ℕ}

theorem literal_real_scale_complex_actual_weak
    (C : ℝ) (p : PhysicalAxis d n) (u q : PhysicalConfig d n → ℂ)
    (hW : complexPhysicalWeakDerivative p u q) :
    complexPhysicalWeakDerivative p (fun X => (C:ℂ)*u X) (fun X => (C:ℂ)*q X) := by
  constructor
  · intro φ hφ hK
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    simp_rw [← mul_left_comm C,integral_const_mul,hW.1 φ hφ hK]
    ring
  · intro φ hφ hK
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    simp_rw [← mul_left_comm C,integral_const_mul,hW.2 φ hφ hK]
    ring

theorem literal_H1_diffsq_actual_const_scaling
    (C : ℝ) (u v : PhysicalConfig d n → ℂ)
    (q r : PhysicalAxis d n → PhysicalConfig d n → ℂ) :
    actualPureH1DiffSq (fun X => (C:ℂ)*u X) (fun X => (C:ℂ)*v X)
      (fun p X => (C:ℂ)*q p X) (fun p X => (C:ℂ)*r p X) =
      C^2*actualPureH1DiffSq u v q r := by
  unfold actualPureH1DiffSq
  simp_rw [← mul_sub,Complex.normSq_mul,Complex.normSq_ofReal,← pow_two,integral_const_mul]
  rw [← Finset.mul_sum,mul_add]

def ActualComplexStateWeakData
    (u : PhysicalConfig d n → ℂ) (q : PhysicalAxis d n → PhysicalConfig d n → ℂ) : Prop :=
  Measurable u ∧ Integrable (complexConfigurationProbability u) volume ∧
  ∀ p, Measurable (q p) ∧ Integrable (complexConfigurationProbability (q p)) volume ∧
    complexPhysicalWeakDerivative p u (q p)

theorem literal_actual_state_weak_data_scale
    (C : ℝ) (u : PhysicalConfig d n → ℂ) (q : PhysicalAxis d n → PhysicalConfig d n → ℂ)
    (h : ActualComplexStateWeakData u q) :
    ActualComplexStateWeakData (fun X => (C:ℂ)*u X) (fun p X => (C:ℂ)*q p X) := by
  have hSqScale (f : PhysicalConfig d n → ℂ) :
      complexConfigurationProbability (fun X => (C:ℂ)*f X) =
        (fun X => C^2*complexConfigurationProbability f X) := by
    funext X
    change Complex.normSq ((C:ℂ)*f X) = C^2*Complex.normSq (f X)
    exact physical_real_multiplier_complex_probability (fun _ => C) f X
  refine ⟨measurable_const.mul h.1,?_,fun p => ⟨measurable_const.mul (h.2.2 p).1,?_,?_⟩⟩
  · rw [hSqScale u]
    exact h.2.1.const_mul _
  · rw [hSqScale (q p)]
    exact (h.2.2 p).2.1.const_mul _
  · exact literal_real_scale_complex_actual_weak C p u (q p) (h.2.2 p).2.2

theorem literal_kept_lost_actual_fixed_scale_limits
    (ψ : PhysicalConfig d n → ℂ) (hI : Integrable (complexConfigurationProbability ψ) volume)
    (hPerm : complexSpinlessAntisymmetric ψ)
    (δ : ℝ) (qQ qS : PhysicalAxis d n → PhysicalConfig d n → ℂ)
    (hQ : ActualComplexStateWeakData (fun X => (rationalCollisionKeep δ X:ℂ)*ψ X) qQ)
    (hS : ActualComplexStateWeakData (fun X => (rationalCollisionLost δ X:ℂ)*ψ X) qS)
    (a : PhysicalPoint d → ℝ) (b : ℕ → PhysicalPoint d → ℝ)
    (da : Fin (d+1) → PhysicalPoint d → ℝ) (db : ℕ → Fin (d+1) → PhysicalPoint d → ℝ)
    (ha : Measurable a) (hb : ∀ k, Measurable (b k)) (ha₀ : ∀ x, 0 ≤ a x) (hb₀ : ∀ k x, 0 ≤ b k x)
    (ha₂ : Integrable (fun x => a x^2) volume) (hb₂ : ∀ k, Integrable (fun x => (b k x)^2) volume)
    (hda : ∀ i, Measurable (da i)) (hdb : ∀ k i, Measurable (db k i))
    (hda₂ : ∀ i, Integrable (fun x => (da i x)^2) volume)
    (hdb₂ : ∀ k i, Integrable (fun x => (db k i x)^2) volume)
    (hAW : ∀ i, IsWeakEuclidCoordDerivative i a (da i))
    (hBW : ∀ k i, IsWeakEuclidCoordDerivative i (b k) (db k i))
    (hρ : actualComplexPhysicalDensity ψ =ᵐ[volume] (fun x => a x^2))
    (hL : Tendsto (fun k => ∫ x, (b k x-a x)^2) atTop (𝓝 0))
    (hH : ∀ i, Tendsto (fun k => ∫ x, (db k i x-da i x)^2) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    let K (k : ℕ) := literalPhysicalKept δ ε a (b k) ψ
    let L (k : ℕ) (j : Fin (n+1)) := literalPhysicalLost δ ε a (b k) ψ j.val
    let Q (X : PhysicalConfig d n) := (rationalCollisionKeep δ X : ℂ)*ψ X
    let S (X : PhysicalConfig d n) := (rationalCollisionLost δ X : ℂ)*ψ X
    let C := ∏ _ : Fin (n+1), √(1-ε)
    let Cj (j : Fin (n+1)) := √((n+1:ℕ):ℝ)*(∏ l, equalRootMask (actualLostBodyKind j l) ε)
    ∃ aK : ℕ → PhysicalAxis d n → PhysicalConfig d n → ℂ,
      (∀ k, ActualComplexStateWeakData (K k) (aK k)) ∧
      Tendsto (fun k => actualPureH1DiffSq (K k) (fun X => (C:ℂ)*Q X) (aK k)
        (fun p X => (C:ℂ)*qQ p X)) atTop (𝓝 0) ∧
      ∃ aL : Fin (n+1) → ℕ → PhysicalAxis d n → PhysicalConfig d n → ℂ,
        (∀ j k, ActualComplexStateWeakData (L k j) (aL j k)) ∧
        ∀ j, Tendsto (fun k => actualPureH1DiffSq (L k j)
          (fun X => (Cj j:ℂ)*(if j.val=0 then S X else Q X)) (aL j k)
          (fun p X => (Cj j:ℂ)*(if j.val=0 then qS p X else qQ p X))) atTop (𝓝 0) := by
  let K (k : ℕ) := literalPhysicalKept δ ε a (b k) ψ
  let L (k : ℕ) (j : Fin (n+1)) := literalPhysicalLost δ ε a (b k) ψ j.val
  let Q (X : PhysicalConfig d n) := (rationalCollisionKeep δ X : ℂ)*ψ X
  let S (X : PhysicalConfig d n) := (rationalCollisionLost δ X : ℂ)*ψ X
  have hPr (m : PhysicalConfig d n → ℝ) (hM : ∀ X, |m X|≤1) (X : PhysicalConfig d n) :
      complexConfigurationProbability (fun Y => (m Y:ℂ)*ψ Y) X ≤ complexConfigurationProbability ψ X := by
    change Complex.normSq ((m X:ℂ)*ψ X) ≤ Complex.normSq (ψ X)
    rw [physical_real_multiplier_complex_probability m ψ X]
    have hSq : (m X)^2 ≤ 1 := by
      simpa only [sq_abs,one_pow] using (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr (hM X)
    exact (mul_le_mul_of_nonneg_right hSq (Complex.normSq_nonneg _)).trans_eq (one_mul _)
  have hQPr : ∀ X, complexConfigurationProbability Q X ≤ complexConfigurationProbability ψ X :=
    hPr _ (fun X => (rationalCollision_gate_bounds δ X).1)
  have hSPr : ∀ X, complexConfigurationProbability S X ≤ complexConfigurationProbability ψ X :=
    hPr _ (fun X => (rationalCollision_gate_bounds δ X).2)
  have hK' := literal_complex_minimum_mask_products_converge_at_fixed_scale ψ hI hPerm Q qQ hQ.1 hQPr hQ.2.2
    a b da db ha hb ha₀ hb₀ ha₂ hb₂ hda hdb hda₂ hdb₂ hAW hBW hρ hL hH
    (fun _ => MinimumMaskKind.keep) hε hε₁
  obtain ⟨hKM,aK,hKW,hKT⟩ := hK'
  have hKeq (k : ℕ) (X : PhysicalConfig d n) :
      (((∏ j, minimumMask MinimumMaskKind.keep ε (a (X j)) (b k (X j))) : ℝ):ℂ)*Q X = K k X := by
    unfold K literalPhysicalKept Q
    simp only [minimumMask,Complex.ofReal_mul]
    ring
  refine ⟨aK,fun k => ?_,?_,?_⟩
  · exact ⟨by simpa only [hKeq] using (hKM k).1,
      by simpa only [hKeq] using (hKM k).2,fun p => by simpa only [hKeq] using hKW k p⟩
  · simpa only [hKeq,equalRootMask] using hKT
  let Cj (j : Fin (n+1)) := √((n+1:ℕ):ℝ)*(∏ l, equalRootMask (actualLostBodyKind j l) ε)
  let T (j : Fin (n+1)) (X : PhysicalConfig d n) := if j.val=0 then S X else Q X
  let dT (j : Fin (n+1)) (p : PhysicalAxis d n) (X : PhysicalConfig d n) :=
    if j.val=0 then qS p X else qQ p X
  have hT (j : Fin (n+1)) : ActualComplexStateWeakData (T j) (dT j) := by
    by_cases hj : j.val=0
    · simpa only [T,dT,hj,if_true] using hS
    · simpa only [T,dT,if_neg hj] using hQ
  have hTPr (j : Fin (n+1)) (X : PhysicalConfig d n) :
      complexConfigurationProbability (T j) X ≤ complexConfigurationProbability ψ X := by
    by_cases hj : j.val=0
    · simpa only [T,hj,if_true] using hSPr X
    · simpa only [T,if_neg hj] using hQPr X
  have hEach (j : Fin (n+1)) :
      ∃ g : ℕ → PhysicalAxis d n → PhysicalConfig d n → ℂ,
        (∀ k, ActualComplexStateWeakData (L k j) (g k)) ∧
        Tendsto (fun k => actualPureH1DiffSq (L k j) (fun X => (Cj j:ℂ)*T j X) (g k)
          (fun p X => (Cj j:ℂ)*dT j p X)) atTop (𝓝 0) := by
    have hL' := literal_complex_minimum_mask_products_converge_at_fixed_scale ψ hI hPerm
      (T j) (dT j) (hT j).1 (hTPr j) (hT j).2.2 a b da db ha hb ha₀ hb₀ ha₂ hb₂ hda hdb hda₂ hdb₂ hAW hBW hρ hL hH
      (actualLostBodyKind j) hε hε₁
    obtain ⟨hLM,g,hLG,hLT⟩ := hL'
    let V (k : ℕ) (X : PhysicalConfig d n) :=
      (((∏ l, minimumMask (actualLostBodyKind j l) ε (a (X l)) (b k (X l))) : ℝ):ℂ)*T j X
    let A : ℝ := √((n+1:ℕ):ℝ)
    let B : ℝ := ∏ l, equalRootMask (actualLostBodyKind j l) ε
    have hLE (k : ℕ) (X : PhysicalConfig d n) : ((A:ℂ)*V k X) = L k j X := by
      change (A:ℂ)*(_*T j X) = _
      rw [← mul_assoc]
      exact (literal_actual_lost_factorization j δ ε a (b k) ψ X).symm
    refine ⟨fun k p X => (A:ℂ)*g k p X,fun k => ?_,?_⟩
    · have hV : ActualComplexStateWeakData (V k) (g k) := ⟨(hLM k).1,(hLM k).2,hLG k⟩
      simpa only [hLE] using literal_actual_state_weak_data_scale A (V k) (g k) hV
    · have hScale (k : ℕ) :
          actualPureH1DiffSq (L k j) (fun X => (Cj j:ℂ)*T j X) (fun p X => (A:ℂ)*g k p X)
            (fun p X => (Cj j:ℂ)*dT j p X) =
          A^2*actualPureH1DiffSq (V k) (fun X => (B:ℂ)*T j X) (g k) (fun p X => (B:ℂ)*dT j p X) := by
        simpa only [hLE,Cj,A,B,Complex.ofReal_mul,mul_assoc] using
          literal_H1_diffsq_actual_const_scaling A (V k) (fun X => (B:ℂ)*T j X) (g k)
            (fun p X => (B:ℂ)*dT j p X)
      simpa only [hScale,mul_zero] using hLT.const_mul (A^2)
  choose aL haL hTend using hEach
  exact ⟨aL,haL,hTend⟩

end FermionicRecovery
