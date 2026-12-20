import FermionicRecovery.ActualTestQuotientLimit
import FermionicRecovery.RealSmoothL2Density

/-!
# Strong L² convergence of the actual physical difference quotient
The verified shift bound controls the norm by that of the true weak
derivative. Test limits on the proved dense class give convergence of
the single pairing with that derivative, and the Hilbert square identity
then makes the same physical quotient converge strongly. This proof
does not assume pointwise differentiation or smoothness of a state.
-/
open MeasureTheory Filter Set Function
open scoped Topology InnerProductSpace ContDiff
namespace FermionicRecovery
open FermionicCompactness FermionicReservoir
set_option maxHeartbeats 1150000

section Hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem genuine_strong_limit_from_dense_pairings_and_coefficient_one_bound
    {T : Type*} (J : T → H) (hJ : DenseRange J) (w : ℕ → H) (q : H)
    (hB : ∀ k, ‖w k‖ ≤ ‖q‖)
    (hPair : ∀ φ : T, Tendsto (fun k => ⟪w k,J φ⟫_ℝ) atTop (𝓝 ⟪q,J φ⟫_ℝ)) :
    Tendsto (fun k => ‖w k-q‖^2) atTop (𝓝 0) := by
  have hQ : Tendsto (fun k => ⟪w k,q⟫_ℝ) atTop (𝓝 ⟪q,q⟫_ℝ) := by
    refine Metric.tendsto_atTop.mpr (fun ε hε => ?_)
    let B : ℝ := 4*(‖q‖+1)
    have hBp : 0 < B := by dsimp [B]; positivity
    obtain ⟨φ,hφ⟩ := Metric.mem_closure_range_iff.mp (hJ q) (ε/B) (div_pos hε hBp)
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp (hPair φ) (ε/2) (by positivity)
    refine ⟨N,fun k hk => ?_⟩
    rw [dist_eq_norm] at hφ
    have hDia : ‖w k-q‖ ≤ 2*‖q‖ := by
      exact (norm_sub_le _ _).trans (by linarith only [hB k])
    have hE : |⟪w k-q,q-J φ⟫_ℝ| < ε/2 := by
      calc
        _ ≤ ‖w k-q‖*‖q-J φ‖ := abs_real_inner_le_norm _ _
        _ ≤ (2*‖q‖)*‖q-J φ‖ := mul_le_mul_of_nonneg_right hDia (norm_nonneg _)
        _ ≤ (2*‖q‖)*(ε/B) := mul_le_mul_of_nonneg_left hφ.le (by positivity)
        _ < ε/2 := by
          have hBot : (2*‖q‖)*ε < (ε/2)*B := by
            dsimp [B]
            nlinarith only [hε]
          rwa [← mul_div_assoc,div_lt_iff₀ hBp]
    have hId : ⟪w k,q⟫_ℝ-⟪q,q⟫_ℝ =
        ⟪w k-q,q-J φ⟫_ℝ + (⟪w k,J φ⟫_ℝ-⟪q,J φ⟫_ℝ) := by
      simp only [inner_sub_left,inner_sub_right]
      ring
    have hMid := hN k hk
    rw [Real.dist_eq] at hMid ⊢
    rw [hId]
    exact (abs_add_le _ _).trans_lt (by linarith only [hE,hMid])
  have hTop : Tendsto (fun k => 2*(‖q‖^2-⟪w k,q⟫_ℝ)) atTop (𝓝 0) := by
    have hT := (tendsto_const_nhds (x := (2:ℝ))).mul ((tendsto_const_nhds (x := ‖q‖^2)).sub hQ)
    simpa only [real_inner_self_eq_norm_sq,sub_self,mul_zero] using hT
  apply squeeze_zero (fun k => sq_nonneg _) _ hTop
  intro k
  rw [norm_sub_sq_real]
  have hSq := (sq_le_sq₀ (norm_nonneg (w k)) (norm_nonneg q)).mpr (hB k)
  linarith only [hSq]

end Hilbert

section RealMeasure
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [ProperSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable {μ : Measure X} [IsFiniteMeasureOnCompacts μ]

noncomputable def literalForwardQuotient (v : X) (u : X → ℝ) (k : ℕ) (x : X) : ℝ :=
  (u (x+positiveShiftStep k • v)-u x)/positiveShiftStep k

theorem literalForwardQuotient_measurable
    (v : X) (u : X → ℝ) (hu : Measurable u) (k : ℕ) :
    Measurable (literalForwardQuotient v u k) :=
  ((hu.comp (measurable_id.add measurable_const)).sub hu).div_const _

theorem literalForwardQuotient_memLp
    (v : X) (u : X → ℝ) (hu : Measurable u) (hu₂ : Integrable (fun x => u x^2) μ)
    (hTr : ∀ w : X, MeasurePreserving (fun x : X => x+w) μ μ) (k : ℕ) :
    MemLp (literalForwardQuotient v u k) 2 μ := by
  let A := u ∘ fun x => x+positiveShiftStep k • v
  have hU := (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mpr hu₂
  have hA : MemLp A 2 μ := (memLp_two_iff_integrable_sq
    (hu.comp (hTr _).measurable).aestronglyMeasurable).mpr ((hTr _).integrable_comp_of_integrable hu₂)
  have hEq : (positiveShiftStep k)⁻¹ • (A-u) = literalForwardQuotient v u k := by
    funext x
    simp only [Pi.smul_apply,Pi.sub_apply,A,Function.comp_apply,smul_eq_mul,literalForwardQuotient,
      div_eq_mul_inv]
    ring
  rw [← hEq]
  exact (hA.sub hU).const_smul (positiveShiftStep k)⁻¹

theorem actual_realL2_norm_sq (u : X → ℝ) (hu : MemLp u 2 μ) :
    ‖hu.toLp u‖^2 = ∫ x, u x^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp] with x hx
  simp [hx,RCLike.inner_apply,pow_two]

theorem literal_strong_real_directional_quotient
    (v : X) (u a : X → ℝ) (hu : Measurable u) (ha : Measurable a)
    (hu₂ : Integrable (fun x => u x^2) μ) (ha₂ : Integrable (fun x => a x^2) μ)
    (hTr : ∀ w : X, MeasurePreserving (fun x : X => x+w) μ μ)
    (hJ : DenseRange (actualSmoothTestEmbed (E := X) (μ := μ)))
    (hW : IsWeakDirectionalDerivative (μ := μ) v u a)
    (hShift : ∀ h : ℝ, 0 < h → (∫ x, (u (x+h • v)-u x)^2 ∂μ) ≤ h^2*∫ x, a x^2 ∂μ) :
    Tendsto (fun k => ∫ x, (literalForwardQuotient v u k x-a x)^2 ∂μ) atTop (𝓝 0) := by
  let Q := literalForwardQuotient v u
  let hQ := literalForwardQuotient_memLp v u hu hu₂ hTr
  let hA := (memLp_two_iff_integrable_sq ha.aestronglyMeasurable).mpr ha₂
  let Z (k : ℕ) := (hQ k).toLp (Q k)
  let A := hA.toLp a
  have hN (k : ℕ) : ‖Z k‖^2 ≤ ‖A‖^2 := by
    change ‖(hQ k).toLp (Q k)‖^2 ≤ ‖hA.toLp a‖^2
    rw [actual_realL2_norm_sq,actual_realL2_norm_sq]
    change (∫ x, ((u (x+positiveShiftStep k • v)-u x)/positiveShiftStep k)^2 ∂μ) ≤ _
    simp only [div_pow,integral_div]
    apply (div_le_iff₀ (sq_pos_of_pos (positiveShiftStep_pos k))).mpr
    rw [mul_comm]
    exact hShift _ (positiveShiftStep_pos k)
  have hD : Tendsto (fun k => ‖Z k-A‖^2) atTop (𝓝 0) := by
    apply genuine_strong_limit_from_dense_pairings_and_coefficient_one_bound _ hJ
      Z A (fun k => (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hN k))
    intro φ
    have hPair (k : ℕ) : ⟪Z k,actualSmoothTestEmbed (μ := μ) φ⟫_ℝ =
        ∫ x, Q k x*(φ : X → ℝ) x ∂μ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(hQ k).coeFn_toLp,(actualSmoothTest_memLp (μ := μ) φ).coeFn_toLp] with x hqx hfx
      change (Z k : X → ℝ) x = Q k x at hqx
      change (actualSmoothTestEmbed (μ := μ) φ : X → ℝ) x = (φ : X → ℝ) x at hfx
      simp [hqx,hfx,RCLike.inner_apply,mul_comm]
    have hEnd : ⟪A,actualSmoothTestEmbed (μ := μ) φ⟫_ℝ = ∫ x, (φ : X → ℝ) x*a x ∂μ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hA.coeFn_toLp,(actualSmoothTest_memLp (μ := μ) φ).coeFn_toLp] with x hax hfx
      change (A : X → ℝ) x = a x at hax
      change (actualSmoothTestEmbed (μ := μ) φ : X → ℝ) x = (φ : X → ℝ) x at hfx
      simp [hax,hfx,RCLike.inner_apply,mul_comm]
    simpa only [hPair,hEnd] using actual_shiftQuotient_smooth_pairing_limit u a hu hu₂ v hTr hW
      (φ : X → ℝ) φ.property.1 φ.property.2
  refine hD.congr fun k => ?_
  rw [show Z k-A = ((hQ k).sub hA).toLp (Q k-a) from ((hQ k).toLp_sub hA).symm,
    actual_realL2_norm_sq]
  rfl

end RealMeasure
end FermionicRecovery
