import XYMain
open Set MeasureTheory Filter Finset
open scoped Topology
noncomputable section
namespace MarginalXY

def angleProbability : Measure ℝ :=
  (ENNReal.ofReal (2*Real.pi))⁻¹ • angleMeasure

lemma angleProbability_mass : angleProbability univ = 1 := by
  unfold angleProbability angleMeasure
  rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top

instance : IsFiniteMeasure angleProbability := ⟨by rw [angleProbability_mass]; exact ENNReal.one_lt_top⟩

def angleProbabilityProduct (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ => angleProbability

lemma angleProbabilityProduct_scale (n : ℕ) :
    angleProbabilityProduct n = ((ENNReal.ofReal (2*Real.pi))⁻¹)^n • angleProduct n := by
  unfold angleProbabilityProduct
  apply Measure.pi_eq
  intro s _
  rw [Measure.smul_apply,smul_eq_mul]
  unfold angleProduct angleProbability
  rw [Measure.pi_pi]
  simp only [Measure.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin]

def normalizedCosCorrelation {n : ℕ} (K : Fin n → Fin n → ℝ) (x y : Fin n) : ℝ :=
  (∫ θ : Fin n → ℝ, Real.exp (realEnergy K θ)*Real.cos (θ x-θ y) ∂angleProbabilityProduct n) /
    (∫ θ : Fin n → ℝ, Real.exp (realEnergy K θ) ∂angleProbabilityProduct n)

theorem normalized_cosCorrelation_eq {n : ℕ} (K : Fin n → Fin n → ℝ) (x y : Fin n) :
    normalizedCosCorrelation K x y = cosCorrelation K x y := by
  unfold normalizedCosCorrelation cosCorrelation realPartition
  rw [angleProbabilityProduct_scale,integral_smul_measure,integral_smul_measure,
    smul_eq_mul,smul_eq_mul]
  apply mul_div_mul_left
  rw [ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.toReal_ofReal (by positivity)]
  positivity

theorem marginal_xy_normalized_lattice_torus (B : ℝ) (hB : 0 ≤ B) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      (∀ (n : ℕ) (pos : Fin (n+1) ↪ ℤ × ℤ) (K : Fin (n+1) → Fin (n+1) → ℝ),
        Envelope (latticeGeom pos) B K → ∀ x y, 0 ≤ normalizedCosCorrelation K x y ∧
          normalizedCosCorrelation K x y ≤ C*(1+latticeDistance (pos x) (pos y))^(-δ)) ∧
      (∀ (n L : ℕ) (pos : Fin (n+1) ↪ Fin L × Fin L) (K : Fin (n+1) → Fin (n+1) → ℝ),
        Envelope (torusGeom pos) B K → ∀ x y, 0 ≤ normalizedCosCorrelation K x y ∧
          normalizedCosCorrelation K x y ≤ C*(1+torusDistance (pos x) (pos y))^(-δ)) := by
  simp_rw [normalized_cosCorrelation_eq]
  exact marginal_xy_lattice_and_torus B hB

theorem marginal_xy_correlation_limit (B : ℝ) (hB : 0 ≤ B) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ (n : ℕ → ℕ) (G : ∀ j, Geometry (n j+1)) (K : ∀ j, Fin (n j+1) → Fin (n j+1) → ℝ)
      (x y : ∀ j, Fin (n j+1)), (∀ j, Envelope (G j) B (K j)) →
      ∀ (d v : ℝ), 0 ≤ d →
      Tendsto (fun j => (G j).d (x j) (y j)) atTop (𝓝 d) →
      Tendsto (fun j => normalizedCosCorrelation (K j) (x j) (y j)) atTop (𝓝 v) →
      0 ≤ v ∧ v ≤ C*(1+d)^(-δ) := by
  obtain ⟨C,δ,hC,hδ,h⟩ := marginal_xy_finite_algebraic B hB
  refine ⟨C,δ,hC,hδ,fun n G K x y hK d v hd hdlim hvlim => ?_⟩
  have hp (j : ℕ) := h (n j) (G j) (K j) (hK j) (x j) (y j)
  simp_rw [normalized_cosCorrelation_eq] at hvlim
  refine ⟨ge_of_tendsto hvlim (Eventually.of_forall fun j => (hp j).1),?_⟩
  have h1 : Tendsto (fun j => 1+(G j).d (x j) (y j)) atTop (𝓝 (1+d)) := hdlim.const_add 1
  have h2 : Tendsto (fun j => (1+(G j).d (x j) (y j))^(-δ)) atTop (𝓝 ((1+d)^(-δ))) :=
    (Real.continuousAt_rpow_const (1+d) (-δ) (Or.inl (by linarith : 1+d ≠ 0))).tendsto.comp h1
  exact le_of_tendsto_of_tendsto hvlim (h2.const_mul C) (Eventually.of_forall fun j => (hp j).2)

#print axioms normalized_cosCorrelation_eq
#print axioms marginal_xy_normalized_lattice_torus
#print axioms marginal_xy_correlation_limit
end MarginalXY
