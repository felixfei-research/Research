import FermionicReservoir.LatticeAllParticleShift

/-!
# Dimensional constant and δ^{-2} kinetic scaling for the physical grid
The coordinate finite-difference coefficient is bounded uniformly across
its particle and spatial coordinate. The only δ dependence is the fixed
physical grid width, extracted exactly as δ^{-2}. Summing gives the
claimed dependence on the genuine input weak energies and mass.
-/

open MeasureTheory Set
open scoped BigOperators
namespace FermionicReservoir

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin (d+1))

noncomputable def gridWidthDenominator (n d : ℕ) : ℝ :=
  4 * ((((d+1 : ℕ) : ℝ)) + 1) * ((((n+1 : ℕ) : ℝ)) + 1)

theorem gridWidthDenominator_pos (n d : ℕ) : 0 < gridWidthDenominator n d := by
  unfold gridWidthDenominator
  positivity

noncomputable def kineticGridConstant (n d : ℕ) : ℝ :=
  (Real.pi/2)^2*(gridWidthDenominator n d)^2

noncomputable def kineticReservoirPerCoordinateConstant (n d : ℕ) : ℝ :=
  (8*latticeDetNormalizationSq n)/(((n+1 : ℕ) : ℝ)) *
  ((actualSineBound (n+1))^2+4*(actualSineLipschitz (n+1))^2) *
  (2*(1+kineticGridConstant n d))

noncomputable def localizedPureReservoirKineticConstant (n d : ℕ) : ℝ :=
  (((n+1 : ℕ) : ℝ))*(((d+1 : ℕ) : ℝ))*kineticReservoirPerCoordinateConstant n d

noncomputable def actualRootKineticPlusLocalization {d : ℕ}
    (δ : ℝ) (a : AxisCell d → ℝ) (q : Fin (d+1) → Euc d → ℝ) : ℝ :=
  (∑ i, ∫ x, (q i x)^2) + (δ^2)⁻¹*(∫ x, (a (axisSplit d x))^2)

theorem latticeCoordinateEnergyBound_le_pureReservoirScale {d n : ℕ} {δ : ℝ}
    (hδ : 0 < δ) (a : AxisCell d → ℝ) (q : Fin (d+1) → Euc d → ℝ)
    (i : Fin (d+1)) :
    let s := reservoirGridSpacing (Fin (d+1)) (n+1) δ
    latticeCoordinateEnergyBound n s a (q i) (q 0) ≤
    kineticReservoirPerCoordinateConstant n d * actualRootKineticPlusLocalization δ a q := by
  let s := reservoirGridSpacing (Fin (d+1)) (n+1) δ
  let K := kineticGridConstant n d
  let M := ∫ x, (a (axisSplit d x))^2
  let A (i : Fin (d+1)) := ∫ x, (q i x)^2
  let Q := ∑ i, A i
  let E := (δ^2)⁻¹*M
  have hs : s = δ/gridWidthDenominator n d := by simp [s, reservoirGridSpacing, gridWidthDenominator]
  have hK : 0 ≤ K := by unfold K kineticGridConstant; positivity
  have hδ' : δ ≠ 0 := hδ.ne'
  have hD := gridWidthDenominator_pos n d
  have hΛ : (Real.pi/2)^2/s^2 = K*(δ^2)⁻¹ := by
    rw [hs, div_pow]
    unfold K kineticGridConstant
    field_simp [hδ', hD.ne']
  have hA (j : Fin (d+1)) : 0 ≤ A j := integral_nonneg fun _ => sq_nonneg _
  have hA' (j : Fin (d+1)) : A j ≤ Q :=
    Finset.single_le_sum (fun k _ => hA k) (Finset.mem_univ j)
  have hQ : 0 ≤ Q := Finset.sum_nonneg (fun k _ => hA k)
  have hM : 0 ≤ M := integral_nonneg fun _ => sq_nonneg _
  have hE : 0 ≤ E := by unfold E; positivity
  have hBound (j : Fin (d+1)) :
      localizedRootEnergyBound s a (q j) ≤ 2*(1+K)*(Q+E) := by
    unfold localizedRootEnergyBound
    rw [hΛ]
    change 2*A j+2*(K*(δ^2)⁻¹)*M ≤ _
    have hKQ : 0 ≤ K*Q := mul_nonneg hK hQ
    have hAj := hA' j
    unfold E at hE ⊢
    nlinarith only [hAj, hKQ, hE]
  let B : ℝ := (actualSineBound (n+1))^2
  let L : ℝ := 4*(actualSineLipschitz (n+1))^2
  let C : ℝ := (8*latticeDetNormalizationSq n)/(((n+1 : ℕ) : ℝ))
  have hC : 0 ≤ C := by
    have := latticeDetNormalizationSq_nonneg n
    unfold C
    positivity
  have hB : 0 ≤ B := sq_nonneg _
  have hL : 0 ≤ L := by unfold L; positivity
  change C * (B*localizedRootEnergyBound s a (q i)+L*localizedRootEnergyBound s a (q 0))
    ≤ C*(B+L)*(2*(1+K))*(Q+E)
  calc
    _ ≤ C * (B*(2*(1+K)*(Q+E)) + L*(2*(1+K)*(Q+E))) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (hBound i) hB)
        (mul_le_mul_of_nonneg_left (hBound 0) hL)) hC
    _ = _ := by ring

theorem total_weak_energy_le_localizedPureReservoirConstant {d n : ℕ} {δ : ℝ}
    (hδ : 0 < δ) (a : AxisCell d → ℝ) (q : Fin (d+1) → Euc d → ℝ)
    (K : Fin (n+1) → Fin (d+1) → ℝ)
    (hK : let s := reservoirGridSpacing (Fin (d+1)) (n+1) δ
      ∀ j i, K j i ≤ latticeCoordinateEnergyBound n s a (q i) (q 0)) :
    (∑ j, ∑ i, K j i) ≤ localizedPureReservoirKineticConstant n d *
      actualRootKineticPlusLocalization δ a q := by
  let B := kineticReservoirPerCoordinateConstant n d * actualRootKineticPlusLocalization δ a q
  calc
    _ ≤ ∑ _j : Fin (n+1), ∑ _i : Fin (d+1), B := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro i _
      exact (hK j i).trans (latticeCoordinateEnergyBound_le_pureReservoirScale hδ a q i)
    _ = _ := by
      simp only [B, localizedPureReservoirKineticConstant, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

end FermionicReservoir
