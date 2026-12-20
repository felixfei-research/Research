import FermionicReservoir.GridPartition
import FermionicReservoir.AxisChart
import FermionicReservoir.PureSlaterMerge
import FermionicReservoir.RealCellTailIntegral

/-!
# Actual lattice-localized pure state (spatial bridge)

This fixes all lattice weights, mass normalization and the state from
one measurable square-integrable amplitude. The spatial antisymmetry
and common-cell support do not assume supplied local states. Exact
first-coordinate density is derived using the actual disappearing
zero-mass cells and finite support at each first position, conditional
only on genuine continuous slice representatives besides L² input.
No Sobolev regularity or kinetic bound is asserted in this module.
-/

open scoped BigOperators
open Filter MeasureTheory

namespace FermionicReservoir

abbrev ReservoirIndex (d : ℕ) := Fin (d+1) → ℤ
noncomputable abbrev AxisCellVolume (d : ℕ) : Measure (AxisCell d) :=
  (volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin d)))

noncomputable def latticeAmplitude {d : ℕ} (s : ℝ) (a : AxisCell d → ℝ)
    (k : ReservoirIndex d) (z : AxisCell d) : ℝ :=
  gridWeight s k ((axisSplit d).symm z) * a z

noncomputable def latticeMass {d : ℕ} (s : ℝ) (a : AxisCell d → ℝ)
    (k : ReservoirIndex d) : ℝ :=
  ∫ z, (latticeAmplitude s a k z)^2 ∂(AxisCellVolume d)

abbrev ActiveReservoirIndex {d : ℕ} (s : ℝ) (a : AxisCell d → ℝ) :=
  { k : ReservoirIndex d // 0 < latticeMass s a k }

noncomputable def latticeCell {d : ℕ} (s : ℝ) (a : AxisCell d → ℝ)
    (k : ActiveReservoirIndex s a) (z : AxisCell d) : ℝ :=
  latticeAmplitude s a k.val z / Real.sqrt (latticeMass s a k.val)

noncomputable def latticeStateWeight {d : ℕ} (n : ℕ) (s : ℝ) (a : AxisCell d → ℝ)
    (k : ActiveReservoirIndex s a) : ℝ :=
  Real.sqrt (latticeMass s a k.val / (((n+1 : ℕ) : ℝ)))

noncomputable def axisLatticeReservoir {d n : ℕ} (δ : ℝ) (a : AxisCell d → ℝ)
    (x : Fin (n+1) → AxisCell d) : ℝ :=
  let s := reservoirGridSpacing (Fin (d+1)) (n+1) δ
  mergeRealCDFSlaters (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (latticeCell s a) (latticeStateWeight n s a) x

noncomputable def latticeReservoir {d n : ℕ} (δ : ℝ) (a : AxisCell d → ℝ)
    (X : Fin (n+1) → EuclideanSpace ℝ (Fin (d+1))) : ℝ :=
  axisLatticeReservoir δ a ((axisSplit d) ∘ X)

theorem latticeReservoir_permute {d n : ℕ} (δ : ℝ) (a : AxisCell d → ℝ)
    (X : Fin (n+1) → EuclideanSpace ℝ (Fin (d+1))) (σ : Equiv.Perm (Fin (n+1))) :
    latticeReservoir δ a (X ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℝ) * latticeReservoir δ a X := by
  exact mergeRealCDFSlaters_permute _ _ ((axisSplit d) ∘ X) σ

/-- Exact pointwise all-particle support for the actual pure lattice amplitude. -/
theorem latticeReservoir_eq_zero_of_collisionDistance_gt {d n : ℕ}
    {δ : ℝ} (hδ : 0 < δ) (a : AxisCell d → ℝ)
    (X : Fin (n+1) → EuclideanSpace ℝ (Fin (d+1)))
    (hX : δ / 2 < collisionDistance X) :
    latticeReservoir δ a X = 0 := by
  let s := reservoirGridSpacing (Fin (d+1)) (n+1) δ
  unfold latticeReservoir axisLatticeReservoir
  dsimp only
  apply mergeRealCDFSlaters_eq_zero_of_all_cell_zero
  intro k
  right
  have hg : ∃ i, gridWeight s k.val (X i) = 0 := by
    by_contra! hn
    exact (not_le_of_gt hX) (collisionDistance_le_of_commonGridCell hδ k.val X hn)
  obtain ⟨i, hi⟩ := hg
  refine ⟨i, ?_⟩
  simp only [latticeCell, latticeAmplitude, Function.comp_apply,
    MeasurableEquiv.symm_apply_apply]
  change gridWeight s k.val (X i) * a (axisSplit d (X i)) / _ = 0
  rw [hi, zero_mul, zero_div]

theorem latticeAmplitude_sq_integrable {d : ℕ} (s : ℝ) (a : AxisCell d → ℝ)
    (ha : Measurable a) (hI : Integrable (fun z => a z ^ 2) (AxisCellVolume d))
    (k : ReservoirIndex d) :
    Integrable (fun z => (latticeAmplitude s a k z)^2) (AxisCellVolume d) := by
  have hM : Measurable (latticeAmplitude s a k) :=
    ((gridWeight_continuous s k).measurable.comp (axisSplit d).symm.measurable).mul ha
  refine hI.mono' (hM.pow_const 2).aestronglyMeasurable ?_
  filter_upwards with z
  have hw := gridWeight_nonneg s k ((axisSplit d).symm z)
  have h1 : gridWeight s k ((axisSplit d).symm z) ≤ 1 := by
    exact Finset.prod_le_one (fun i _ => cosineWindow_nonneg _)
      (fun i _ => cosineWindow_le_one _)
  have h2 := pow_le_pow_left₀ hw h1 2
  rw [Real.norm_of_nonneg (sq_nonneg _), latticeAmplitude, mul_pow]
  simpa only [one_pow, one_mul] using mul_le_mul_of_nonneg_right h2 (sq_nonneg (a z))

theorem latticeCell_normalized {d : ℕ} (s : ℝ) (a : AxisCell d → ℝ)
    (k : ActiveReservoirIndex s a) :
    (∫ z, (latticeCell s a k z)^2 ∂(AxisCellVolume d)) = 1 := by
  simp_rw [latticeCell, div_pow, Real.sq_sqrt k.property.le]
  rw [integral_div]
  exact div_self k.property.ne'

theorem latticeCell_measurable {d : ℕ} (s : ℝ) (a : AxisCell d → ℝ)
    (ha : Measurable a) (k : ActiveReservoirIndex s a) :
    Measurable (latticeCell s a k) := by
  unfold latticeCell latticeAmplitude
  exact (((gridWeight_continuous s k.val).measurable.comp
    (axisSplit d).symm.measurable).mul ha).div_const _

theorem latticeCell_sq_integrable {d : ℕ} (s : ℝ) (a : AxisCell d → ℝ)
    (ha : Measurable a) (hI : Integrable (fun z => a z ^ 2) (AxisCellVolume d))
    (k : ActiveReservoirIndex s a) :
    Integrable (fun z => (latticeCell s a k z)^2) (AxisCellVolume d) := by
  simp_rw [latticeCell, div_pow]
  exact (latticeAmplitude_sq_integrable s a ha hI k.val).div_const _

theorem latticeCell_nonneg {d : ℕ} (s : ℝ) (a : AxisCell d → ℝ)
    (ha : ∀ z, 0 ≤ a z) (k : ActiveReservoirIndex s a) (z : AxisCell d) :
    0 ≤ latticeCell s a k z :=
  div_nonneg (mul_nonneg (gridWeight_nonneg _ _ _) (ha z)) (Real.sqrt_nonneg _)


theorem latticeRaw_square_sum {d : ℕ} (s : ℝ) (a : AxisCell d → ℝ) (z : AxisCell d) :
    (∑' k : ReservoirIndex d, (latticeAmplitude s a k z)^2) = a z^2 := by
  simp_rw [latticeAmplitude, mul_pow]
  rw [tsum_mul_right, gridWeight_square_partition, one_mul]

/-- Zero-mass cells genuinely vanish almost everywhere, so omitting them is exact. -/
theorem latticeActive_square_sum_ae {d : ℕ} (s : ℝ) (a : AxisCell d → ℝ)
    (ha : Measurable a) (hI : Integrable (fun z => a z ^ 2) (AxisCellVolume d)) :
    ∀ᵐ z ∂(AxisCellVolume d),
      (∑' k : ActiveReservoirIndex s a, (latticeAmplitude s a k.val z)^2) = a z^2 := by
  have hn (k : ReservoirIndex d) (hk : ¬ 0 < latticeMass s a k) :
      (fun z => (latticeAmplitude s a k z)^2) =ᵐ[AxisCellVolume d] 0 := by
    have hpos : 0 ≤ latticeMass s a k := integral_nonneg fun _ => sq_nonneg _
    have hzero : latticeMass s a k = 0 := le_antisymm (le_of_not_gt hk) hpos
    exact (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
      (latticeAmplitude_sq_integrable s a ha hI k)).mp hzero
  have hAll : ∀ᵐ z ∂(AxisCellVolume d), ∀ k : ReservoirIndex d,
      ¬ 0 < latticeMass s a k → (latticeAmplitude s a k z)^2 = 0 := by
    apply ae_all_iff.mpr
    intro k
    by_cases hk : 0 < latticeMass s a k
    · exact Eventually.of_forall fun _ h => (h hk).elim
    · filter_upwards [hn k hk] with z hz _
      exact hz
  filter_upwards [hAll] with z hz
  calc
    _ = ∑' k : ReservoirIndex d, (latticeAmplitude s a k z)^2 := by
      refine tsum_subtype_eq_of_support_subset
        (s := {k : ReservoirIndex d | 0 < latticeMass s a k})
        (f := fun k : ReservoirIndex d => (latticeAmplitude s a k z)^2) ?_
      intro k hk
      change 0 < latticeMass s a k
      by_contra h
      exact hk (hz k h)
    _ = _ := latticeRaw_square_sum s a z

theorem latticeWeightedTail_integrable {d n : ℕ} (s : ℝ) (a : AxisCell d → ℝ)
    (ha : Measurable a) (hI : Integrable (fun z => a z ^ 2) (AxisCellVolume d))
    (k : ActiveReservoirIndex s a) (z : AxisCell d) :
    Integrable (fun y : Fin n → AxisCell d =>
      (latticeStateWeight n s a k *
        realCDFSlater (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))
          (latticeCell s a k) (Fin.cons z y))^2)
      (Measure.pi fun _ : Fin n => AxisCellVolume d) := by
  simp_rw [mul_pow]
  exact (realCDFSlater_sq_integrable_tail (latticeCell s a k)
    (latticeCell_measurable s a ha k) (latticeCell_sq_integrable s a ha hI k) z).const_mul _

theorem latticeWeightedTail_integral {d n : ℕ} (s : ℝ) (a : AxisCell d → ℝ)
    (ha : Measurable a) (hI : Integrable (fun z => a z^2) (AxisCellVolume d))
    (k : ActiveReservoirIndex s a) (z : AxisCell d) (g : ℝ → ℝ) (hg : Continuous g)
    (hAE : axisMarginal (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (latticeCell s a k) =ᵐ[volume] g) :
    (∫ y : Fin n → AxisCell d, (latticeStateWeight n s a k *
      realCDFSlater (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))
        (latticeCell s a k) (Fin.cons z y))^2
      ∂(Measure.pi fun _ : Fin n => AxisCellVolume d)) =
    (latticeAmplitude s a k.val z)^2 / (((n+1 : ℕ) : ℝ)) := by
  have hn : 0 < (((n+1 : ℕ) : ℝ)) := by positivity
  have h := realCDFSlater_density (n := n) (latticeCell s a k)
    (latticeCell_measurable s a ha k) (latticeCell_sq_integrable s a ha hI k)
    (latticeCell_normalized s a k) hg hAE z
  have hbase := mul_left_cancel₀ hn.ne' h
  simp_rw [mul_pow]
  rw [integral_const_mul, hbase, latticeStateWeight, Real.sq_sqrt
    (div_nonneg k.property.le hn.le), latticeCell, div_pow, Real.sq_sqrt k.property.le]
  field_simp [hn.ne', k.property.ne'] <;> ring

theorem axisLatticeReservoir_density_of_axis_representatives {d n : ℕ} (δ : ℝ)
    (a : AxisCell d → ℝ) (haM : Measurable a) (ha : ∀ z, 0 ≤ a z)
    (hI : Integrable (fun z => a z^2) (AxisCellVolume d))
    (hC : let s := reservoirGridSpacing (Fin (d+1)) (n+1) δ
      ∀ k : ActiveReservoirIndex s a, ∃ (g : ℝ → ℝ), Continuous g ∧
        axisMarginal (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))
          (latticeCell s a k) =ᵐ[volume] g) :
    ∀ᵐ z ∂(AxisCellVolume d),
      (((n+1 : ℕ) : ℝ) * (∫ y : Fin n → AxisCell d, (axisLatticeReservoir δ a (Fin.cons z y))^2
        ∂(Measure.pi fun _ : Fin n => AxisCellVolume d))) = a z^2 := by
  classical
  let s := reservoirGridSpacing (Fin (d+1)) (n+1) δ
  let N : ℝ := (n+1 : ℕ)
  have hN : 0 < N := by dsimp [N]; positivity
  have hC' : ∀ k : ActiveReservoirIndex s a, ∃ (g : ℝ → ℝ), Continuous g ∧
      axisMarginal (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))
        (latticeCell s a k) =ᵐ[volume] g := hC
  have hb (k : ActiveReservoirIndex s a) (z : AxisCell d) : 0 ≤ latticeCell s a k z :=
    latticeCell_nonneg s a ha k z
  have hci (k : ActiveReservoirIndex s a) : 0 ≤ latticeStateWeight n s a k :=
    Real.sqrt_nonneg _
  have hIcell (k : ActiveReservoirIndex s a) :=
    latticeCell_sq_integrable s a haM hI k
  have hNcell (k : ActiveReservoirIndex s a) := latticeCell_normalized s a k
  filter_upwards [latticeActive_square_sum_ae s a haM hI] with z hz
  let T (k : ActiveReservoirIndex s a) : ℝ :=
    ∫ y : Fin n → AxisCell d, (latticeStateWeight n s a k *
      realCDFSlater (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))
        (latticeCell s a k) (Fin.cons z y))^2
      ∂(Measure.pi fun _ : Fin n => AxisCellVolume d)
  have hT (k : ActiveReservoirIndex s a) : T k = (latticeAmplitude s a k.val z)^2 / N := by
    obtain ⟨g, hg, hAE⟩ := hC' k
    exact latticeWeightedTail_integral s a haM hI k z g hg hAE
  let S : Finset (ActiveReservoirIndex s a) :=
    (gridCorners s ((axisSplit d).symm z)).subtype (fun k => 0 < latticeMass s a k)
  have hsum : Summable T :=
    summable_of_ne_finset_zero (s := S) fun k hk => by
      have hkc : k.val ∉ gridCorners s ((axisSplit d).symm z) := by
        simpa only [S, Finset.mem_subtype] using hk
      rw [hT, latticeAmplitude, gridWeight_eq_zero hkc, zero_mul,
        zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div]
  have hTonelli := mergeRealCDFSlaters_slice_integral (ν := (volume : Measure
    (EuclideanSpace ℝ (Fin d)))) (latticeCell s a) (latticeStateWeight n s a) z
    hci hb hIcell hNcell (fun k => latticeWeightedTail_integrable s a haM hI k z) hsum
  change N * (∫ y : Fin n → AxisCell d,
    (mergeRealCDFSlaters (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (latticeCell s a) (latticeStateWeight n s a) (Fin.cons z y))^2
      ∂(Measure.pi fun _ : Fin n => AxisCellVolume d)) = _
  rw [hTonelli]
  change N * (∑' k, T k) = a z^2
  simp_rw [hT, div_eq_mul_inv]
  rw [tsum_mul_right]
  rw [hz]
  field_simp [hN.ne'] <;> ring

end FermionicReservoir
