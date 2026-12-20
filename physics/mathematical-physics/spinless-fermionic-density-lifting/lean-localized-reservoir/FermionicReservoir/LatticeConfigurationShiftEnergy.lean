import FermionicReservoir.LatticeTotalLocalizedEnergy
import FermionicReservoir.LatticeCellDifferenceEnergy

/-!
# Physical first-particle L² shift bound for the actual real reservoir

The exact configuration is a Euclidean first particle plus unchanged
axis-chart tail. Only finitely many cell terms contribute at a given first
particle pair; their nonnegative envelopes extend to the full countable
lattice under Tonelli. The active-cell mass cancellation is applied before
summing. This proves the literal spatial finite-difference bound needed to
extract an actual weak derivative of the already exact-density state.
-/
open Set Filter MeasureTheory
open scoped BigOperators ENNReal
namespace FermionicReservoir

set_option maxHeartbeats 800000
variable {d n : ℕ}
private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin (d+1))
private abbrev Config (d n : ℕ) := Fin (n+1) → Euc d
private abbrev MixedTail (d n : ℕ) := Fin n → AxisCell d
private noncomputable abbrev TailVolume (d n : ℕ) : Measure (MixedTail d n) :=
  Measure.pi fun _ : Fin n => AxisCellVolume d

noncomputable def latticeCoordinateDirection (j : Fin (n+1)) (i : Fin (d+1)) : Config d n :=
  Pi.single j (EuclideanSpace.single i (1 : ℝ))

theorem latticeCoordinateDirection_component (j k : Fin (n+1)) (i : Fin (d+1))
    (h : ℝ) (X : Config d n) :
    (X + h • latticeCoordinateDirection j i) k =
      if k = j then physicalCoordinateShift i h (X k) else X k := by
  by_cases hk : k = j
  · subst k
    simp only [Pi.add_apply, Pi.smul_apply, latticeCoordinateDirection, Pi.single_eq_same,
      if_pos rfl, physicalCoordinateShift]
    congr 1
    apply PiLp.ext
    intro r
    by_cases hr : r = i
    · subst r
      simp [EuclideanSpace.single_apply]
    · simp [EuclideanSpace.single_apply, hr, Ne.symm hr]
  · simp [Pi.add_apply, Pi.smul_apply, latticeCoordinateDirection, Pi.single_eq_of_ne, hk]

private noncomputable def mixedTailChart (d n : ℕ) :
    (Fin n → Euc d) ≃ᵐ MixedTail d n :=
  MeasurableEquiv.piCongrRight (fun _ => axisSplit d)

private theorem mixedTailChart_preserving (d n : ℕ) :
    MeasurePreserving (mixedTailChart d n) volume (TailVolume d n) :=
  measurePreserving_pi _ _ (fun _ : Fin n => axisSplit_measurePreserving d)

private noncomputable def mixedConfigurationChart (d n : ℕ) :
    Config d n ≃ᵐ Euc d × MixedTail d n :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Euc d) 0).trans
    ((MeasurableEquiv.refl (Euc d)).prodCongr (mixedTailChart d n))

private theorem mixedConfigurationChart_preserving (d n : ℕ) :
    MeasurePreserving (mixedConfigurationChart d n) volume
      ((volume : Measure (Euc d)).prod (TailVolume d n)) :=
  ((MeasurePreserving.id (volume : Measure (Euc d))).prod (mixedTailChart_preserving d n)).comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => (volume : Measure (Euc d))) 0)

private theorem mixedConfigurationChart_inv_apply (z : Euc d × MixedTail d n) :
    (mixedConfigurationChart d n).symm z =
      Fin.cons z.1 ((mixedTailChart d n).symm z.2) := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j <;> simp [mixedConfigurationChart,
    MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.prodCongr, MeasurableEquiv.trans]

private theorem axisMixedConfigurationChart_inv_apply (z : Euc d × MixedTail d n) :
    axisSplit d ∘ (mixedConfigurationChart d n).symm z = Fin.cons (axisSplit d z.1) z.2 := by
  rw [mixedConfigurationChart_inv_apply]
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp only [Function.comp_apply, Fin.cons_zero]
  · simp only [Function.comp_apply, Fin.cons_succ]
    exact congrFun ((mixedTailChart d n).apply_symm_apply z.2) k

private theorem mixedConfigurationChart_firstShift (i : Fin (d+1)) (h : ℝ)
    (z : Euc d × MixedTail d n) :
    (mixedConfigurationChart d n).symm z + h • latticeCoordinateDirection (0 : Fin (n+1)) i =
      (mixedConfigurationChart d n).symm (physicalCoordinateShift i h z.1, z.2) := by
  rw [mixedConfigurationChart_inv_apply, mixedConfigurationChart_inv_apply]
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simpa only [Fin.cons_zero, eq_self, if_true] using
      (latticeCoordinateDirection_component (0 : Fin (n+1)) 0 i h
        (Fin.cons z.1 ((mixedTailChart d n).symm z.2) : Config d n))
  · simp only [latticeCoordinateDirection_component, Fin.succ_ne_zero, if_false, Fin.cons_succ]

private theorem lattice_first_tail_ennreal_bound {δ : ℝ} (hδ : 0 < δ)
    (a : AxisCell d → ℝ) (haM : Measurable a) (ha : ∀ z, 0 ≤ a z)
    (haI : Integrable (fun z => a z^2) (AxisCellVolume d))
    (i : Fin (d+1)) (q₀ : Euc d → ℝ) (hq₀ : Measurable q₀)
    (hq₀I : Integrable (fun x => q₀ x^2) volume)
    (hW₀ : IsWeakEuclidCoordDerivative (0 : Fin (d+1)) (a ∘ axisSplit d) q₀)
    (h : ℝ) (hh : 0 ≤ h) (x : Euc d) :
    let s := reservoirGridSpacing (Fin (d+1)) (n+1) δ
    ENNReal.ofReal (∫ y : MixedTail d n,
       (axisLatticeReservoir δ a (Fin.cons (axisSplit d (physicalCoordinateShift i h x)) y) -
         axisLatticeReservoir δ a (Fin.cons (axisSplit d x) y))^2 ∂(TailVolume d n)) ≤
      ENNReal.ofReal (8*latticeDetNormalizationSq n) *
        ∑' k : ActiveReservoirIndex s a,
          ENNReal.ofReal (actualLatticeDiffEnvelope n s a i q₀ h k x) := by
  let s := reservoirGridSpacing (Fin (d+1)) (n+1) δ
  have hs : 0 < s := div_pos hδ (by positivity)
  let z := axisSplit d x
  let z' := axisSplit d (physicalCoordinateShift i h x)
  let S := activeTwoPositionCorners s a z z'
  let H (k : ActiveReservoirIndex s a) := actualLatticeDiffEnvelope n s a i q₀ h k x
  let D (k : ActiveReservoirIndex s a) := (latticeStateWeight n s a k)^2 *
    actualCellDifferenceConstant (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))
        (n := n) (latticeCell s a k) z z'
  have hR := axisLatticeReservoir_first_tail_diff_le (n := n) δ a haM ha haI z z'
  change (∫ y : MixedTail d n,
     (axisLatticeReservoir δ a (Fin.cons z' y) - axisLatticeReservoir δ a (Fin.cons z y))^2
       ∂(TailVolume d n)) ≤ 4*∑ k ∈ S, D k at hR
  have hE (k : ActiveReservoirIndex s a) : D k ≤ (2*latticeDetNormalizationSq n)*H k :=
    actualCellDifference_le_physical_envelope (n := n) hs a haM haI i q₀ hq₀ hq₀I hW₀ h hh k x
  have hL : 4*∑ k ∈ S, D k ≤ (8*latticeDetNormalizationSq n)*∑ k ∈ S, H k := by
    calc
      _ ≤ 4*∑ k ∈ S, (2*latticeDetNormalizationSq n)*H k :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun k _ => hE k)) (by norm_num)
      _ = _ := by rw [← Finset.mul_sum]; ring
  calc
    _ ≤ ENNReal.ofReal ((8*latticeDetNormalizationSq n)*∑ k ∈ S, H k) :=
      ENNReal.ofReal_le_ofReal (hR.trans hL)
    _ = ENNReal.ofReal (8*latticeDetNormalizationSq n)*∑ k ∈ S, ENNReal.ofReal (H k) := by
      rw [ENNReal.ofReal_mul (mul_nonneg (by norm_num : 0 ≤ (8 : ℝ)) (latticeDetNormalizationSq_nonneg n)),
        ENNReal.ofReal_sum_of_nonneg (fun k _ => actualLatticeDiffEnvelope_nonneg n s a i q₀ h k x)]
    _ ≤ _ := mul_le_mul_left' (ENNReal.sum_le_tsum S) _

private theorem integrateLatticeDiffEnvelopes {s : ℝ} (hs : 0 < s)
    (a : AxisCell d → ℝ) (ha : Measurable a) (haI : Integrable (fun z => a z^2) (AxisCellVolume d))
    (i : Fin (d+1)) (q q₀ : Euc d → ℝ) (hq : Measurable q)
    (hqI : Integrable (fun x => q x^2) volume)
    (hW : IsWeakEuclidCoordDerivative i (a ∘ axisSplit d) q)
    (hq₀ : Measurable q₀) (hq₀I : Integrable (fun x => q₀ x^2) volume)
    (hW₀ : IsWeakEuclidCoordDerivative (0 : Fin (d+1)) (a ∘ axisSplit d) q₀)
    {h : ℝ} (hh : 0 < h) :
    (∫⁻ x : Euc d, ∑' k : ActiveReservoirIndex s a,
        ENNReal.ofReal (actualLatticeDiffEnvelope n s a i q₀ h k x)) ≤
      ENNReal.ofReal (h^2/(((n+1 : ℕ) : ℝ)) *
        ((actualSineBound (n+1))^2*localizedRootEnergyBound s a q +
        4*(actualSineLipschitz (n+1))^2*localizedRootEnergyBound s a q₀)) := by
  let N : ℝ := ((n+1 : ℕ) : ℝ)
  let Lh : ℝ := h^2/N
  let B : ℝ := (actualSineBound (n+1))^2
  let L : ℝ := 4*(actualSineLipschitz (n+1))^2
  let G := actualLatticeDiffEnvelope n s a i q₀ h
  let A : ActiveReservoirIndex s a → ℝ := fun k => localizedRootEnergy s a i q k.val
  let Z : ActiveReservoirIndex s a → ℝ := fun k => localizedRootEnergy s a 0 q₀ k.val
  have hLh : 0 ≤ Lh := by unfold Lh N; positivity
  have hB : 0 ≤ B := sq_nonneg _
  have hL : 0 ≤ L := by unfold L; positivity
  have hA (k : ActiveReservoirIndex s a) : 0 ≤ A k := localizedRootEnergy_nonneg s a i q k.val
  have hZ (k : ActiveReservoirIndex s a) : 0 ≤ Z k := localizedRootEnergy_nonneg s a 0 q₀ k.val
  have hBM := localizedRootEnergyBound_nonneg s a q
  have hLM := localizedRootEnergyBound_nonneg s a q₀
  have hGT (k : ActiveReservoirIndex s a) :
      (∫⁻ x, ENNReal.ofReal (G k x)) ≤ ENNReal.ofReal (Lh*(B*A k+L*Z k)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (actualLatticeDiffEnvelope_integrable n s a ha haI i q₀ h k)
      (Eventually.of_forall (actualLatticeDiffEnvelope_nonneg n s a i q₀ h k))]
    exact ENNReal.ofReal_le_ofReal (actualLatticeDiffEnvelope_mass_cancel (n := n)
      hs a ha haI i q q₀ hq hqI hW hh k)
  change (∫⁻ x, ∑' k, ENNReal.ofReal (G k x)) ≤ _
  rw [lintegral_tsum (fun k => ((actualLatticeDiffEnvelope_measurable n s a ha i q₀ h k).ennreal_ofReal).aemeasurable)]
  calc
    _ ≤ ∑' k, ENNReal.ofReal (Lh*(B*A k+L*Z k)) := ENNReal.tsum_le_tsum hGT
    _ = (ENNReal.ofReal Lh) *
          ((ENNReal.ofReal B)*(∑' k, ENNReal.ofReal (A k)) +
           (ENNReal.ofReal L)*(∑' k, ENNReal.ofReal (Z k))) := by
      simp_rw [ENNReal.ofReal_mul hLh, ENNReal.ofReal_add (mul_nonneg hB (hA _))
        (mul_nonneg hL (hZ _)), ENNReal.ofReal_mul hB, ENNReal.ofReal_mul hL]
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    _ ≤ (ENNReal.ofReal Lh) * (ENNReal.ofReal B * ENNReal.ofReal (localizedRootEnergyBound s a q) +
          ENNReal.ofReal L * ENNReal.ofReal (localizedRootEnergyBound s a q₀)) := by
      apply mul_le_mul_left'
      apply add_le_add
      · exact mul_le_mul_left' (active_localizedRootEnergy_ennreal_tsum_le hs a ha haI i q hq hqI hW) _
      · exact mul_le_mul_left' (active_localizedRootEnergy_ennreal_tsum_le hs a ha haI 0 q₀ hq₀ hq₀I hW₀) _
    _ = _ := by
      rw [← ENNReal.ofReal_mul hB, ← ENNReal.ofReal_mul hL,
        ← ENNReal.ofReal_add (mul_nonneg hB hBM) (mul_nonneg hL hLM), ← ENNReal.ofReal_mul hLh]

noncomputable def latticeCoordinateEnergyBound (n : ℕ) (s : ℝ) (a : AxisCell d → ℝ)
    (q q₀ : Euc d → ℝ) : ℝ :=
  (8*latticeDetNormalizationSq n)/(((n+1 : ℕ) : ℝ)) *
    ((actualSineBound (n+1))^2*localizedRootEnergyBound s a q +
      4*(actualSineLipschitz (n+1))^2*localizedRootEnergyBound s a q₀)

theorem latticeCoordinateEnergyBound_nonneg (n : ℕ) (s : ℝ) (a : AxisCell d → ℝ)
    (q q₀ : Euc d → ℝ) : 0 ≤ latticeCoordinateEnergyBound n s a q q₀ := by
  have hR := latticeDetNormalizationSq_nonneg n
  have hB := localizedRootEnergyBound_nonneg s a q
  have hZ := localizedRootEnergyBound_nonneg s a q₀
  unfold latticeCoordinateEnergyBound
  positivity

theorem latticeReservoir_first_coordinate_positive_shift_sq_le {δ : ℝ} (hδ : 0 < δ)
    (a : AxisCell d → ℝ) (haM : Measurable a) (ha : ∀ z, 0 ≤ a z)
    (haI : Integrable (fun z => a z^2) (AxisCellVolume d))
    (i : Fin (d+1)) (q q₀ : Euc d → ℝ) (hq : Measurable q)
    (hqI : Integrable (fun x => q x^2) volume)
    (hW : IsWeakEuclidCoordDerivative i (a ∘ axisSplit d) q)
    (hq₀ : Measurable q₀) (hq₀I : Integrable (fun x => q₀ x^2) volume)
    (hW₀ : IsWeakEuclidCoordDerivative (0 : Fin (d+1)) (a ∘ axisSplit d) q₀)
    {h : ℝ} (hh : 0 < h) :
    let s := reservoirGridSpacing (Fin (d+1)) (n+1) δ
    (∫ X : Config d n, (latticeReservoir δ a (X+h • latticeCoordinateDirection 0 i) -
      latticeReservoir δ a X)^2) ≤ h^2 * latticeCoordinateEnergyBound n s a q q₀ := by
  let s := reservoirGridSpacing (Fin (d+1)) (n+1) δ
  have hs : 0 < s := div_pos hδ (by positivity)
  let C := 8*latticeDetNormalizationSq n
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (latticeDetNormalizationSq_nonneg n)
  let E := mixedConfigurationChart d n
  let μ := (volume : Measure (Euc d)).prod (TailVolume d n)
  have hE : MeasurePreserving E.symm μ (volume : Measure (Config d n)) :=
    MeasurePreserving.symm E (mixedConfigurationChart_preserving d n)
  let U (z : Euc d × MixedTail d n) :=
    axisLatticeReservoir δ a (Fin.cons (axisSplit d z.1) z.2)
  let T (z : Euc d × MixedTail d n) := (physicalCoordinateShift i h z.1, z.2)
  let J (z : Euc d × MixedTail d n) := (U (T z)-U z)^2
  have hT : MeasurePreserving T μ μ :=
    (physicalCoordinateShift_preserving i h).prod (MeasurePreserving.id (TailVolume d n))
  have hU (z : Euc d × MixedTail d n) : latticeReservoir δ a (E.symm z) = U z := by
    simp only [latticeReservoir, E, U, axisMixedConfigurationChart_inv_apply]
  let ψ : Config d n → ℝ := latticeReservoir δ a
  have hψU : ψ ∘ E.symm = U := funext hU
  have hψI : Integrable (fun X : Config d n => ψ X^2) volume :=
    (latticeReservoir_sq_integrable_and_norm_of_root (n := n) hδ a haM ha haI q₀ hq₀ hq₀I hW₀).1
  have hψM : Measurable ψ := latticeReservoir_measurable (n := n) δ a haM haI
  have hUI : Integrable (fun z => U z^2) μ := by
    have hSq : (fun X : Config d n => ψ X^2) ∘ E.symm = fun z => U z^2 :=
      funext (fun z => congrArg (fun t : ℝ => t^2) (hU z))
    exact hSq ▸ hE.integrable_comp_of_integrable hψI
  have hUM : Measurable U := hψU ▸ hψM.comp hE.measurable
  have hJI : Integrable J μ := by
    have hTI := hT.integrable_comp_of_integrable hUI
    refine ((hTI.add hUI).const_mul 2).mono' (((hUM.comp hT.measurable).sub hUM).pow_const 2).aestronglyMeasurable ?_
    exact Eventually.of_forall fun z => by
      change ‖(U (T z)-U z)^2‖ ≤ 2*(U (T z)^2+U z^2)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith only [sq_nonneg (U (T z)+U z)]
  let P (X : Config d n) := (ψ (X+h • latticeCoordinateDirection 0 i)-ψ X)^2
  have hPJ : P ∘ E.symm = J := by
    funext z
    change (ψ (E.symm z+h • latticeCoordinateDirection 0 i)-ψ (E.symm z))^2 = (U (T z)-U z)^2
    have hST : E.symm z+h • latticeCoordinateDirection 0 i = E.symm (T z) :=
      mixedConfigurationChart_firstShift i h z
    rw [hST]
    exact congrArg₂ (fun t v : ℝ => (t-v)^2) (hU (T z)) (hU z)
  have hEq : (∫ X : Config d n, P X) = ∫ z, J z ∂μ := by
    have hComp : (∫ z, (P ∘ E.symm) z ∂μ) = ∫ X : Config d n, P X :=
      hE.integral_comp' P
    rw [hPJ] at hComp
    exact hComp.symm
  let G (x : Euc d) := ∫ y, J (x, y) ∂(TailVolume d n)
  have hGI : Integrable G volume := hJI.integral_prod_left
  have hG0 (x : Euc d) : 0 ≤ G x := integral_nonneg fun _ => sq_nonneg _
  let H (x : Euc d) := ∑' k : ActiveReservoirIndex s a,
    ENNReal.ofReal (actualLatticeDiffEnvelope n s a i q₀ h k x)
  have hHM : Measurable H := by
    exact Measurable.ennreal_tsum (fun k => (actualLatticeDiffEnvelope_measurable n s a haM i q₀ h k).ennreal_ofReal)
  have hEnv :
    (∫⁻ x : Euc d, ENNReal.ofReal (G x)) ≤ ENNReal.ofReal (h^2*latticeCoordinateEnergyBound n s a q q₀) := by
    calc
      _ ≤ ∫⁻ x : Euc d, ENNReal.ofReal C * H x := by
        apply lintegral_mono
        intro x
        exact lattice_first_tail_ennreal_bound (n := n) hδ a haM ha haI i q₀ hq₀ hq₀I hW₀ h hh.le x
      _ = ENNReal.ofReal C*(∫⁻ x, H x) := lintegral_const_mul _ hHM
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal (h^2/(((n+1 : ℕ) : ℝ)) *
        ((actualSineBound (n+1))^2*localizedRootEnergyBound s a q +
        4*(actualSineLipschitz (n+1))^2*localizedRootEnergyBound s a q₀)) :=
        mul_le_mul_left' (integrateLatticeDiffEnvelopes (n := n) hs a haM haI i q q₀
          hq hqI hW hq₀ hq₀I hW₀ hh) _
      _ = _ := by
        rw [← ENNReal.ofReal_mul hC]
        congr 1
        unfold latticeCoordinateEnergyBound C
        ring
  change (∫ X : Config d n, P X) ≤ h^2*latticeCoordinateEnergyBound n s a q q₀
  rw [hEq, integral_prod _ hJI]
  change (∫ x, G x) ≤ _
  have hB := latticeCoordinateEnergyBound_nonneg n s a q q₀
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sq_nonneg _) hB)).mp
  rw [ofReal_integral_eq_lintegral_ofReal hGI (Eventually.of_forall hG0)]
  exact hEnv

end FermionicReservoir
