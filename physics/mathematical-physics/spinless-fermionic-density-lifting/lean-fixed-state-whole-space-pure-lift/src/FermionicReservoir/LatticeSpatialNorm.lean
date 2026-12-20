import FermionicReservoir.ReservoirDensityClosure

/-!
# Exact measurable L² norm of the actual localized lattice state

Every fixed first-particle tail is square integrable using the actual
cell support count. Nonnegative sum measurability uses the exact
finite-support-at-a-configuration property; the physical norm is then
integrated via the already proved first particle density. This supplies
the L² premise for a genuine weak-kinetic closure.
-/

open Set Filter MeasureTheory
open scoped ENNReal BigOperators

namespace FermionicReservoir

set_option maxHeartbeats 600000

private theorem measurable_tsum_nonnegative_summable {κ X : Type*}
    [Countable κ] [MeasurableSpace X] (F : κ → X → ℝ)
    (hM : ∀ k, Measurable (F k)) (h0 : ∀ k x, 0 ≤ F k x)
    (hS : ∀ x, Summable (fun k => F k x)) :
    Measurable (fun x => ∑' k, F k x) := by
  have hm : Measurable (fun x => (∑' k, ENNReal.ofReal (F k x)).toReal) :=
    (Measurable.ennreal_tsum (fun k => (hM k).ennreal_ofReal)).ennreal_toReal
  have he (x : X) : (∑' k, ENNReal.ofReal (F k x)).toReal = ∑' k, F k x := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => h0 k x) (hS x),
      ENNReal.toReal_ofReal (tsum_nonneg (fun k => h0 k x))]
  simpa only [he] using hm

private noncomputable def activeAtPosition {d : ℕ}
    (s : ℝ) (a : AxisCell d → ℝ) (z : AxisCell d) : Finset (ActiveReservoirIndex s a) := by
  classical
  exact (gridCorners s ((axisSplit d).symm z)).subtype (fun k => 0 < latticeMass s a k)

private theorem cellSlater_eq_zero_outside_active {d n : ℕ} {s : ℝ}
    (a : AxisCell d → ℝ) (x : Fin (n+1) → AxisCell d)
    (k : ActiveReservoirIndex s a) (hk : k ∉ activeAtPosition s a (x 0)) :
    realCDFSlater (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (latticeCell s a k) x = 0 := by
  classical
  have hNo : k.val ∉ gridCorners s ((axisSplit d).symm (x 0)) := by
    simpa only [activeAtPosition, Finset.mem_subtype] using hk
  apply realCDFSlater_zero_of_amplitude_zero (i := (0 : Fin (n+1)))
  unfold latticeCell latticeAmplitude
  rw [gridWeight_eq_zero hNo, zero_mul, zero_div]

theorem axisLatticeReservoir_measurable {d n : ℕ} (δ : ℝ)
    (a : AxisCell d → ℝ) (ha : Measurable a)
    (hI : Integrable (fun z => a z^2) (AxisCellVolume d)) :
    Measurable (axisLatticeReservoir (n := n) δ a) := by
  classical
  let s := reservoirGridSpacing (Fin (d+1)) (n+1) δ
  let F (k : ActiveReservoirIndex s a) (x : Fin (n+1) → AxisCell d) :=
    latticeStateWeight n s a k * realCDFSlater (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (latticeCell s a k) x
  have hF (k : ActiveReservoirIndex s a) : Measurable (F k) :=
    measurable_const.mul (realCDFSlater_measurable (n := n) (latticeCell s a k)
      (latticeCell_measurable s a ha k) (latticeCell_sq_integrable s a ha hI k))
  have hPlus : Measurable (fun x => ∑' k, (max (F k x) 0)^2) := by
    apply measurable_tsum_nonnegative_summable
    · exact fun k => ((hF k).max measurable_const).pow_const 2
    · exact fun k x => sq_nonneg _
    · intro x
      apply summable_of_ne_finset_zero (s := activeAtPosition s a (x 0))
      intro k hk
      simp [F, cellSlater_eq_zero_outside_active a x k hk]
  have hMinus : Measurable (fun x => ∑' k, (max (-(F k x)) 0)^2) := by
    apply measurable_tsum_nonnegative_summable
    · exact fun k => ((hF k).neg.max measurable_const).pow_const 2
    · exact fun k x => sq_nonneg _
    · intro x
      apply summable_of_ne_finset_zero (s := activeAtPosition s a (x 0))
      intro k hk
      simp [F, cellSlater_eq_zero_outside_active a x k hk]
  exact (hPlus.sqrt).sub (hMinus.sqrt)

theorem axisLatticeReservoir_tail_sq_integrable {d n : ℕ} (δ : ℝ)
    (a : AxisCell d → ℝ) (ha : Measurable a) (ha0 : ∀ z, 0 ≤ a z)
    (hI : Integrable (fun z => a z^2) (AxisCellVolume d)) (z : AxisCell d) :
    Integrable (fun y : Fin n → AxisCell d => (axisLatticeReservoir δ a (Fin.cons z y))^2)
      (Measure.pi fun _ : Fin n => AxisCellVolume d) := by
  classical
  let s := reservoirGridSpacing (Fin (d+1)) (n+1) δ
  let S := activeAtPosition s a z
  let F (k : ActiveReservoirIndex s a) (y : Fin n → AxisCell d) :=
    (latticeStateWeight n s a k * realCDFSlater (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (latticeCell s a k) (Fin.cons z y))^2
  have hEq (y : Fin n → AxisCell d) : (axisLatticeReservoir δ a (Fin.cons z y))^2 =
      ∑ k ∈ S, F k y := by
    let x : Fin (n+1) → AxisCell d := Fin.cons z y
    have hw (k : ActiveReservoirIndex s a) : 0 ≤ latticeStateWeight n s a k := Real.sqrt_nonneg _
    have hb (k : ActiveReservoirIndex s a) (i : Fin (n+1)) : 0 ≤ latticeCell s a k (x i) :=
      latticeCell_nonneg s a ha0 k (x i)
    have hSquare : (axisLatticeReservoir δ a x)^2 = ∑' k, F k y :=
      mergeRealCDFSlaters_square (n := n) (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))
        (latticeCell s a) (latticeStateWeight n s a) x hw hb
        (latticeCell_sq_integrable s a ha hI) (latticeCell_normalized s a)
    change (axisLatticeReservoir δ a x)^2 = _
    rw [hSquare, tsum_eq_sum (s := S)]
    intro k hk
    have hNo : k ∉ activeAtPosition s a (x 0) := by simpa only [x, Fin.cons_zero] using hk
    have hZ := cellSlater_eq_zero_outside_active a x k hNo
    change (latticeStateWeight n s a k *
      realCDFSlater (ν := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (latticeCell s a k) x)^2 = 0
    rw [hZ, mul_zero]
    norm_num
  simp_rw [hEq]
  exact integrable_finset_sum _ (fun k _ => latticeWeightedTail_integrable (n := n) s a ha hI k z)

/-- The actual physical pure lattice state is Borel measurable. -/
theorem latticeReservoir_measurable {d n : ℕ} (δ : ℝ)
    (a : AxisCell d → ℝ) (ha : Measurable a)
    (hI : Integrable (fun z => a z^2) (AxisCellVolume d)) :
    Measurable (latticeReservoir (n := n) δ a) := by
  have hc : Measurable (fun x : Fin (n+1) → EuclideanSpace ℝ (Fin (d+1)) => axisSplit d ∘ x) := by
    rw [measurable_pi_iff]
    intro i
    exact (axisSplit d).measurable.comp (measurable_pi_apply i)
  exact (axisLatticeReservoir_measurable δ a ha hI).comp hc

private theorem physicalTail_sq_integrable {d n : ℕ} (δ : ℝ) (a : AxisCell d → ℝ)
    (ha : Measurable a) (ha0 : ∀ x, 0 ≤ a x)
    (hI : Integrable (fun z => a z^2) (AxisCellVolume d))
    (z : EuclideanSpace ℝ (Fin (d+1))) :
    Integrable (fun y : Fin n → EuclideanSpace ℝ (Fin (d+1)) =>
      (latticeReservoir δ a (Fin.cons z y))^2)
      (Measure.pi fun _ : Fin n => (volume : Measure (EuclideanSpace ℝ (Fin (d+1))))) := by
  let e : (Fin n → EuclideanSpace ℝ (Fin (d+1))) ≃ᵐ (Fin n → AxisCell d) :=
    MeasurableEquiv.piCongrRight (fun _ => axisSplit d)
  have hMP : MeasurePreserving e
      (Measure.pi fun _ : Fin n => (volume : Measure (EuclideanSpace ℝ (Fin (d+1)))))
      (Measure.pi fun _ : Fin n => AxisCellVolume d) :=
    measurePreserving_pi _ _ (fun _ : Fin n => axisSplit_measurePreserving d)
  have hC (y : Fin n → EuclideanSpace ℝ (Fin (d+1))) :
      axisSplit d ∘ Fin.cons z y = Fin.cons (axisSplit d z) (e y) := by
    funext i
    refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
  simpa only [Function.comp_apply, latticeReservoir, hC] using
    hMP.integrable_comp_of_integrable (axisLatticeReservoir_tail_sq_integrable δ a ha ha0 hI
      (axisSplit d z) (n := n))

/-- The norm of the existing physical signed lattice state from the original
root's actual weak derivative, using the exact physical density identity. -/
theorem latticeReservoir_sq_integrable_and_norm_of_root {d n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (a : AxisCell d → ℝ) (haM : Measurable a) (ha : ∀ z, 0 ≤ a z)
    (haI : Integrable (fun z => a z^2) (AxisCellVolume d))
    (q : EuclideanSpace ℝ (Fin (d+1)) → ℝ) (hqM : Measurable q)
    (hqI : Integrable (fun z => q z^2) volume)
    (hWeak : IsWeakEuclidCoordDerivative (0 : Fin (d+1)) (a ∘ axisSplit d) q) :
    Integrable (fun x : Fin (n+1) → EuclideanSpace ℝ (Fin (d+1)) =>
      (latticeReservoir δ a x)^2)
      (Measure.pi fun _ : Fin (n+1) => (volume : Measure (EuclideanSpace ℝ (Fin (d+1))))) ∧
    (∫ x : Fin (n+1) → EuclideanSpace ℝ (Fin (d+1)), (latticeReservoir δ a x)^2
      ∂(Measure.pi fun _ : Fin (n+1) => (volume : Measure (EuclideanSpace ℝ (Fin (d+1)))))) =
      (∫ z, a z^2 ∂(AxisCellVolume d)) / (((n+1:ℕ):ℝ)) := by
  let X := EuclideanSpace ℝ (Fin (d+1))
  let μ := (volume : Measure X)
  let ρ := Measure.pi (fun _ : Fin n => μ)
  let π := Measure.pi (fun _ : Fin (n+1) => μ)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) (0:Fin (n+1))
  have hMP : MeasurePreserving e.symm (μ.prod ρ) π := MeasurePreserving.symm e
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) (0:Fin (n+1)))
  let F (x : Fin (n+1) → X) := (latticeReservoir δ a x)^2
  have hFM : Measurable F := (latticeReservoir_measurable (n := n) δ a haM haI).pow_const 2
  have hc (z : X × (Fin n → X)) : e.symm z = Fin.cons z.1 z.2 := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [e, MeasurableEquiv.piFinSuccAbove]
  let G (z : X × (Fin n → X)) := F (Fin.cons z.1 z.2)
  have hComp : Measurable (F ∘ e.symm) := hFM.comp e.symm.measurable
  have hCG : (F ∘ e.symm) = G := funext fun z => congrArg F (hc z)
  have hGM : Measurable G := hCG ▸ hComp
  let N : ℝ := (n+1 : ℕ)
  have hN : 0 < N := by dsimp [N]; positivity
  have hSpatial := latticeReservoir_exact_euclidean_density_of_input_weakDerivative
    (n := n) hδ a haM ha haI q hqM hqI hWeak
  have hSlice : (fun z : X => ∫ y, G (z,y) ∂ρ) =ᵐ[μ] fun z => a (axisSplit d z)^2/N := by
    filter_upwards [hSpatial] with z hz
    exact (eq_div_iff hN.ne').mpr (by rw [mul_comm]; exact hz)
  have hExpected : Integrable (fun z : X => a (axisSplit d z)^2/N) μ :=
    ((axisSplit_measurePreserving d).integrable_comp_of_integrable haI).div_const _
  have hGP : Integrable G (μ.prod ρ) := by
    apply (integrable_prod_iff hGM.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall (fun z => physicalTail_sq_integrable (n := n) δ a haM ha haI z), ?_⟩
    simp_rw [G,F,Real.norm_of_nonneg (sq_nonneg _)]
    exact hExpected.congr hSlice.symm
  have hF : Integrable F π := (hMP.integrable_comp_emb e.symm.measurableEmbedding).mp (hCG.symm ▸ hGP)
  refine ⟨hF, ?_⟩
  change (∫ x, F x ∂π) = (∫ z, a z^2 ∂(AxisCellVolume d))/N
  rw [← hMP.integral_comp' F]
  change (∫ z, (F ∘ e.symm) z ∂(μ.prod ρ)) = _
  rw [hCG]
  rw [integral_prod _ hGP, integral_congr_ae hSlice, integral_div]
  rw [(axisSplit_measurePreserving d).integral_comp' (fun x => a x^2)]

end FermionicReservoir
