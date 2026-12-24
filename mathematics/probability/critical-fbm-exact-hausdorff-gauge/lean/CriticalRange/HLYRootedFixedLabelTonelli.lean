import CriticalRange.HLYRootedAddressShellMass
import CriticalRange.HLYWeightedSectionForwardTonelli
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring

/-!
# Flatten the actual rooted shell placement integrals

The fixed sample labels are a root followed by finite chronological
address sums. Their product Haar measure is transported by measurable
equivalences, not inferred from any independence of the field.
-/

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace CriticalRange

def HLYFlatTailLabel : ℕ → ℕ → Type
  | 0, _ => PEmpty
  | p + 1, m => Fin m ⊕ HLYFlatTailLabel p (m + m)

private def hlyFlatLabelFintype : (p m : ℕ) → Fintype (HLYFlatTailLabel p m)
  | 0, _ => inferInstanceAs (Fintype PEmpty)
  | p + 1, m =>
    letI : Fintype (HLYFlatTailLabel p (m + m)) := hlyFlatLabelFintype p (m + m)
    inferInstanceAs (Fintype (Fin m ⊕ HLYFlatTailLabel p (m + m)))

instance (p m : ℕ) : Fintype (HLYFlatTailLabel p m) := hlyFlatLabelFintype p m

abbrev HLYFlatSampleLabel (p m : ℕ) := Fin m ⊕ HLYFlatTailLabel p m

theorem hly_flat_sample_card (p m : ℕ) :
    Fintype.card (HLYFlatSampleLabel p m) = m * (2 : ℕ) ^ p := by
  induction p generalizing m with
  | zero =>
    change Fintype.card (Fin m ⊕ PEmpty) = m * (2 : ℕ) ^ 0
    simp
  | succ p ih =>
    change Fintype.card (Fin m ⊕ (Fin m ⊕ HLYFlatTailLabel p (m + m))) = m * (2 : ℕ) ^ (p + 1)
    simp only [Fintype.card_sum, Fintype.card_fin]
    have hp := ih (m + m)
    simp only [HLYFlatSampleLabel, Fintype.card_sum, Fintype.card_fin] at hp
    rw [← Nat.add_assoc, hp, pow_succ]
    ring

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Read the actual placement history from a single fixed-label vector. -/
def hlyFlatPlacement :
    (p m : ℕ) → (HLYFlatTailLabel p m → V) → HLYAddressPlacementHistory V p m
  | 0, _, _ => PUnit.unit
  | p + 1, m, z =>
    ⟨fun j => z (Sum.inl j), hlyFlatPlacement p (m + m) (fun j => z (Sum.inr j))⟩

def hlyFlatTailWeight (s : ℕ → ℝ) :
    (p k m : ℕ) → (Fin m → V) → (HLYFlatTailLabel p m → V) → ℝ
  | 0, _, _, _, _ => 1
  | p + 1, k, m, x, z =>
    let y : Fin m → V := fun j => z (Sum.inl j)
    hlyAddressGenerationWeight (s (k + 1)) (s k / 4) x y *
      hlyFlatTailWeight s p (k + 1) (m + m) (hlyAddressExtend x y) (fun j => z (Sum.inr j))

/-- Fixed labels include the one integrated root, not the fixed spatial anchor t. -/
def hlyFlatRootWeight (s : ℕ → ℝ) (p : ℕ) (t : V) (z : HLYFlatSampleLabel p 1 → V) : ℝ :=
  let a := z (Sum.inl (0 : Fin 1))
  hlyAddressEdgeWeight (s 1) (s 0 / 4) t a *
    hlyFlatTailWeight s p 0 1 (fun _ => a) (fun j => z (Sum.inr j))

private theorem hly_flat_edge_nonneg (a b : ℝ) (c z : V) :
    0 ≤ hlyAddressEdgeWeight a b c z := by
  by_cases h : dist z c ∈ Icc a b
  · simp only [hlyAddressEdgeWeight, hlyAddressScalarShell, indicator_of_mem h]
    exact inv_nonneg.mpr (pow_nonneg dist_nonneg _)
  · simp only [hlyAddressEdgeWeight, hlyAddressScalarShell, indicator_of_notMem h, le_refl]

private theorem hly_flat_generation_nonneg {m : ℕ} (a b : ℝ) (x y : Fin m → V) :
    0 ≤ hlyAddressGenerationWeight a b x y :=
  Finset.sum_nonneg fun σ _ => Finset.prod_nonneg fun j _ =>
    hly_flat_edge_nonneg a b (x (σ j)) (y j)

variable [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

private theorem hly_flat_edge_measurable (a b : ℝ) :
    Measurable (fun u : V × V => hlyAddressEdgeWeight a b u.1 u.2) := by
  letI : SecondCountableTopology V :=
    (Module.finBasis ℝ V).equivFunL.toHomeomorph.isEmbedding.secondCountableTopology
  have h0 : Measurable (hlyAddressScalarShell (Module.finrank ℝ V) a b) :=
    ((measurable_id.pow_const _).inv).indicator measurableSet_Icc
  exact h0.comp (continuous_snd.dist continuous_fst).measurable

private theorem hly_flat_generation_measurable {m : ℕ} (a b : ℝ) :
    Measurable (fun u : (Fin m → V) × (Fin m → V) =>
      hlyAddressGenerationWeight a b u.1 u.2) := by
  classical
  unfold hlyAddressGenerationWeight hlyAddressFibreWeight
  refine Finset.measurable_fun_sum _ (fun σ _ => ?_)
  refine Finset.measurable_fun_prod _ (fun j _ => ?_)
  exact (hly_flat_edge_measurable a b).comp
    (((measurable_pi_apply (σ j)).comp measurable_fst).prodMk
      ((measurable_pi_apply j).comp measurable_snd))

private theorem hly_flat_extend_measurable {m : ℕ} :
    Measurable (fun u : (Fin m → V) × (Fin m → V) => hlyAddressExtend u.1 u.2) := by
  refine measurable_pi_iff.2 (fun j => ?_)
  change Measurable (fun u : (Fin m → V) × (Fin m → V) =>
    Sum.elim u.1 u.2 ((finSumFinEquiv : Fin m ⊕ Fin m ≃ Fin (m+m)).symm j))
  cases (finSumFinEquiv : Fin m ⊕ Fin m ≃ Fin (m+m)).symm j with
  | inl i => exact (measurable_pi_apply i).comp measurable_fst
  | inr i => exact (measurable_pi_apply i).comp measurable_snd

theorem hly_flat_tail_weight_measurable (s : ℕ → ℝ) (p k m : ℕ) :
    Measurable (fun u : (Fin m → V) × (HLYFlatTailLabel p m → V) =>
      hlyFlatTailWeight s p k m u.1 u.2) := by
  induction p generalizing k m with
  | zero =>
    change Measurable (fun _ : (Fin m → V) × (HLYFlatTailLabel 0 m → V) => (1 : ℝ))
    exact measurable_const
  | succ p ih =>
    let U := (Fin m → V) × ((Fin m ⊕ HLYFlatTailLabel p (m + m)) → V)
    let Y (u : U) : Fin m → V := fun j => u.2 (Sum.inl j)
    let T (u : U) : HLYFlatTailLabel p (m + m) → V := fun j => u.2 (Sum.inr j)
    change Measurable (fun u : U =>
      hlyAddressGenerationWeight (s (k + 1)) (s k / 4) u.1 (Y u) *
        hlyFlatTailWeight s p (k + 1) (m + m) (hlyAddressExtend u.1 (Y u)) (T u))
    have hY : Measurable Y := measurable_pi_iff.2 fun j =>
      (measurable_pi_apply (Sum.inl j)).comp measurable_snd
    have hT : Measurable T := measurable_pi_iff.2 fun j =>
      (measurable_pi_apply (Sum.inr j)).comp measurable_snd
    have hpair : Measurable (fun u : U => (u.1, Y u)) := measurable_fst.prodMk hY
    exact ((hly_flat_generation_measurable _ _).comp hpair).mul
      ((ih (k + 1) (m + m)).comp ((hly_flat_extend_measurable.comp hpair).prodMk hT))

private theorem hly_address_tail_mass_nonneg (μ : Measure V) (s : ℕ → ℝ)
    (p k m : ℕ) (x : Fin m → V) : 0 ≤ hlyAddressTailMass μ s p k m x := by
  induction p generalizing k m with
  | zero => exact zero_le_one
  | succ p ih =>
    rw [hlyAddressTailMass]
    exact integral_nonneg fun y => mul_nonneg (hly_flat_generation_nonneg _ _ _ _)
      (ih (k + 1) (m + m) (hlyAddressExtend x y))

variable [Nontrivial V]

private theorem hly_flat_generation_integrable (μ : Measure V) [μ.IsAddHaarMeasure] [SigmaFinite μ]
    {m : ℕ} {a b : ℝ} (ha : 0 < a) (x : Fin m → V) :
    Integrable (hlyAddressGenerationWeight a b x) (Measure.pi (fun _ : Fin m => μ)) := by
  classical
  unfold hlyAddressGenerationWeight
  refine integrable_finset_sum _ (fun σ _ => ?_)
  exact Integrable.fintype_prod (fun j => hly_address_edge_weight_integrable μ ha (x (σ j)))

private theorem hly_flat_nested_step_integrable (μ : Measure V) [μ.IsAddHaarMeasure] [SigmaFinite μ]
    (s : ℕ → ℝ) (hPos : ∀ k, 0 < s k) (hStep : ∀ k, s (k + 1) ≤ s k / 8)
    (p k m : ℕ) (x : Fin m → V) (hsep : Pairwise (fun i j => s k ≤ dist (x i) (x j))) :
    Integrable (fun y : Fin m → V =>
      hlyAddressGenerationWeight (s (k + 1)) (s k / 4) x y *
        hlyAddressTailMass μ s p (k + 1) (m + m) (hlyAddressExtend x y))
      (Measure.pi (fun _ : Fin m => μ)) := by
  let A := hlyRootedDoublingFactor (fun j l => (l.factorial : ℝ) * hlyAddressRadialCost μ s j ^ l)
    p (k + 1) (m + m)
  let K := hlyAddressGenerationWeight (s (k + 1)) (s k / 4) x
  have hI : Integrable (fun y : Fin m → V => K y * A) (Measure.pi (fun _ : Fin m => μ)) :=
    (hly_flat_generation_integrable μ (hPos (k + 1)) x).mul_const A
  refine hI.congr (Filter.Eventually.of_forall (fun y => ?_))
  by_cases hy : ∃ σ : Equiv.Perm (Fin m), y ∈ hlyAddressFibre (s (k + 1)) (s k / 4) x σ
  · obtain ⟨σ, hσ⟩ := hy
    have hnext := (hly_address_fibre_nearest_and_next_separated x y σ
      (hPos k) (hStep k) hsep hσ).2
    exact congrArg (fun a : ℝ => K y * a)
      (hly_address_tail_mass_exact μ s hPos hStep p (k + 1) (m + m) (hlyAddressExtend x y) hnext).symm
  · have hz : K y = 0 := hly_address_generation_zero_off_fibres hy
    change K y * A = K y * _
    simp only [hz, zero_mul]

/-- Tonelli for the same old-address state and its single fixed tail vector.
No bound, moment premise, or legacy mass equality is a field of this theorem. -/
theorem hly_flat_tail_lintegral (μ : Measure V) [μ.IsAddHaarMeasure] [SigmaFinite μ]
    (s : ℕ → ℝ) (hPos : ∀ k, 0 < s k) (hStep : ∀ k, s (k + 1) ≤ s k / 8)
    (p k m : ℕ) (x : Fin m → V) (hsep : Pairwise (fun i j => s k ≤ dist (x i) (x j))) :
    (∫⁻ z : HLYFlatTailLabel p m → V, ENNReal.ofReal (hlyFlatTailWeight s p k m x z)
        ∂(Measure.pi fun _ : HLYFlatTailLabel p m => μ)) =
      ENNReal.ofReal (hlyAddressTailMass μ s p k m x) := by
  induction p generalizing k m with
  | zero =>
    change (∫⁻ _ : PEmpty → V, ENNReal.ofReal (1 : ℝ) ∂(Measure.pi fun _ : PEmpty => μ)) =
      ENNReal.ofReal (1 : ℝ)
    simp [Measure.pi_empty_univ]
  | succ p ih =>
    let J := HLYFlatTailLabel p (m + m)
    let A := Fin m → V
    let B := J → V
    let C := Fin (m + m) → V
    let μ1 : Measure A := Measure.pi (fun _ : Fin m => μ)
    let μ2 : Measure B := Measure.pi (fun _ : J => μ)
    letI : SigmaFinite μ2 := (inferInstance : SigmaFinite (Measure.pi (fun _ : J => μ)))
    let ρ : Measure (HLYFlatTailLabel (p + 1) m → V) :=
      Measure.pi (fun _ : HLYFlatTailLabel (p + 1) m => μ)
    let ρSplit : Measure ((Fin m ⊕ J) → V) := Measure.pi (fun _ : Fin m ⊕ J => μ)
    let K : A → ℝ := hlyAddressGenerationWeight (s (k + 1)) (s k / 4) x
    let X : A → C := fun y => hlyAddressExtend x y
    let W : C × B → ℝ :=
      fun q => hlyFlatTailWeight s p (k + 1) (m + m) q.1 q.2
    let F : A × B → ℝ≥0∞ := hlyWeightedSection K X W
    let eSplit : MeasurableEquiv ((Fin m ⊕ J) → V) (A × B) :=
      MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ J => V)
    let e : MeasurableEquiv (HLYFlatTailLabel (p + 1) m → V) (A × B) := eSplit
    have hρ : ρ = ρSplit := rfl
    have hpresSplit : MeasurePreserving eSplit ρSplit (μ1.prod μ2) :=
      measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ J => μ)
    have hpres : MeasurePreserving e ρ (μ1.prod μ2) := by
      rw [hρ] <;>
        exact hpresSplit
    have hK : Measurable K :=
      hly_measurable_fixed_left (A := A) (B := A) (C := ℝ) x
        (fun q : A × A => hlyAddressGenerationWeight (s (k + 1)) (s k / 4) q.1 q.2)
        (hly_flat_generation_measurable (V := V) (m := m) (s (k + 1)) (s k / 4))
    have hX : Measurable X :=
      hly_measurable_fixed_left (A := A) (B := A) (C := C) x
        (fun q : A × A => hlyAddressExtend q.1 q.2)
        (hly_flat_extend_measurable (V := V) (m := m))
    have hW : Measurable W :=
      hly_flat_tail_weight_measurable (V := V) s p (k + 1) (m + m)
    have hForward :
        (∫⁻ z, F (e z) ∂ρ) = ∫⁻ y, ∫⁻ z, F (y, z) ∂μ2 ∂μ1 :=
      hly_weighted_section_forward_lintegral ρ μ1 μ2 (fun z => e z) hpres K X W hK hX hW
    have hFlat (z : HLYFlatTailLabel (p + 1) m → V) :
        ENNReal.ofReal (hlyFlatTailWeight s (p + 1) k m x z) = F (e z) := by
      let zSplit : (Fin m ⊕ J) → V := z
      have he : e z =
          ((fun j : Fin m => zSplit (Sum.inl j)), (fun j : J => zSplit (Sum.inr j))) := rfl
      rw [he] <;>
        (simp only [F, hly_weighted_section_apply, K, X, W, zSplit, hlyFlatTailWeight] <;> rfl)
    have hinner (y : Fin m → V) :
        (∫⁻ z : J → V, F (y, z) ∂μ2) =
          ENNReal.ofReal (K y * hlyAddressTailMass μ s p (k + 1) (m + m) (X y)) := by
      by_cases hy : ∃ σ : Equiv.Perm (Fin m), y ∈ hlyAddressFibre (s (k + 1)) (s k / 4) x σ
      · obtain ⟨σ, hσ⟩ := hy
        have hnext := (hly_address_fibre_nearest_and_next_separated x y σ
          (hPos k) (hStep k) hsep hσ).2
        have hK0 : 0 ≤ K y := hly_flat_generation_nonneg _ _ _ _
        simp only [F, hly_weighted_section_apply, W]
        simp_rw [ENNReal.ofReal_mul hK0]
        rw [lintegral_const_mul' (ENNReal.ofReal (K y)) _ ENNReal.ofReal_ne_top,
          ih (k + 1) (m + m) (X y) hnext]
      · have hz : K y = 0 := hly_address_generation_zero_off_fibres hy
        simp only [F, hly_weighted_section_apply, hz, zero_mul, ENNReal.ofReal_zero] <;>
          exact (MeasureTheory.lintegral_zero (μ := μ2) :
            (∫⁻ _ : J → V, (0 : ℝ≥0∞) ∂μ2) = 0)
    calc
      _ = ∫⁻ z, F (e z) ∂ρ := lintegral_congr hFlat
      _ = ∫⁻ y, ∫⁻ z, F (y, z) ∂μ2 ∂μ1 := hForward
      _ = ∫⁻ y, ENNReal.ofReal (K y * hlyAddressTailMass μ s p (k + 1) (m + m) (X y)) ∂μ1 :=
        lintegral_congr hinner
      _ = _ := by
        rw [hlyAddressTailMass]
        exact (ofReal_integral_eq_lintegral_ofReal
          (hly_flat_nested_step_integrable μ s hPos hStep p k m x hsep)
          (Filter.Eventually.of_forall (fun y => mul_nonneg (hly_flat_generation_nonneg _ _ _ _)
            (hly_address_tail_mass_nonneg μ s _ _ _ (X y))))).symm

/-- Fixed-label root plus all generations, with a single product measure. -/
theorem hly_flat_root_lintegral (μ : Measure V) [μ.IsAddHaarMeasure] [SigmaFinite μ]
    (s : ℕ → ℝ) (hPos : ∀ k, 0 < s k) (hStep : ∀ k, s (k + 1) ≤ s k / 8)
    (p : ℕ) (t : V) :
    (∫⁻ z : HLYFlatSampleLabel p 1 → V, ENNReal.ofReal (hlyFlatRootWeight s p t z)
        ∂(Measure.pi fun _ : HLYFlatSampleLabel p 1 => μ)) =
      ENNReal.ofReal (hlyAddressRootedMass μ s p t) := by
  letI : Unique (Fin 1) := ⟨⟨(0 : Fin 1)⟩, fun i => Subsingleton.elim i 0⟩
  let J := HLYFlatTailLabel p 1
  let μ1 := Measure.pi (fun _ : Fin 1 => μ)
  let μ2 := Measure.pi (fun _ : J => μ)
  let K := hlyAddressEdgeWeight (s 1) (s 0 / 4) t
  let A := hlyRootedDoublingFactor (fun j l => (l.factorial : ℝ) * hlyAddressRadialCost μ s j ^ l)
    p 0 1
  let F (u : (Fin 1 → V) × (J → V)) : ℝ≥0∞ :=
    ENNReal.ofReal (K (u.1 0) * hlyFlatTailWeight s p 0 1 (fun _ => u.1 0) u.2)
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 1 ⊕ J => V)
  let e0 := MeasurableEquiv.funUnique (Fin 1) V
  have hsep (z : V) : Pairwise (fun i j : Fin 1 => s 0 ≤ dist (z : V) z) := by
    intro i j hij
    exact (hij (Subsingleton.elim i j)).elim
  have hconst (z : V) : hlyAddressTailMass μ s p 0 1 (fun _ => z) = A :=
    hly_address_tail_mass_exact μ s hPos hStep p 0 1 _ (hsep z)
  have hA : 0 ≤ A := by
    rw [← hconst t]
    exact hly_address_tail_mass_nonneg μ s _ _ _ _
  have hFm : Measurable F := by
    have hz : Measurable (fun u : (Fin 1 → V) × (J → V) => u.1 0) :=
      (measurable_pi_apply 0).comp measurable_fst
    have hKm : Measurable K :=
      (hly_flat_edge_measurable _ _).comp (measurable_const.prodMk measurable_id)
    have hc : Measurable (fun u : (Fin 1 → V) × (J → V) => (fun _ : Fin 1 => u.1 0)) :=
      measurable_pi_iff.2 fun _ => hz
    exact ENNReal.continuous_ofReal.measurable.comp
      ((hKm.comp hz).mul ((hly_flat_tail_weight_measurable s p 0 1).comp (hc.prodMk measurable_snd)))
  have hinner (f : Fin 1 → V) :
      (∫⁻ z : J → V, F (f,z) ∂μ2) = ENNReal.ofReal (K (f 0) * A) := by
    change (∫⁻ z : J → V,
      ENNReal.ofReal (K (f 0) * hlyFlatTailWeight s p 0 1 (fun _ => f 0) z) ∂μ2) = _
    have hK0 : 0 ≤ K (f 0) := hly_flat_edge_nonneg _ _ _ _
    simp_rw [ENNReal.ofReal_mul hK0]
    rw [lintegral_const_mul' (ENNReal.ofReal (K (f 0))) _ ENNReal.ofReal_ne_top,
      hly_flat_tail_lintegral μ s hPos hStep p 0 1 _ (hsep (f 0)), hconst (f 0)]
  have hI : Integrable (fun z : V => K z * A) μ :=
    (hly_address_edge_weight_integrable μ (hPos 1) t).mul_const A
  calc
    _ = ∫⁻ u, F u ∂(μ1.prod μ2) := by
      change (∫⁻ z : (Fin 1 ⊕ J) → V, F (e z) ∂(Measure.pi fun _ : Fin 1 ⊕ J => μ)) = _
      exact (measurePreserving_sumPiEquivProdPi (fun _ : Fin 1 ⊕ J => μ)).lintegral_comp_emb
        e.measurableEmbedding F
    _ = ∫⁻ f, ∫⁻ z, F (f,z) ∂μ2 ∂μ1 := lintegral_prod F hFm.aemeasurable
    _ = ∫⁻ f : Fin 1 → V, ENNReal.ofReal (K (f 0) * A) ∂μ1 := lintegral_congr hinner
    _ = ∫⁻ z : V, ENNReal.ofReal (K z * A) ∂μ := by
      let G : V → ℝ≥0∞ := fun z => ENNReal.ofReal (K z * A)
      have hEval (f : Fin 1 → V) : e0 f = f 0 := rfl
      have hpres0 : MeasurePreserving e0 μ1 μ := measurePreserving_funUnique μ (Fin 1)
      simpa only [G, hEval] using hpres0.lintegral_comp_emb e0.measurableEmbedding G
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall
        (fun z => mul_nonneg (hly_flat_edge_nonneg _ _ _ z) hA))]
      unfold hlyAddressRootedMass
      congr 1
      exact integral_congr_ae (Filter.Eventually.of_forall (fun z =>
        congrArg (fun u : ℝ => K z * u) (hconst z).symm))

theorem hly_flat_root_lintegral_exact (μ : Measure V) [μ.IsAddHaarMeasure] [SigmaFinite μ]
    (s : ℕ → ℝ) (hPos : ∀ k, 0 < s k) (hStep : ∀ k, s (k + 1) ≤ s k / 8)
    (p : ℕ) (t : V) :
    (∫⁻ z : HLYFlatSampleLabel p 1 → V, ENNReal.ofReal (hlyFlatRootWeight s p t z)
        ∂(Measure.pi fun _ : HLYFlatSampleLabel p 1 => μ)) =
      ENNReal.ofReal (hlyAddressRadialCost μ s 0 *
        (∏ k ∈ Finset.range p, (((2 : ℕ) ^ k).factorial : ℝ) *
          hlyAddressRadialCost μ s k ^ ((2 : ℕ) ^ k))) := by
  rw [hly_flat_root_lintegral μ s hPos hStep, hly_address_rooted_mass_exact μ s hPos hStep]

/-- Fixed count of integrated labels, with a measure-preserving relabel
available for the conventional moment space (Fin (2^p) → V). -/
def hlyFlatRootLabelEquiv (p : ℕ) : HLYFlatSampleLabel p 1 ≃ Fin ((2 : ℕ) ^ p) :=
  Fintype.equivFinOfCardEq (by simpa only [one_mul] using hly_flat_sample_card p 1)

def hlyFlatRootFinReindex (p : ℕ) :
    (Fin ((2 : ℕ) ^ p) → V) ≃ᵐ (HLYFlatSampleLabel p 1 → V) :=
  MeasurableEquiv.piCongrLeft (fun _ : HLYFlatSampleLabel p 1 => V) (hlyFlatRootLabelEquiv p).symm

theorem hly_flat_root_fin_reindex_apply (p : ℕ) (x : Fin ((2 : ℕ) ^ p) → V) :
    hlyFlatRootFinReindex p x = x ∘ hlyFlatRootLabelEquiv p := by
  funext i
  have h := MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : HLYFlatSampleLabel p 1 => V)
    (hlyFlatRootLabelEquiv p).symm x (hlyFlatRootLabelEquiv p i)
  simpa only [hlyFlatRootFinReindex, Equiv.symm_apply_apply, Function.comp_apply] using h

theorem hly_flat_root_fin_measurePreserving (μ : Measure V) [SigmaFinite μ] (p : ℕ) :
    MeasurePreserving (hlyFlatRootFinReindex (V := V) p)
      (Measure.pi (fun _ : Fin ((2 : ℕ) ^ p) => μ)) (Measure.pi (fun _ : HLYFlatSampleLabel p 1 => μ)) :=
  measurePreserving_piCongrLeft (fun _ : HLYFlatSampleLabel p 1 => μ) (hlyFlatRootLabelEquiv p).symm

def hlyFinRootWeight (s : ℕ → ℝ) (p : ℕ) (t : V) (x : Fin ((2 : ℕ) ^ p) → V) : ℝ :=
  hlyFlatRootWeight s p t (x ∘ hlyFlatRootLabelEquiv p)

theorem hly_fin_root_lintegral_exact (μ : Measure V) [μ.IsAddHaarMeasure] [SigmaFinite μ]
    (s : ℕ → ℝ) (hPos : ∀ k, 0 < s k) (hStep : ∀ k, s (k + 1) ≤ s k / 8)
    (p : ℕ) (t : V) :
    (∫⁻ z : Fin ((2 : ℕ) ^ p) → V, ENNReal.ofReal (hlyFinRootWeight s p t z)
        ∂(Measure.pi fun _ : Fin ((2 : ℕ) ^ p) => μ)) =
      ENNReal.ofReal (hlyAddressRadialCost μ s 0 *
        (∏ k ∈ Finset.range p, (((2 : ℕ) ^ k).factorial : ℝ) *
          hlyAddressRadialCost μ s k ^ ((2 : ℕ) ^ k))) := by
  simp only [hlyFinRootWeight, ← hly_flat_root_fin_reindex_apply]
  let G : (HLYFlatSampleLabel p 1 → V) → ℝ≥0∞ :=
    fun z => ENNReal.ofReal (hlyFlatRootWeight s p t z)
  have htransport := (hly_flat_root_fin_measurePreserving μ p).lintegral_comp_emb
    (hlyFlatRootFinReindex (V := V) p).measurableEmbedding G
  exact htransport.trans (hly_flat_root_lintegral_exact μ s hPos hStep p t)

end CriticalRange
