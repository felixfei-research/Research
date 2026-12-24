import CriticalRange.HLYRootedShellExactBoundary
import CriticalRange.HLYRootedDoublingRecurrence
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Actual weighted address histories for the critical rooted shell

Only the original fixed centre remains outside the integrated labels.
At each rank a permutation assigns every child address to a different
old address. The next address set is a disjoint sum, not a quotient.
The real Haar integral is over the actual new coordinates, and all
nonzero branches arise from pointwise unique admissible permutations.
-/

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace CriticalRange

universe u

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- With the closed shell cutoff included, the negative power is not
integrated at radius zero or off the shell. -/
def hlyAddressScalarShell (n : ℕ) (a b : ℝ) : ℝ → ℝ :=
  (Icc a b).indicator (fun u => (u ^ n)⁻¹)

def hlyAddressEdgeWeight (a b : ℝ) (c z : V) : ℝ :=
  hlyAddressScalarShell (Module.finrank ℝ V) a b (dist z c)

private theorem hly_address_weighted_radial_indicator
    {n : ℕ} (hn : 0 < n) {a b : ℝ} (ha : 0 < a) :
    (Ioi (0 : ℝ)).indicator (fun u => u ^ (n - 1) • hlyAddressScalarShell n a b u) =
      (Icc a b).indicator (fun u => u⁻¹) := by
  funext u
  by_cases hx : u ∈ Icc a b
  · have hu : 0 < u := ha.trans_le hx.1
    rw [indicator_of_mem (show u ∈ Ioi (0 : ℝ) from hu), indicator_of_mem hx,
      hlyAddressScalarShell, indicator_of_mem hx, smul_eq_mul]
    have hn' : n - 1 + 1 = n := Nat.sub_add_cancel (show 1 ≤ n from hn)
    have hp : u ^ n = u ^ (n - 1) * u := by rw [← pow_succ, hn']
    rw [hp]
    field_simp [hu.ne', pow_ne_zero _ hu.ne'] <;> ring
  · rw [indicator_of_notMem hx]
    by_cases hu : u ∈ Ioi (0 : ℝ)
    · simp only [indicator_of_mem hu, hlyAddressScalarShell, indicator_of_notMem hx, smul_zero]
    · exact indicator_of_notMem hu _

variable [Nontrivial V] [FiniteDimensional ℝ V]
variable [MeasurableSpace V] [BorelSpace V]

def hlyAddressHaarConstant (μ : Measure V) : ℝ :=
  (Module.finrank ℝ V : ℝ) * μ.real (Metric.ball (0 : V) 1)

def hlyAddressRadialCost (μ : Measure V) (s : ℕ → ℝ) (k : ℕ) : ℝ :=
  hlyAddressHaarConstant μ * Real.log ((s k / 4) / s (k + 1))

private theorem hly_address_reciprocal_integrable_on {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (fun u : ℝ => u⁻¹) (Icc a b) volume := by
  have hc : ContinuousOn (fun u : ℝ => u⁻¹) (Icc a b) :=
    (continuousOn_inv₀ : ContinuousOn (fun u : ℝ => u⁻¹) ({0}ᶜ : Set ℝ)).mono (fun u hu => by
      simpa only [mem_compl_iff, mem_singleton_iff] using (ha.trans_le hu.1).ne')
  exact hc.integrableOn_compact isCompact_Icc

theorem hly_address_edge_weight_integrable (μ : Measure V) [μ.IsAddHaarMeasure]
    {a b : ℝ} (ha : 0 < a) (c : V) :
    Integrable (hlyAddressEdgeWeight a b c) μ := by
  let n := Module.finrank ℝ V
  have hn : 0 < n := Module.finrank_pos
  have hJ :
      Integrable ((Ioi (0 : ℝ)).indicator (fun u => u ^ (n - 1) • hlyAddressScalarShell n a b u))
        volume := by
    rw [hly_address_weighted_radial_indicator hn ha, integrable_indicator_iff measurableSet_Icc]
    exact hly_address_reciprocal_integrable_on ha
  have hzero : Integrable (fun z : V => hlyAddressScalarShell n a b ‖z‖) μ :=
    (integrable_fun_norm_addHaar μ).2 ((integrable_indicator_iff measurableSet_Ioi).1 hJ)
  have htranslate (z : V) : -c + z = z - c := by rw [sub_eq_add_neg, add_comm]
  change Integrable (fun z : V => hlyAddressScalarShell n a b (dist z c)) μ
  simpa only [dist_eq_norm, htranslate] using hzero.comp_add_left (-c)

/-- The exact closed annulus, including its true outer endpoint. -/
theorem hly_address_edge_weight_integral (μ : Measure V) [μ.IsAddHaarMeasure]
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (c : V) :
    (∫ z, hlyAddressEdgeWeight a b c z ∂μ) = hlyAddressHaarConstant μ * Real.log (b / a) := by
  let n := Module.finrank ℝ V
  have hn : 0 < n := Module.finrank_pos
  have hrad :
      (∫ u in Ioi (0 : ℝ), u ^ (n - 1) • hlyAddressScalarShell n a b u) = Real.log (b / a) := by
    rw [← integral_indicator measurableSet_Ioi, hly_address_weighted_radial_indicator hn ha,
      integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha (ha.trans_le hab)]
  calc
    _ = ∫ z : V, hlyAddressScalarShell n a b ‖z‖ ∂μ := by
      have htranslate (z : V) : -c + z = z - c := by rw [sub_eq_add_neg, add_comm]
      simpa only [hlyAddressEdgeWeight, dist_eq_norm, htranslate, n] using
        (integral_add_left_eq_self (μ := μ) (fun z : V => hlyAddressScalarShell n a b ‖z‖) (-c))
    _ = _ := by
      rw [integral_fun_norm_addHaar μ (hlyAddressScalarShell n a b)]
      change n • (μ.real (Metric.ball (0 : V) 1) *
        (∫ u in Ioi (0 : ℝ), u ^ (n - 1) • hlyAddressScalarShell n a b u)) = _
      simp only [hrad, nsmul_eq_mul, hlyAddressHaarConstant, n, mul_assoc]

/-- The two address halves are retained and reindexed by a genuine finite
equivalence, so no geometric point is duplicated or discarded as a label. -/
def hlyAddressExtend {m : ℕ} (x y : Fin m → V) (i : Fin (m + m)) : V :=
  Sum.elim x y ((finSumFinEquiv : Fin m ⊕ Fin m ≃ Fin (m + m)).symm i)

def hlyAddressFibre {m : ℕ} (a b : ℝ) (x : Fin m → V) (σ : Equiv.Perm (Fin m)) :
    Set (Fin m → V) :=
  { y | ∀ j, dist (y j) (x (σ j)) ∈ Icc a b }

theorem hly_address_fibres_disjoint {m : ℕ} (x : Fin m → V)
    {R a : ℝ} (hR : 0 < R) (hsep : Pairwise (fun i j => R ≤ dist (x i) (x j))) :
    Pairwise (fun σ τ : Equiv.Perm (Fin m) =>
      Disjoint (hlyAddressFibre a (R / 4) x σ) (hlyAddressFibre a (R / 4) x τ)) := by
  intro σ τ hστ
  refine Set.disjoint_left.2 (fun y hyσ hyτ => hστ (Equiv.ext fun j => ?_))
  by_contra hj
  have hdis := hly_rooted_shell_distinct_placement_balls x hR hsep hj
  exact (Set.disjoint_left.1 hdis)
    (show y j ∈ Metric.closedBall (x (σ j)) (R / 4) from (hyσ j).2)
    (show y j ∈ Metric.closedBall (x (τ j)) (R / 4) from (hyτ j).2)

theorem hly_address_fibre_nearest_and_next_separated {m : ℕ} (x y : Fin m → V)
    (σ : Equiv.Perm (Fin m)) {R a : ℝ} (hR : 0 < R) (ha : a ≤ R / 8)
    (hsep : Pairwise (fun i j => R ≤ dist (x i) (x j)))
    (hy : y ∈ hlyAddressFibre a (R / 4) x σ) :
    (∀ j i, σ j ≠ i → dist (y j) (x (σ j)) < dist (y j) (x i)) ∧
      Pairwise (fun i j => a ≤ dist (hlyAddressExtend x y i) (hlyAddressExtend x y j)) := by
  let aligned : Fin m → V := fun j => y (σ.symm j)
  have hOut (j : Fin m) : dist (aligned j) (x j) ≤ R / 4 := by
    simpa only [aligned, Equiv.apply_symm_apply] using (hy (σ.symm j)).2
  have hIn (j : Fin m) : a ≤ dist (aligned j) (x j) := by
    simpa only [aligned, Equiv.apply_symm_apply] using (hy (σ.symm j)).1
  obtain ⟨hn, hs⟩ := hly_rooted_shell_unique_nearest_and_next_spacing x aligned hR ha hsep
    hOut hIn
  refine ⟨fun j i hji => ?_, ?_⟩
  · simpa only [aligned, Equiv.symm_apply_apply] using hn (σ j) i hji
  · let e : Fin m ⊕ Fin m ≃ Fin m ⊕ Fin m := Equiv.sumCongr (Equiv.refl _) σ
    let F : Fin m ⊕ Fin m ≃ Fin (m + m) := finSumFinEquiv
    have hEq (u : Fin m ⊕ Fin m) : Sum.elim x aligned (e u) = Sum.elim x y u := by
      cases u with
      | inl i => rfl
      | inr i =>
        change y (σ.symm (σ i)) = y i
        rw [σ.symm_apply_apply]
    intro i j hij
    change a ≤ dist (Sum.elim x y (F.symm i)) (Sum.elim x y (F.symm j))
    rw [← hEq (F.symm i), ← hEq (F.symm j)]
    exact hs (fun h => hij (F.symm.injective (e.injective h)))

def hlyAddressFibreWeight {m : ℕ} (a b : ℝ) (x : Fin m → V) (σ : Equiv.Perm (Fin m))
    (y : Fin m → V) : ℝ :=
  ∏ j, hlyAddressEdgeWeight a b (x (σ j)) (y j)

def hlyAddressGenerationWeight {m : ℕ} (a b : ℝ) (x y : Fin m → V) : ℝ :=
  ∑ σ : Equiv.Perm (Fin m), hlyAddressFibreWeight a b x σ y

private theorem hly_address_fibre_weight_zero {m : ℕ} {a b : ℝ} {x y : Fin m → V}
    {σ : Equiv.Perm (Fin m)} (hy : y ∉ hlyAddressFibre a b x σ) :
    hlyAddressFibreWeight a b x σ y = 0 := by
  classical
  have hEx : ∃ j : Fin m, dist (y j) (x (σ j)) ∉ Icc a b := by
    by_contra h
    apply hy
    intro j
    by_contra hj
    exact h ⟨j, hj⟩
  obtain ⟨j, hj⟩ := hEx
  unfold hlyAddressFibreWeight
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  simp only [hlyAddressEdgeWeight, hlyAddressScalarShell, indicator_of_notMem hj]

theorem hly_address_generation_zero_off_fibres {m : ℕ} {a b : ℝ} {x y : Fin m → V}
    (hy : ¬ ∃ σ : Equiv.Perm (Fin m), y ∈ hlyAddressFibre a b x σ) :
    hlyAddressGenerationWeight a b x y = 0 := by
  unfold hlyAddressGenerationWeight
  exact Finset.sum_eq_zero fun σ _ => hly_address_fibre_weight_zero (fun hm => hy ⟨σ, hm⟩)

theorem hly_address_generation_on_unique_fibre {m : ℕ} {R a : ℝ} {x y : Fin m → V}
    {σ : Equiv.Perm (Fin m)} (hR : 0 < R) (hsep : Pairwise (fun i j => R ≤ dist (x i) (x j)))
    (hy : y ∈ hlyAddressFibre a (R / 4) x σ) :
    hlyAddressGenerationWeight a (R / 4) x y =
      ∏ j, (dist (y j) (x (σ j)) ^ Module.finrank ℝ V)⁻¹ := by
  classical
  unfold hlyAddressGenerationWeight
  calc
    _ = hlyAddressFibreWeight a (R / 4) x σ y := by
      apply Finset.sum_eq_single σ
      · intro τ _ hτσ
        exact hly_address_fibre_weight_zero
          (fun hz => (Set.disjoint_left.1 (hly_address_fibres_disjoint x hR hsep hτσ)) hz hy)
      · intro hbad
        exact (hbad (Finset.mem_univ σ)).elim
    _ = _ := by
      apply Finset.prod_congr rfl
      intro j _
      simp only [hlyAddressEdgeWeight, hlyAddressScalarShell, indicator_of_mem (hy j)]

theorem hly_address_generation_integral {m : ℕ} (μ : Measure V)
    [μ.IsAddHaarMeasure] [SigmaFinite μ] {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (x : Fin m → V) :
    (∫ y : Fin m → V, hlyAddressGenerationWeight a b x y ∂(Measure.pi fun _ : Fin m => μ)) =
      (m.factorial : ℝ) * (hlyAddressHaarConstant μ * Real.log (b / a)) ^ m := by
  classical
  let C := hlyAddressHaarConstant μ * Real.log (b / a)
  have hI (σ : Equiv.Perm (Fin m)) :
      Integrable (hlyAddressFibreWeight a b x σ) (Measure.pi (fun _ : Fin m => μ)) :=
    Integrable.fintype_prod (fun j => hly_address_edge_weight_integrable μ ha (x (σ j)))
  have hF (σ : Equiv.Perm (Fin m)) :
      (∫ y : Fin m → V, hlyAddressFibreWeight a b x σ y ∂(Measure.pi fun _ : Fin m => μ)) =
        C ^ m := by
    unfold hlyAddressFibreWeight
    rw [integral_fintype_prod_eq_prod (fun j => hlyAddressEdgeWeight a b (x (σ j)))]
    simp only [hly_address_edge_weight_integral μ ha hab, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, C]
  unfold hlyAddressGenerationWeight
  rw [integral_finset_sum Finset.univ (fun σ _ => hI σ)]
  simp only [hF, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul, C]

/-- A finite history of assignments and its successive new coordinate
vectors carry the address count at every generation in their types. -/
def HLYAddressPermHistory : ℕ → ℕ → Type
  | 0, _ => PUnit
  | p + 1, m => Equiv.Perm (Fin m) × HLYAddressPermHistory p (m + m)

def HLYAddressPlacementHistory (V : Type u) : ℕ → ℕ → Type u
  | 0, _ => PUnit
  | p + 1, m => (Fin m → V) × HLYAddressPlacementHistory V p (m + m)

def hlyAddressHistoryAdmissible (s : ℕ → ℝ) :
    (p k m : ℕ) → (Fin m → V) →
      HLYAddressPlacementHistory V p m → HLYAddressPermHistory p m → Prop
  | 0, _, _, _, _, _ => True
  | p + 1, k, m, x, z, α =>
    z.1 ∈ hlyAddressFibre (s (k + 1)) (s k / 4) x α.1 ∧
      hlyAddressHistoryAdmissible s p (k + 1) (m + m) (hlyAddressExtend x z.1) z.2 α.2

theorem hly_address_history_unique (s : ℕ → ℝ) (hPos : ∀ k, 0 < s k)
    (hStep : ∀ k, s (k + 1) ≤ s k / 8) (p k m : ℕ) (x : Fin m → V)
    (hsep : Pairwise (fun i j => s k ≤ dist (x i) (x j)))
    (z : HLYAddressPlacementHistory V p m) (α β : HLYAddressPermHistory p m)
    (hα : hlyAddressHistoryAdmissible s p k m x z α)
    (hβ : hlyAddressHistoryAdmissible s p k m x z β) : α = β := by
  induction p generalizing k m with
  | zero =>
    change (α : PUnit) = (β : PUnit)
    exact @Subsingleton.elim PUnit (inferInstance : Subsingleton PUnit) α β
  | succ p ih =>
    change z.1 ∈ hlyAddressFibre (s (k + 1)) (s k / 4) x α.1 ∧
      hlyAddressHistoryAdmissible s p (k + 1) (m + m) (hlyAddressExtend x z.1) z.2 α.2 at hα
    change z.1 ∈ hlyAddressFibre (s (k + 1)) (s k / 4) x β.1 ∧
      hlyAddressHistoryAdmissible s p (k + 1) (m + m) (hlyAddressExtend x z.1) z.2 β.2 at hβ
    have hf : α.1 = β.1 := by
      by_contra h
      exact (Set.disjoint_left.1 (hly_address_fibres_disjoint x (hPos k) hsep h)) hα.1 hβ.1
    have hs := (hly_address_fibre_nearest_and_next_separated x z.1 α.1
      (hPos k) (hStep k) hsep hα.1).2
    have ht : α.2 = β.2 :=
      ih (k + 1) (m + m) (hlyAddressExtend x z.1) hs z.2 α.2 β.2 hα.2 hβ.2
    exact Prod.ext hf ht

theorem hly_address_history_fibres_disjoint (s : ℕ → ℝ) (hPos : ∀ k, 0 < s k)
    (hStep : ∀ k, s (k + 1) ≤ s k / 8) (p k m : ℕ) (x : Fin m → V)
    (hsep : Pairwise (fun i j => s k ≤ dist (x i) (x j))) :
    Pairwise (fun α β : HLYAddressPermHistory p m =>
      Disjoint {z | hlyAddressHistoryAdmissible s p k m x z α}
        {z | hlyAddressHistoryAdmissible s p k m x z β}) := by
  intro α β h
  exact Set.disjoint_left.2 (fun z hα hβ =>
    h (hly_address_history_unique s hPos hStep p k m x hsep z α β hα hβ))

/-- A geometric, nested integral; not a supplied scalar recurrence. -/
def hlyAddressTailMass (μ : Measure V) (s : ℕ → ℝ) :
    (p k m : ℕ) → (Fin m → V) → ℝ
  | 0, _, _, _ => 1
  | p + 1, k, m, x =>
    ∫ y : Fin m → V,
      hlyAddressGenerationWeight (s (k + 1)) (s k / 4) x y *
        hlyAddressTailMass μ s p (k + 1) (m + m) (hlyAddressExtend x y)
      ∂(Measure.pi fun _ : Fin m => μ)

theorem hly_address_tail_mass_exact (μ : Measure V) [μ.IsAddHaarMeasure] [SigmaFinite μ]
    (s : ℕ → ℝ) (hPos : ∀ k, 0 < s k) (hStep : ∀ k, s (k + 1) ≤ s k / 8)
    (p k m : ℕ) (x : Fin m → V) (hsep : Pairwise (fun i j => s k ≤ dist (x i) (x j))) :
    hlyAddressTailMass μ s p k m x =
      hlyRootedDoublingFactor (fun j l => (l.factorial : ℝ) * hlyAddressRadialCost μ s j ^ l)
        p k m := by
  let F : ℕ → ℕ → ℝ := fun j l => (l.factorial : ℝ) * hlyAddressRadialCost μ s j ^ l
  change hlyAddressTailMass μ s p k m x = hlyRootedDoublingFactor F p k m
  induction p generalizing k m with
  | zero => rfl
  | succ p ih =>
    let A := hlyRootedDoublingFactor F p (k + 1) (m + m)
    let K := hlyAddressGenerationWeight (s (k + 1)) (s k / 4) x
    have hpoint (y : Fin m → V) :
        K y * hlyAddressTailMass μ s p (k + 1) (m + m) (hlyAddressExtend x y) = K y * A := by
      by_cases h : ∃ σ : Equiv.Perm (Fin m), y ∈ hlyAddressFibre (s (k + 1)) (s k / 4) x σ
      · obtain ⟨σ, hy⟩ := h
        have hs := (hly_address_fibre_nearest_and_next_separated x y σ (hPos k)
          (hStep k) hsep hy).2
        exact congrArg (fun u : ℝ => K y * u) (ih (k + 1) (m + m) (hlyAddressExtend x y) hs)
      · have hz : K y = 0 := hly_address_generation_zero_off_fibres h
        simp only [hz, zero_mul]
    have hab : s (k + 1) ≤ s k / 4 := by linarith [hStep k, hPos k]
    have hK : (∫ y : Fin m → V, K y ∂(Measure.pi fun _ : Fin m => μ)) = F k m :=
      hly_address_generation_integral μ (hPos (k + 1)) hab x
    calc
      _ = ∫ y : Fin m → V, K y * hlyAddressTailMass μ s p (k + 1) (m + m) (hlyAddressExtend x y)
          ∂(Measure.pi fun _ : Fin m => μ) := by simp only [hlyAddressTailMass, K]
      _ = ∫ y : Fin m → V, K y * A ∂(Measure.pi fun _ : Fin m => μ) :=
        integral_congr_ae (Filter.Eventually.of_forall hpoint)
      _ = F k m * A := by rw [integral_mul_const, hK]
      _ = _ := by
        change F k m * hlyRootedDoublingFactor F p (k + 1) (m + m) =
          F k m * hlyRootedDoublingFactor F p (k + 1) (2 * m)
        rw [two_mul]

/-- Primary deterministic entry: the root in its own annulus and all
subsequent actual placement integrals. Both root and first generation
have the first radial factor, with separate integrations. -/
def hlyAddressRootedMass (μ : Measure V) (s : ℕ → ℝ) (p : ℕ) (t : V) : ℝ :=
  ∫ z, hlyAddressEdgeWeight (s 1) (s 0 / 4) t z *
    hlyAddressTailMass μ s p 0 1 (fun _ => z) ∂μ

theorem hly_address_rooted_mass_exact (μ : Measure V) [μ.IsAddHaarMeasure] [SigmaFinite μ]
    (s : ℕ → ℝ) (hPos : ∀ k, 0 < s k) (hStep : ∀ k, s (k + 1) ≤ s k / 8)
    (p : ℕ) (t : V) :
    hlyAddressRootedMass μ s p t =
      hlyAddressRadialCost μ s 0 *
        (∏ k ∈ Finset.range p, (((2 : ℕ) ^ k).factorial : ℝ) *
          hlyAddressRadialCost μ s k ^ ((2 : ℕ) ^ k)) := by
  let F : ℕ → ℕ → ℝ := fun j l => (l.factorial : ℝ) * hlyAddressRadialCost μ s j ^ l
  let A := hlyRootedDoublingFactor F p 0 1
  have hconst (z : V) : hlyAddressTailMass μ s p 0 1 (fun _ => z) = A := by
    apply hly_address_tail_mass_exact μ s hPos hStep
    intro i j hij
    exact (hij (Subsingleton.elim _ _)).elim
  have hab : s 1 ≤ s 0 / 4 := by linarith [hStep 0, hPos 0]
  have hroot :
      (∫ z, hlyAddressEdgeWeight (s 1) (s 0 / 4) t z ∂μ) = hlyAddressRadialCost μ s 0 :=
    hly_address_edge_weight_integral μ (hPos 1) hab t
  calc
    _ = ∫ z, hlyAddressEdgeWeight (s 1) (s 0 / 4) t z * A ∂μ := by
      unfold hlyAddressRootedMass
      exact integral_congr_ae (Filter.Eventually.of_forall (fun z =>
        congrArg (fun u : ℝ => hlyAddressEdgeWeight (s 1) (s 0 / 4) t z * u) (hconst z)))
    _ = hlyAddressRadialCost μ s 0 * A := by rw [integral_mul_const, hroot]
    _ = _ := by
      dsimp only [A]
      rw [hly_rooted_doubling_factor_flat]
      simp only [F, Nat.zero_add, Nat.one_mul]

end CriticalRange
