import CriticalRange.HLYRootedFixedLabelTonelli
import CriticalRange.HLYActualRootedFBMEdgeLower
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Literal geometry of the fixed-label shell kernel. The parent and
path returned here are on the same labels used by the product Haar
integral. No original-law producer or Gaussian argument is invoked. -/

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace CriticalRange

private theorem hly_map_rooted_path {I J : Type*} (f : I → J)
    {p : I → Option I} {q : J → Option J}
    (h : ∀ i, q (f i) = (p i).map f) {i : Option I} {L : List I}
    (hl : HLYRootedEdgePath p i L) :
    HLYRootedEdgePath q (i.map f) (L.map f) := by
  induction hl with
  | root => exact HLYRootedEdgePath.root
  | @link i L _ ih =>
    change HLYRootedEdgePath q (some (f i)) (f i :: L.map f)
    apply HLYRootedEdgePath.link
    rw [h i]
    exact ih

def HLYFlatAddressGeometry {I V : Type*} [PseudoMetricSpace V] (t : V)
    (z : I → V) (ell outer budget : ℝ) : Prop :=
  ∃ (parent : I → Option I) (δ : I → ℝ),
    (∀ i, 0 < δ i ∧ δ i ≤ budget) ∧
    (∀ i, ell ≤ dist (z i) ((parent i).elim t z)) ∧
    (∀ i, ∃ L, HLYRootedEdgePath parent (some i) L ∧ (L.map δ).sum ≤ budget) ∧
    (∀ i, dist (z i) t ≤ outer)

theorem hly_flat_address_geometry_reindex {I J V : Type*} [PseudoMetricSpace V] (e : I ≃ J)
    {t : V} {z : J → V} {ell outer budget : ℝ}
    (hG : HLYFlatAddressGeometry t z ell outer budget) :
    HLYFlatAddressGeometry t (z ∘ e) ell outer budget := by
  obtain ⟨p, δ, hδ, hL, hp, hR⟩ := hG
  let q (i : I) := (p (e i)).map e.symm
  have hq (j : J) : q (e.symm j) = (p j).map e.symm := by simp only [q, Equiv.apply_symm_apply]
  have hOpt (u : Option J) : (u.map e.symm).elim t (z ∘ e) = u.elim t z := by
    cases u <;> simp [Function.comp_def]
  refine ⟨q, δ ∘ e, fun i => hδ (e i), ?_, ?_, fun i => hR (e i)⟩
  · intro i
    change ell ≤ dist (z (e i)) (((p (e i)).map e.symm).elim t (z ∘ e))
    rw [hOpt]
    exact hL (e i)
  · intro i
    obtain ⟨L, hP, hW⟩ := hp (e i)
    refine ⟨L.map e.symm, ?_, ?_⟩
    · have hpull := hly_map_rooted_path e.symm hq hP
      change HLYRootedEdgePath q (some (e.symm (e i))) (L.map e.symm) at hpull
      simpa only [Equiv.symm_apply_apply] using hpull
    · simpa only [List.map_map, Function.comp_def, Equiv.apply_symm_apply] using hW

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Old parents are injected into the first half; each new child uses
the old address given by the unique permutation. -/
def hlyFlatExtendedParent {I : Type*} (p : I → Option I) (σ : Equiv.Perm I) : I ⊕ I → Option (I ⊕ I)
  | Sum.inl i => (p i).map Sum.inl
  | Sum.inr j => some (Sum.inl (σ j))

private theorem hly_flat_address_geometry_extend {m : ℕ} {t : V} {x y : Fin m → V}
    {ell outer budget e R w : ℝ} (σ : Equiv.Perm (Fin m))
    (hOld : HLYFlatAddressGeometry t x ell outer budget)
    (he : e ≤ ell) (hR : 0 ≤ R) (hB : 0 ≤ budget) (hw : 0 < w)
    (hy : y ∈ hlyAddressFibre e R x σ) :
    HLYFlatAddressGeometry t (hlyAddressExtend x y) e (outer + R) (budget + w) := by
  obtain ⟨p, δ, hδ, hL, hp, hO⟩ := hOld
  let q := hlyFlatExtendedParent p σ
  let d := Sum.elim δ (fun _ : Fin m => w)
  let z := Sum.elim x y
  have hq (i : Fin m) : q (Sum.inl i) = (p i).map Sum.inl := rfl
  have hOpt (u : Option (Fin m)) : (u.map Sum.inl).elim t z = u.elim t x := by
    cases u <;> rfl
  have hPath (i : Fin m) :
      ∃ L, HLYRootedEdgePath q (some (Sum.inl i)) L ∧ (L.map d).sum ≤ budget := by
    obtain ⟨L, hP, hW⟩ := hp i
    refine ⟨L.map Sum.inl, hly_map_rooted_path Sum.inl hq hP, ?_⟩
    rw [List.map_map]
    exact hW
  have hSum : HLYFlatAddressGeometry t z e (outer + R) (budget + w) := by
    refine ⟨q, d, ?_, ?_, ?_, ?_⟩
    · intro i
      cases i with
      | inl i => exact ⟨(hδ i).1, (hδ i).2.trans (le_add_of_nonneg_right hw.le)⟩
      | inr j => exact ⟨hw, le_add_of_nonneg_left hB⟩
    · intro i
      cases i with
      | inl i =>
        change e ≤ dist (x i) (((p i).map Sum.inl).elim t z)
        rw [hOpt]
        exact he.trans (hL i)
      | inr j => exact (hy j).1
    · intro i
      cases i with
      | inl i =>
        obtain ⟨L, hP, hW⟩ := hPath i
        exact ⟨L, hP, hW.trans (le_add_of_nonneg_right hw.le)⟩
      | inr j =>
        obtain ⟨L, hP, hW⟩ := hPath (σ j)
        refine ⟨Sum.inr j :: L, HLYRootedEdgePath.link (v := Sum.inr j) hP, ?_⟩
        change w + (L.map d).sum ≤ budget + w
        simpa only [add_comm] using add_le_add_left hW w
    · intro i
      cases i with
      | inl i => exact (hO i).trans (le_add_of_nonneg_right hR)
      | inr j =>
        exact (dist_triangle (y j) (x (σ j)) t).trans
          (by simpa only [add_comm] using add_le_add (hy j).2 (hO (σ j)))
  exact hly_flat_address_geometry_reindex
    (finSumFinEquiv : Fin m ⊕ Fin m ≃ Fin (m + m)).symm hSum

def hlyFlatShellFloor (s : ℕ → ℝ) (k : ℕ) : ℝ := s (max 1 k)
def hlyFlatShellCap (s : ℕ → ℝ) (k : ℕ) : ℝ := (15 / 28 : ℝ) * s 0 - (2 / 7 : ℝ) * s k
def hlyFlatWidthBudget (w : ℕ → ℝ) (k : ℕ) : ℝ := ∑ j ∈ Finset.range (k + 1), w j

private theorem hly_flat_geometry_enlarge_cap {I : Type*} {t : V} {z : I → V}
    {ell R R' B : ℝ} (h : HLYFlatAddressGeometry t z ell R B) (hc : R ≤ R') :
    HLYFlatAddressGeometry t z ell R' B := by
  obtain ⟨q, δ, hδ, hL, hp, hR⟩ := h
  exact ⟨q, δ, hδ, hL, hp, fun i => (hR i).trans hc⟩

private def hlyFlatFirstEquiv (m : ℕ) : HLYFlatSampleLabel 0 m ≃ Fin m where
  toFun := Sum.elim id PEmpty.elim
  invFun := Sum.inl
  left_inv := fun j => by
    cases j with
    | inl i => rfl
    | inr i => exact PEmpty.elim i
  right_inv := fun _ => rfl

private def hlyFlatAdvanceEquiv (p m : ℕ) :
    HLYFlatSampleLabel (p + 1) m ≃ HLYFlatSampleLabel p (m + m) :=
  (Equiv.sumAssoc (Fin m) (Fin m) (HLYFlatTailLabel p (m + m))).symm.trans
    (Equiv.sumCongr (finSumFinEquiv : Fin m ⊕ Fin m ≃ Fin (m + m)) (Equiv.refl _))

private theorem hly_flat_advance_old {p m : ℕ} (z : HLYFlatSampleLabel (p + 1) m → V) :
    (fun i => z ((hlyFlatAdvanceEquiv p m).symm (Sum.inl i))) =
      hlyAddressExtend (fun i => z (Sum.inl i)) (fun j => z (Sum.inr (Sum.inl j))) := by
  funext i
  unfold hlyFlatAdvanceEquiv hlyAddressExtend
  change z (Equiv.sumAssoc _ _ _
      (Sum.inl ((finSumFinEquiv : Fin m ⊕ Fin m ≃ Fin (m+m)).symm i))) =
    Sum.elim (fun j => z (Sum.inl j)) (fun j => z (Sum.inr (Sum.inl j)))
      ((finSumFinEquiv : Fin m ⊕ Fin m ≃ Fin (m+m)).symm i)
  cases (finSumFinEquiv : Fin m ⊕ Fin m ≃ Fin (m+m)).symm i <;> rfl

private theorem hly_flat_advance_tail {p m : ℕ} (z : HLYFlatSampleLabel (p + 1) m → V) :
    (fun j => z ((hlyFlatAdvanceEquiv p m).symm (Sum.inr j))) =
      (fun j => z (Sum.inr (Sum.inr j))) := by
  rfl

/-- Forward geometric transport over the same fixed sample vector used in
Tonelli. Every new generation sees exactly its extended old addresses. -/
theorem hly_flat_history_geometry (t : V) (s w : ℕ → ℝ)
    (hPos : ∀ k, 0 < s k) (hStep : ∀ k, s (k + 1) ≤ s k / 8)
    (hW : ∀ k, 0 < w k) (p k m : ℕ) (z : HLYFlatSampleLabel p m → V)
    (α : HLYAddressPermHistory p m)
    (hAd : hlyAddressHistoryAdmissible s p k m (fun i => z (Sum.inl i))
      (hlyFlatPlacement p m (fun j => z (Sum.inr j))) α)
    (hOld : HLYFlatAddressGeometry t (fun i => z (Sum.inl i)) (hlyFlatShellFloor s k)
      (hlyFlatShellCap s k) (hlyFlatWidthBudget w k)) :
    HLYFlatAddressGeometry t z (hlyFlatShellFloor s (k + p)) (hlyFlatShellCap s (k + p))
      (hlyFlatWidthBudget w (k + p)) := by
  induction p generalizing k m with
  | zero =>
    let e := hlyFlatFirstEquiv m
    have hEq : (fun i : Fin m => z (Sum.inl i)) ∘ e = z := by
      funext j
      cases j with
      | inl i => rfl
      | inr i => exact PEmpty.elim i
    rw [← hEq]
    simpa only [Nat.add_zero] using hly_flat_address_geometry_reindex e hOld
  | succ p ih =>
    let x (i : Fin m) := z (Sum.inl i)
    let y (j : Fin m) := z (Sum.inr (Sum.inl j))
    let u (j : HLYFlatTailLabel p (m + m)) := z (Sum.inr (Sum.inr j))
    let e := hlyFlatAdvanceEquiv p m
    let z' := z ∘ e.symm
    change y ∈ hlyAddressFibre (s (k + 1)) (s k / 4) x α.1 ∧
      hlyAddressHistoryAdmissible s p (k + 1) (m + m)
        (hlyAddressExtend x y) (hlyFlatPlacement p (m + m) u) α.2 at hAd
    have hL : (fun i => z' (Sum.inl i)) = hlyAddressExtend x y := hly_flat_advance_old z
    have hT : (fun j => z' (Sum.inr j)) = u := hly_flat_advance_tail z
    have hNextAd : hlyAddressHistoryAdmissible s p (k + 1) (m + m)
        (fun i => z' (Sum.inl i)) (hlyFlatPlacement p (m + m) (fun j => z' (Sum.inr j))) α.2 := by
      rw [hL, hT]
      exact hAd.2
    have hfloor : s (k + 1) ≤ hlyFlatShellFloor s k := by
      by_cases hk : k = 0
      · subst k
        exact le_rfl
      · rw [hlyFlatShellFloor, max_eq_right (Nat.pos_of_ne_zero hk)]
        linarith [hStep k, hPos k]
    have hfloor' : hlyFlatShellFloor s (k + 1) = s (k + 1) := by
      unfold hlyFlatShellFloor
      rw [max_eq_right (by omega : 1 ≤ k + 1)]
    have hcap : hlyFlatShellCap s k + s k / 4 ≤ hlyFlatShellCap s (k + 1) := by
      unfold hlyFlatShellCap
      linarith [hStep k]
    have hbudget : 0 ≤ hlyFlatWidthBudget w k :=
      Finset.sum_nonneg fun i _ => (hW i).le
    have hbudget' : hlyFlatWidthBudget w (k + 1) = hlyFlatWidthBudget w k + w (k + 1) := by
      unfold hlyFlatWidthBudget
      rw [Finset.sum_range_succ]
    have hExt := hly_flat_address_geometry_extend α.1 hOld hfloor
      (div_nonneg (hPos k).le (by norm_num)) hbudget (hW (k + 1)) hAd.1
    have hNextGeom : HLYFlatAddressGeometry t (fun i => z' (Sum.inl i))
        (hlyFlatShellFloor s (k + 1)) (hlyFlatShellCap s (k + 1)) (hlyFlatWidthBudget w (k + 1)) := by
      rw [hL, hfloor', hbudget']
      exact hly_flat_geometry_enlarge_cap hExt hcap
    have hFar := ih (k + 1) (m + m) z' α.2 hNextAd hNextGeom
    have hEq : z' ∘ e = z := by
      funext j
      simp only [z', Function.comp_def, Equiv.symm_apply_apply]
    have hc : k + (p + 1) = k + 1 + p := by omega
    rw [hc, ← hEq]
    exact hly_flat_address_geometry_reindex e hFar

theorem hly_flat_tail_weight_history (s : ℕ → ℝ) (p k m : ℕ) (x : Fin m → V)
    (z : HLYFlatTailLabel p m → V) (hnz : hlyFlatTailWeight s p k m x z ≠ 0) :
    ∃ α, hlyAddressHistoryAdmissible s p k m x (hlyFlatPlacement p m z) α := by
  induction p generalizing k m with
  | zero => exact ⟨PUnit.unit, trivial⟩
  | succ p ih =>
    let y (j : Fin m) := z (Sum.inl j)
    let u (j : HLYFlatTailLabel p (m + m)) := z (Sum.inr j)
    change hlyAddressGenerationWeight (s (k + 1)) (s k / 4) x y *
      hlyFlatTailWeight s p (k + 1) (m + m) (hlyAddressExtend x y) u ≠ 0 at hnz
    have hy : ∃ σ : Equiv.Perm (Fin m), y ∈ hlyAddressFibre (s (k + 1)) (s k / 4) x σ := by
      by_contra h
      have hzero : hlyAddressGenerationWeight (s (k + 1)) (s k / 4) x y = 0 := by
        classical
        unfold hlyAddressGenerationWeight
        refine Finset.sum_eq_zero (fun σ _ => ?_)
        have hEx : ∃ j : Fin m, dist (y j) (x (σ j)) ∉ Icc (s (k + 1)) (s k / 4) := by
          by_contra hEx
          apply h
          refine ⟨σ, ?_⟩
          intro j
          by_contra hj
          exact hEx ⟨j, hj⟩
        obtain ⟨j, hj⟩ := hEx
        unfold hlyAddressFibreWeight
        apply Finset.prod_eq_zero (Finset.mem_univ j)
        simp only [hlyAddressEdgeWeight, hlyAddressScalarShell, indicator_of_notMem hj]
      exact hnz (by rw [hzero, zero_mul])
    have hu : hlyFlatTailWeight s p (k + 1) (m + m) (hlyAddressExtend x y) u ≠ 0 :=
      fun hz => hnz (by rw [hz, mul_zero])
    obtain ⟨σ, hσ⟩ := hy
    obtain ⟨β, hβ⟩ := ih (k + 1) (m + m) (hlyAddressExtend x y) u hu
    exact ⟨(σ, β), hσ, hβ⟩

theorem hly_flat_root_weight_geometry (s w : ℕ → ℝ) (p : ℕ) (t : V)
    (z : HLYFlatSampleLabel p 1 → V) (hPos : ∀ k, 0 < s k)
    (hStep : ∀ k, s (k + 1) ≤ s k / 8) (hW : ∀ k, 0 < w k)
    (hnz : hlyFlatRootWeight s p t z ≠ 0) :
    HLYFlatAddressGeometry t z (hlyFlatShellFloor s p) (hlyFlatShellCap s p)
      (hlyFlatWidthBudget w p) := by
  let a := z (Sum.inl (0 : Fin 1))
  let u (j : HLYFlatTailLabel p 1) := z (Sum.inr j)
  change hlyAddressEdgeWeight (s 1) (s 0 / 4) t a *
    hlyFlatTailWeight s p 0 1 (fun _ => a) u ≠ 0 at hnz
  have hRoot : dist a t ∈ Icc (s 1) (s 0 / 4) := by
    by_contra h
    exact hnz (by simp only [hlyAddressEdgeWeight, hlyAddressScalarShell,
      indicator_of_notMem h, zero_mul])
  have hu : hlyFlatTailWeight s p 0 1 (fun _ => a) u ≠ 0 := fun h => hnz (by rw [h, mul_zero])
  have hx : (fun i : Fin 1 => z (Sum.inl i)) = fun _ => a := by
    funext i
    rw [show i = 0 from Subsingleton.elim i 0]
  obtain ⟨α, hα⟩ := hly_flat_tail_weight_history s p 0 1 (fun _ => a) u hu
  have hAd : hlyAddressHistoryAdmissible s p 0 1 (fun i => z (Sum.inl i))
      (hlyFlatPlacement p 1 (fun j => z (Sum.inr j))) α := by
    rw [hx]
    exact hα
  have hZeroCap : hlyFlatShellCap s 0 = s 0 / 4 := by unfold hlyFlatShellCap; ring
  have hZeroBudget : hlyFlatWidthBudget w 0 = w 0 := by simp [hlyFlatWidthBudget]
  have hInit : HLYFlatAddressGeometry t (fun i : Fin 1 => z (Sum.inl i)) (hlyFlatShellFloor s 0)
      (hlyFlatShellCap s 0) (hlyFlatWidthBudget w 0) := by
    rw [hx, hZeroCap, hZeroBudget]
    refine ⟨fun _ => none, fun _ => w 0, fun _ => ⟨hW 0, le_rfl⟩, fun _ => hRoot.1, ?_,
      fun _ => hRoot.2⟩
    intro i
    refine ⟨[i], HLYRootedEdgePath.link (v := i) HLYRootedEdgePath.root, ?_⟩
    simp
  simpa only [Nat.zero_add] using hly_flat_history_geometry t s w hPos hStep hW p 0 1 z α hAd hInit

/-- Actual vertices, parent edges, rooted paths, and strict open cutoff
on the nonzero support of the same fixed-label kernel. -/
theorem hly_flat_actual_root_witness {N : ℕ} (s w : ℕ → ℝ) (p : ℕ)
    (t : EuclideanSpace ℝ (Fin N)) (z : HLYFlatSampleLabel p 1 → EuclideanSpace ℝ (Fin N))
    (hPos : ∀ k, 0 < s k) (hStep : ∀ k, s (k + 1) ≤ s k / 8) (hW : ∀ k, 0 < w k)
    {r R : ℝ} (hBudget : hlyFlatWidthBudget w p ≤ r) (hCut : (15 / 28 : ℝ) * s 0 < R)
    (hnz : hlyFlatRootWeight s p t z ≠ 0) :
    ∃ (parent : HLYFlatSampleLabel p 1 → Option (HLYFlatSampleLabel p 1))
      (δ : HLYFlatSampleLabel p 1 → ℝ),
      (∀ i, 0 < δ i ∧ δ i ≤ r) ∧
      (∀ i, hlyFlatShellFloor s p ≤ hlyRootedEdgeLength (fun u => u.elim t z) parent i) ∧
      (∀ i, ∃ L, HLYRootedEdgePath parent (some i) L ∧ (L.map δ).sum ≤ r) ∧
      (∀ i, z i ∈ Metric.ball t R) := by
  obtain ⟨parent, δ, hδ, hE, hP, hO⟩ := hly_flat_root_weight_geometry s w p t z hPos hStep hW hnz
  refine ⟨parent, δ, fun i => ⟨(hδ i).1, (hδ i).2.trans hBudget⟩, ?_, ?_, ?_⟩
  · intro i
    simpa only [hlyRootedEdgeLength, dist_eq_norm] using hE i
  · intro i
    obtain ⟨L, hL, hS⟩ := hP i
    exact ⟨L, hL, hS.trans hBudget⟩
  · intro i
    have hO' := hO i
    change dist (z i) t < R
    unfold hlyFlatShellCap at hO'
    exact (hO'.trans (by linarith [hPos p] : (15 / 28 : ℝ) * s 0 - (2 / 7 : ℝ) * s p ≤
      (15 / 28 : ℝ) * s 0)).trans_lt hCut

/-- The conventional Fin-indexed kernel has the same actual geometry
after transporting the parent and width paths along the fixed equivalence. -/
theorem hly_fin_root_weight_geometry [MeasurableSpace V] [BorelSpace V]
    (s w : ℕ → ℝ) (p : ℕ) (t : V) (z : Fin ((2 : ℕ) ^ p) → V)
    (hPos : ∀ k, 0 < s k) (hStep : ∀ k, s (k + 1) ≤ s k / 8) (hW : ∀ k, 0 < w k)
    (hnz : hlyFinRootWeight s p t z ≠ 0) :
    HLYFlatAddressGeometry t z (hlyFlatShellFloor s p) (hlyFlatShellCap s p)
      (hlyFlatWidthBudget w p) := by
  let e := hlyFlatRootLabelEquiv p
  have h := hly_flat_root_weight_geometry s w p t (z ∘ e) hPos hStep hW hnz
  have hh := hly_flat_address_geometry_reindex e.symm h
  have hEq : (z ∘ e) ∘ e.symm = z := by
    funext i
    simp only [Function.comp_def, Equiv.apply_symm_apply]
  simpa only [hEq] using hh

/-- Restriction to the true open parameter ball changes no shell mass.
Each of the 2^p parameter coordinates is restricted, not the external
anchor t. -/
theorem hly_fin_root_lintegral_open_cutoff [Nontrivial V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure] [SigmaFinite μ]
    (s : ℕ → ℝ) (hPos : ∀ k, 0 < s k) (hStep : ∀ k, s (k + 1) ≤ s k / 8)
    (p : ℕ) (t : V) {R : ℝ} (hCut : (15 / 28 : ℝ) * s 0 < R) :
    (∫⁻ z : Fin ((2 : ℕ) ^ p) → V, ENNReal.ofReal (hlyFinRootWeight s p t z)
        ∂(Measure.pi fun _ : Fin ((2 : ℕ) ^ p) => μ.restrict (Metric.ball t R))) =
      ENNReal.ofReal (hlyAddressRadialCost μ s 0 *
        (∏ k ∈ Finset.range p, (((2 : ℕ) ^ k).factorial : ℝ) *
          hlyAddressRadialCost μ s k ^ ((2 : ℕ) ^ k))) := by
  let D : Set (Fin ((2 : ℕ) ^ p) → V) := Set.univ.pi (fun _ => Metric.ball t R)
  let G (z : Fin ((2 : ℕ) ^ p) → V) := ENNReal.ofReal (hlyFinRootWeight s p t z)
  have hsupp : Function.support G ⊆ D := by
    intro z hz
    have hnz : hlyFinRootWeight s p t z ≠ 0 := by
      intro h
      exact hz (by simp only [G, h, ENNReal.ofReal_zero])
    obtain ⟨_, _, _, _, _, hO⟩ := hly_fin_root_weight_geometry s (fun _ => 1) p t z
      hPos hStep (fun _ => zero_lt_one) hnz
    apply Set.mem_pi.2
    intro i _
    have hO' := hO i
    change dist (z i) t < R
    unfold hlyFlatShellCap at hO'
    exact (hO'.trans (by linarith [hPos p] : (15 / 28 : ℝ) * s 0 - (2 / 7 : ℝ) * s p ≤
      (15 / 28 : ℝ) * s 0)).trans_lt hCut
  have hRestr :
      (Measure.pi (fun _ : Fin ((2 : ℕ) ^ p) => μ)).restrict D =
        Measure.pi (fun _ : Fin ((2 : ℕ) ^ p) => μ.restrict (Metric.ball t R)) :=
    Measure.restrict_pi_pi (fun _ => μ) (fun _ => Metric.ball t R)
  change (∫⁻ z, G z ∂(Measure.pi fun _ : Fin ((2 : ℕ) ^ p) => μ.restrict (Metric.ball t R))) = _
  rw [← hRestr, setLIntegral_eq_of_support_subset hsupp]
  exact hly_fin_root_lintegral_exact μ s hPos hStep p t

end CriticalRange
