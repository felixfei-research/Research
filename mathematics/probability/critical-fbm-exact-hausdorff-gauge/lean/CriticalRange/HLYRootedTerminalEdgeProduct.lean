import CriticalRange.HLYRootedFixedLabelParent
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! The deterministic weights are tracked on the *same* parent and
width packet that certifies the actual edges and root paths. Products
are not identified using an arbitrary existential geometry witness. -/

noncomputable section

open Set MeasureTheory
open scoped BigOperators

namespace CriticalRange

structure HLYTerminalAddressPacket {I V : Type*} [PseudoMetricSpace V]
    (t : V) (z : I → V) (ell outer budget : ℝ) where
  parent : I → Option I
  width : I → ℝ
  width_ok : ∀ i, 0 < width i ∧ width i ≤ budget
  edge_floor : ∀ i, ell ≤ dist (z i) ((parent i).elim t z)
  paths : ∀ i, ∃ L, HLYRootedEdgePath parent (some i) L ∧ (L.map width).sum ≤ budget
  radius : ∀ i, dist (z i) t ≤ outer

variable {I J V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def hlyTerminalEdgeMass [Fintype I] {t : V} {z : I → V} {ell R B : ℝ}
    (G : HLYTerminalAddressPacket t z ell R B) : ℝ :=
  ∏ i, (dist (z i) ((G.parent i).elim t z) ^ Module.finrank ℝ V)⁻¹

/-- Every denominator in the product corresponds to an actual positive
edge. The positivity check is local, before inverting the natural power. -/
theorem hly_terminal_edge_power_denominator_ne_zero {t : V} {z : I → V} {ell R B : ℝ}
    (G : HLYTerminalAddressPacket t z ell R B) (hEll : 0 < ell) (i : I) :
    dist (z i) ((G.parent i).elim t z) ^ Module.finrank ℝ V ≠ 0 :=
  pow_ne_zero _ (hEll.trans_le (G.edge_floor i)).ne'

def hlyTerminalWidthMass [Fintype I] (g : ℝ → ℝ) {t : V} {z : I → V} {ell R B : ℝ}
    (G : HLYTerminalAddressPacket t z ell R B) : ℝ :=
  ∏ i, g (G.width i)

private theorem hly_terminal_map_path (e : I → J)
    {f : I → Option I} {g : J → Option J} (hp : ∀ i, g (e i) = (f i).map e)
    {i : Option I} {L : List I} (hL : HLYRootedEdgePath f i L) :
    HLYRootedEdgePath g (i.map e) (L.map e) := by
  induction hL with
  | root => exact HLYRootedEdgePath.root
  | @link i L _ ih =>
    change HLYRootedEdgePath g (some (e i)) (e i :: L.map e)
    apply HLYRootedEdgePath.link
    rw [hp i]
    exact ih

private def hlyTerminalReindex (e : I ≃ J) {t : V} {z : J → V} {ell R B : ℝ}
    (G : HLYTerminalAddressPacket t z ell R B) :
    HLYTerminalAddressPacket t (z ∘ e) ell R B where
  parent i := (G.parent (e i)).map e.symm
  width i := G.width (e i)
  width_ok i := G.width_ok (e i)
  edge_floor i := by
    have h (q : Option J) : (q.map e.symm).elim t (z ∘ e) = q.elim t z := by
      cases q <;> simp [Function.comp_def]
    simp only [Function.comp_apply, h]
    exact G.edge_floor (e i)
  paths i := by
    obtain ⟨L, hL, hB⟩ := G.paths (e i)
    let q (i : I) := (G.parent (e i)).map e.symm
    have hq (j : J) : q (e.symm j) = (G.parent j).map e.symm := by
      simp only [q, Equiv.apply_symm_apply]
    have h := hly_terminal_map_path e.symm hq hL
    refine ⟨L.map e.symm, ?_, ?_⟩
    · change HLYRootedEdgePath q (some (e.symm (e i))) (L.map e.symm) at h
      simpa only [Equiv.symm_apply_apply] using h
    · simpa only [List.map_map, Function.comp_def, Equiv.apply_symm_apply] using hB
  radius i := G.radius (e i)

private theorem hly_terminal_reindex_edge [Fintype I] [Fintype J] (e : I ≃ J)
    {t : V} {z : J → V} {ell R B : ℝ} (G : HLYTerminalAddressPacket t z ell R B) :
    hlyTerminalEdgeMass (hlyTerminalReindex e G) = hlyTerminalEdgeMass G := by
  let f (j : J) : ℝ := (dist (z j) ((G.parent j).elim t z) ^ Module.finrank ℝ V)⁻¹
  have h (j : Option J) : (j.map e.symm).elim t (z ∘ e) = j.elim t z := by
    cases j <;> simp [Function.comp_def]
  calc
    _ = ∏ i, f (e i) := by
      apply Finset.prod_congr rfl
      intro i _
      change (dist (z (e i)) (((G.parent (e i)).map e.symm).elim t (z ∘ e)) ^
        Module.finrank ℝ V)⁻¹ = f (e i)
      rw [h]
    _ = _ := e.prod_comp f

private theorem hly_terminal_reindex_width [Fintype I] [Fintype J] (e : I ≃ J)
    (g : ℝ → ℝ) {t : V} {z : J → V} {ell R B : ℝ} (G : HLYTerminalAddressPacket t z ell R B) :
    hlyTerminalWidthMass g (hlyTerminalReindex e G) = hlyTerminalWidthMass g G :=
  e.prod_comp (fun i => g (G.width i))

private def hlyTerminalCast {t : V} {x y : I → V} {ell R B : ℝ} (h : x = y)
    (G : HLYTerminalAddressPacket t x ell R B) : HLYTerminalAddressPacket t y ell R B :=
  h ▸ G

@[simp] private theorem hly_terminal_cast_edge [Fintype I] {t : V} {x y : I → V} {ell R B : ℝ}
    (h : x = y) (G : HLYTerminalAddressPacket t x ell R B) :
    hlyTerminalEdgeMass (hlyTerminalCast h G) = hlyTerminalEdgeMass G := by subst y; rfl

@[simp] private theorem hly_terminal_cast_width [Fintype I] (g : ℝ → ℝ)
    {t : V} {x y : I → V} {ell R B : ℝ}
    (h : x = y) (G : HLYTerminalAddressPacket t x ell R B) :
    hlyTerminalWidthMass g (hlyTerminalCast h G) = hlyTerminalWidthMass g G := by subst y; rfl

private def hlyTerminalRelax {t : V} {x : I → V} {ell ell' R R' B B' : ℝ}
    (G : HLYTerminalAddressPacket t x ell R B) (hL : ell' ≤ ell) (hR : R ≤ R') (hB : B ≤ B') :
    HLYTerminalAddressPacket t x ell' R' B' where
  parent := G.parent
  width := G.width
  width_ok i := ⟨(G.width_ok i).1, (G.width_ok i).2.trans hB⟩
  edge_floor i := hL.trans (G.edge_floor i)
  paths i := by
    obtain ⟨L, hL', hW⟩ := G.paths i
    exact ⟨L, hL', hW.trans hB⟩
  radius i := (G.radius i).trans hR

private def hlyTerminalAppendSum {m : ℕ} {t : V} {x y : Fin m → V}
    {ell R B a b w : ℝ} (G : HLYTerminalAddressPacket t x ell R B)
    (σ : Equiv.Perm (Fin m)) (hA : a ≤ ell) (hb : 0 ≤ b) (hB : 0 ≤ B) (hw : 0 < w)
    (hy : y ∈ hlyAddressFibre a b x σ) :
    HLYTerminalAddressPacket t (Sum.elim x y) a (R + b) (B + w) where
  parent := hlyFlatExtendedParent G.parent σ
  width := Sum.elim G.width (fun _ => w)
  width_ok i := by
    cases i with
    | inl i => exact ⟨(G.width_ok i).1, (G.width_ok i).2.trans (le_add_of_nonneg_right hw.le)⟩
    | inr j => exact ⟨hw, le_add_of_nonneg_left hB⟩
  edge_floor i := by
    cases i with
    | inl i =>
      change a ≤ dist (x i) (((G.parent i).map Sum.inl).elim t (Sum.elim x y))
      have he : ((G.parent i).map Sum.inl).elim t (Sum.elim x y) = (G.parent i).elim t x := by
        cases G.parent i <;> rfl
      rw [he]
      exact hA.trans (G.edge_floor i)
    | inr i => exact (hy i).1
  paths i := by
    let q := hlyFlatExtendedParent G.parent σ
    let δ := Sum.elim G.width (fun _ : Fin m => w)
    have hq (j : Fin m) : q (Sum.inl j) = (G.parent j).map Sum.inl := rfl
    have hOld (j : Fin m) :
        ∃ L, HLYRootedEdgePath q (some (Sum.inl j)) L ∧ (L.map δ).sum ≤ B := by
      obtain ⟨L, hp, hW⟩ := G.paths j
      refine ⟨L.map Sum.inl, hly_terminal_map_path Sum.inl hq hp, ?_⟩
      rw [List.map_map]
      exact hW
    cases i with
    | inl i =>
      obtain ⟨L, hP, hW⟩ := hOld i
      exact ⟨L, hP, hW.trans (le_add_of_nonneg_right hw.le)⟩
    | inr j =>
      obtain ⟨L, hP, hW⟩ := hOld (σ j)
      refine ⟨Sum.inr j :: L, HLYRootedEdgePath.link (v := Sum.inr j) hP, ?_⟩
      change w + (L.map δ).sum ≤ B + w
      simpa only [add_comm] using add_le_add_left hW w
  radius i := by
    cases i with
    | inl i => exact (G.radius i).trans (le_add_of_nonneg_right hb)
    | inr j =>
      exact (dist_triangle (y j) (x (σ j)) t).trans
        (by simpa only [add_comm] using add_le_add (hy j).2 (G.radius (σ j)))

private theorem hly_terminal_append_sum_edge {m : ℕ} {t : V} {x y : Fin m → V}
    {ell R B a b w : ℝ} (G : HLYTerminalAddressPacket t x ell R B)
    (σ : Equiv.Perm (Fin m)) (hA : a ≤ ell) (hb : 0 ≤ b) (hB : 0 ≤ B) (hw : 0 < w)
    (hy : y ∈ hlyAddressFibre a b x σ) :
    hlyTerminalEdgeMass (hlyTerminalAppendSum G σ hA hb hB hw hy) =
      hlyTerminalEdgeMass G * (∏ j, (dist (y j) (x (σ j)) ^ Module.finrank ℝ V)⁻¹) := by
  unfold hlyTerminalEdgeMass
  rw [Fintype.prod_sum_type]
  refine congrArg₂ (· * ·) ?_ rfl
  apply Finset.prod_congr rfl
  intro j _
  change (dist (x j) (((G.parent j).map Sum.inl).elim t (Sum.elim x y)) ^
      Module.finrank ℝ V)⁻¹ = _
  cases G.parent j <;> rfl

private theorem hly_terminal_append_sum_width {m : ℕ} (g : ℝ → ℝ) {t : V} {x y : Fin m → V}
    {ell R B a b w : ℝ} (G : HLYTerminalAddressPacket t x ell R B)
    (σ : Equiv.Perm (Fin m)) (hA : a ≤ ell) (hb : 0 ≤ b) (hB : 0 ≤ B) (hw : 0 < w)
    (hy : y ∈ hlyAddressFibre a b x σ) :
    hlyTerminalWidthMass g (hlyTerminalAppendSum G σ hA hb hB hw hy) =
      hlyTerminalWidthMass g G * (g w) ^ m := by
  unfold hlyTerminalWidthMass
  rw [Fintype.prod_sum_type]
  change (∏ j, g (G.width j)) * (∏ _j : Fin m, g w) = _
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private def hlyTerminalFirstEquiv (m : ℕ) : HLYFlatSampleLabel 0 m ≃ Fin m where
  toFun := Sum.elim id PEmpty.elim
  invFun := Sum.inl
  left_inv := fun z => by
    cases z with
    | inl i => rfl
    | inr i => exact PEmpty.elim i
  right_inv := fun _ => rfl

private def hlyTerminalNextEquiv (p m : ℕ) :
    HLYFlatSampleLabel (p + 1) m ≃ HLYFlatSampleLabel p (m + m) :=
  (Equiv.sumAssoc (Fin m) (Fin m) (HLYFlatTailLabel p (m + m))).symm.trans
    (Equiv.sumCongr (finSumFinEquiv : Fin m ⊕ Fin m ≃ Fin (m + m)) (Equiv.refl _))

private theorem hly_terminal_next_points {p m : ℕ} (x : Fin m → V) (z : HLYFlatTailLabel (p + 1) m → V) :
    Sum.elim (hlyAddressExtend x (fun j => z (Sum.inl j))) (fun j => z (Sum.inr j)) ∘
        hlyTerminalNextEquiv p m = Sum.elim x z := by
  let F : Fin m ⊕ Fin m ≃ Fin (m + m) := finSumFinEquiv
  funext i
  cases i with
  | inl i =>
    change Sum.elim x (fun j => z (Sum.inl j)) (F.symm (F (Sum.inl i))) = x i
    rw [F.symm_apply_apply]
    rfl
  | inr i =>
    cases i with
    | inl i =>
      change Sum.elim x (fun j => z (Sum.inl j)) (F.symm (F (Sum.inr i))) = z (Sum.inl i)
      rw [F.symm_apply_apply]
      rfl
    | inr i => rfl

/-- Explicit birth-width multiplicity, excluding the separate root. -/
def hlyTerminalBirthTail (g : ℝ → ℝ) (w : ℕ → ℝ) : ℕ → ℕ → ℕ → ℝ :=
  hlyRootedDoublingFactor (fun k m => g (w (k + 1)) ^ m)

def hlyTerminalRootBirthProduct (g : ℝ → ℝ) (w : ℕ → ℝ) (p : ℕ) : ℝ :=
  g (w 0) * ∏ k ∈ Finset.range p, g (w (k + 1)) ^ ((2 : ℕ) ^ k)

/-- The actual selected fibre gives both the next metric separation and the
untruncated finite edge product. No Haar, dimension, or nontrivial class
is needed for these two facts. -/
private theorem hly_terminal_selected_fibre_metric {m : ℕ} (x y : Fin m → V)
    (σ : Equiv.Perm (Fin m)) {R a : ℝ} (hR : 0 < R) (ha : a ≤ R / 8)
    (hsep : Pairwise (fun i j => R ≤ dist (x i) (x j)))
    (hy : y ∈ hlyAddressFibre a (R / 4) x σ) :
    Pairwise (fun i j => a ≤ dist (hlyAddressExtend x y i) (hlyAddressExtend x y j)) ∧
      hlyAddressGenerationWeight a (R / 4) x y =
        ∏ j, (dist (y j) (x (σ j)) ^ Module.finrank ℝ V)⁻¹ := by
  classical
  constructor
  · let aligned : Fin m → V := fun j => y (σ.symm j)
    have hOut (j : Fin m) : dist (aligned j) (x j) ≤ R / 4 := by
      simpa only [aligned, Equiv.apply_symm_apply] using (hy (σ.symm j)).2
    have hIn (j : Fin m) : a ≤ dist (aligned j) (x j) := by
      simpa only [aligned, Equiv.apply_symm_apply] using (hy (σ.symm j)).1
    have hs := (hly_rooted_shell_unique_nearest_and_next_spacing
      x aligned hR ha hsep hOut hIn).2
    let e : Fin m ⊕ Fin m ≃ Fin m ⊕ Fin m := Equiv.sumCongr (Equiv.refl _) σ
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
  · unfold hlyAddressGenerationWeight
    calc
      _ = hlyAddressFibreWeight a (R / 4) x σ y := by
        apply Finset.sum_eq_single σ
        · intro τ _ hτσ
          have hEx : ∃ j : Fin m, dist (y j) (x (τ j)) ∉ Icc a (R / 4) := by
            by_contra hEx
            apply hτσ
            refine Equiv.ext fun j => ?_
            by_contra hj
            have hτj : dist (y j) (x (τ j)) ∈ Icc a (R / 4) := by
              by_contra hbad
              exact hEx ⟨j, hbad⟩
            have hdis := hly_rooted_shell_distinct_placement_balls x hR hsep hj
            exact (Set.disjoint_left.1 hdis)
              (show y j ∈ Metric.closedBall (x (τ j)) (R / 4) from hτj.2)
              (show y j ∈ Metric.closedBall (x (σ j)) (R / 4) from (hy j).2)
          obtain ⟨j, hj⟩ := hEx
          unfold hlyAddressFibreWeight
          apply Finset.prod_eq_zero (Finset.mem_univ j)
          simp only [hlyAddressEdgeWeight, hlyAddressScalarShell, indicator_of_notMem hj]
        · intro hbad
          exact (hbad (Finset.mem_univ σ)).elim
      _ = _ := by
        apply Finset.prod_congr rfl
        intro j _
        simp only [hlyAddressEdgeWeight, hlyAddressScalarShell, indicator_of_mem (hy j)]

private theorem hly_terminal_tail_packet (s w : ℕ → ℝ) (g : ℝ → ℝ)
    (hPos : ∀ k, 0 < s k) (hStep : ∀ k, s (k + 1) ≤ s k / 8) (hW : ∀ k, 0 < w k)
    {t : V} (p k m : ℕ) (x : Fin m → V) (z : HLYFlatTailLabel p m → V)
    (hsep : Pairwise (fun i j => s k ≤ dist (x i) (x j)))
    (G : HLYTerminalAddressPacket t x (hlyFlatShellFloor s k) (hlyFlatShellCap s k) (hlyFlatWidthBudget w k))
    (hnz : hlyFlatTailWeight s p k m x z ≠ 0) :
    ∃ Q : HLYTerminalAddressPacket t (Sum.elim x z) (hlyFlatShellFloor s (k+p))
        (hlyFlatShellCap s (k+p)) (hlyFlatWidthBudget w (k+p)),
      hlyTerminalEdgeMass Q = hlyTerminalEdgeMass G * hlyFlatTailWeight s p k m x z ∧
      hlyTerminalWidthMass g Q = hlyTerminalWidthMass g G * hlyTerminalBirthTail g w p k m := by
  induction p generalizing k m with
  | zero =>
    let e := hlyTerminalFirstEquiv m
    have he : x ∘ e = Sum.elim x z := by
      funext i
      cases i with
      | inl i => rfl
      | inr i => exact PEmpty.elim i
    refine ⟨hlyTerminalCast he (hlyTerminalReindex e G), ?_, ?_⟩
    · simp only [hly_terminal_cast_edge, hly_terminal_reindex_edge, hlyFlatTailWeight, mul_one]
    · simp only [hly_terminal_cast_width, hly_terminal_reindex_width, hlyTerminalBirthTail,
        hlyRootedDoublingFactor, mul_one]
  | succ p ih =>
    let y (j : Fin m) := z (Sum.inl j)
    let u (j : HLYFlatTailLabel p (m + m)) := z (Sum.inr j)
    let X := hlyAddressExtend x y
    let K := hlyAddressGenerationWeight (s (k + 1)) (s k / 4) x y
    obtain ⟨α, hα⟩ := hly_flat_tail_weight_history s (p + 1) k m x z hnz
    let σ : Equiv.Perm (Fin m) := α.1
    have hσ : y ∈ hlyAddressFibre (s (k + 1)) (s k / 4) x σ := by
      change y ∈ hlyAddressFibre (s (k + 1)) (s k / 4) x α.1 ∧
        hlyAddressHistoryAdmissible s p (k + 1) (m + m) X (hlyFlatPlacement p (m + m) u) α.2 at hα
      exact hα.1
    change K * hlyFlatTailWeight s p (k + 1) (m + m) X u ≠ 0 at hnz
    have hu : hlyFlatTailWeight s p (k + 1) (m+m) X u ≠ 0 := fun h => hnz (by rw [h, mul_zero])
    have hSelected := hly_terminal_selected_fibre_metric x y σ (hPos k) (hStep k) hsep hσ
    have hsNext := hSelected.1
    have hFloor : s (k + 1) ≤ hlyFlatShellFloor s k := by
      by_cases hk : k = 0
      · subst k; exact le_rfl
      · rw [hlyFlatShellFloor, max_eq_right (Nat.pos_of_ne_zero hk)]
        linarith [hStep k, hPos k]
    have hFloor' : hlyFlatShellFloor s (k + 1) ≤ s (k + 1) := by
      simp only [hlyFlatShellFloor, max_eq_right (by omega : 1 ≤ k + 1), le_refl]
    have hCap : hlyFlatShellCap s k + s k / 4 ≤ hlyFlatShellCap s (k + 1) := by
      unfold hlyFlatShellCap
      linarith [hStep k]
    have hB : 0 ≤ hlyFlatWidthBudget w k :=
      Finset.sum_nonneg (fun i _ => (hW i).le)
    have hB' : hlyFlatWidthBudget w k + w (k + 1) ≤ hlyFlatWidthBudget w (k + 1) := by
      unfold hlyFlatWidthBudget
      exact le_of_eq (Finset.sum_range_succ w (k + 1)).symm
    let Qsum := hlyTerminalAppendSum G σ hFloor (div_nonneg (hPos k).le (by norm_num))
      hB (hW (k + 1)) hσ
    let Qext := hlyTerminalReindex
      (finSumFinEquiv : Fin m ⊕ Fin m ≃ Fin (m+m)).symm Qsum
    let Gnext := hlyTerminalRelax Qext hFloor' hCap hB'
    have he : hlyTerminalEdgeMass Gnext = hlyTerminalEdgeMass G * K := by
      change hlyTerminalEdgeMass Qext = _
      rw [hly_terminal_reindex_edge]
      rw [hly_terminal_append_sum_edge]
      exact congrArg (fun q : ℝ => hlyTerminalEdgeMass G * q) hSelected.2.symm
    have hw : hlyTerminalWidthMass g Gnext = hlyTerminalWidthMass g G * g (w (k + 1)) ^ m := by
      change hlyTerminalWidthMass g Qext = _
      rw [hly_terminal_reindex_width, hly_terminal_append_sum_width]
    obtain ⟨Q, hE, hD⟩ :=
      ih (k + 1) (m + m) X u hsNext Gnext hu
    let e := hlyTerminalNextEquiv p m
    have hpoints : Sum.elim X u ∘ e = Sum.elim x z := hly_terminal_next_points x z
    have hk : k + (p + 1) = k + 1 + p := by omega
    rw [hk]
    refine ⟨hlyTerminalCast hpoints (hlyTerminalReindex e Q), ?_, ?_⟩
    · rw [hly_terminal_cast_edge, hly_terminal_reindex_edge, hE, he]
      change (hlyTerminalEdgeMass G * K) * hlyFlatTailWeight s p (k + 1) (m + m) X u =
        hlyTerminalEdgeMass G * (K * hlyFlatTailWeight s p (k + 1) (m + m) X u)
      exact mul_assoc _ _ _
    · rw [hly_terminal_cast_width, hly_terminal_reindex_width, hD, hw]
      change (hlyTerminalWidthMass g G * g (w (k + 1)) ^ m) *
          hlyRootedDoublingFactor (fun k l => g (w (k + 1)) ^ l) p (k + 1) (m + m) =
        hlyTerminalWidthMass g G * (g (w (k + 1)) ^ m *
          hlyRootedDoublingFactor (fun k l => g (w (k + 1)) ^ l) p (k + 1) (2*m))
      rw [two_mul, mul_assoc]

private def hlyTerminalRootPacket (s w : ℕ → ℝ) (t a : V)
    (h : dist a t ∈ Icc (s 1) (s 0 / 4)) (hw : 0 < w 0) :
    HLYTerminalAddressPacket t (fun _ : Fin 1 => a) (hlyFlatShellFloor s 0) (hlyFlatShellCap s 0)
      (hlyFlatWidthBudget w 0) where
  parent _ := none
  width _ := w 0
  width_ok _ := ⟨hw, by simp [hlyFlatWidthBudget]⟩
  edge_floor _ := h.1
  paths i := ⟨[i], HLYRootedEdgePath.link (v := i) HLYRootedEdgePath.root, by
    simp [hlyFlatWidthBudget]⟩
  radius _ := by
    have hEq : hlyFlatShellCap s 0 = s 0 / 4 := by unfold hlyFlatShellCap; ring
    rw [hEq]
    exact h.2

theorem hly_flat_terminal_product_packet (s w : ℕ → ℝ) (g : ℝ → ℝ)
    (hPos : ∀ k, 0 < s k) (hStep : ∀ k, s (k + 1) ≤ s k / 8) (hW : ∀ k, 0 < w k)
    (t : V) (p : ℕ) (z : HLYFlatSampleLabel p 1 → V) (hnz : hlyFlatRootWeight s p t z ≠ 0) :
    ∃ G : HLYTerminalAddressPacket t z (hlyFlatShellFloor s p)
        (hlyFlatShellCap s p) (hlyFlatWidthBudget w p),
      hlyTerminalEdgeMass G = hlyFlatRootWeight s p t z ∧
      hlyTerminalWidthMass g G = hlyTerminalRootBirthProduct g w p := by
  let a := z (Sum.inl (0 : Fin 1))
  let u (j : HLYFlatTailLabel p 1) := z (Sum.inr j)
  let D := hlyAddressEdgeWeight (s 1) (s 0 / 4) t a
  change D * hlyFlatTailWeight s p 0 1 (fun _ => a) u ≠ 0 at hnz
  have ha : dist a t ∈ Icc (s 1) (s 0 / 4) := by
    by_contra h
    exact hnz (by simp only [D, hlyAddressEdgeWeight, hlyAddressScalarShell, indicator_of_notMem h, zero_mul])
  have hu : hlyFlatTailWeight s p 0 1 (fun _ => a) u ≠ 0 := fun h => hnz (by rw [h, mul_zero])
  let G := hlyTerminalRootPacket s w t a ha (hW 0)
  have hs : Pairwise (fun i j : Fin 1 => s 0 ≤ dist a a) := by
    intro i j hij
    exact (hij (Subsingleton.elim i j)).elim
  have htail := hly_terminal_tail_packet s w g hPos hStep hW p 0 1 (fun _ => a) u hs G hu
  obtain ⟨Q₀, he₀, hw₀⟩ := htail
  let Q : HLYTerminalAddressPacket t (Sum.elim (fun _ : Fin 1 => a) u)
      (hlyFlatShellFloor s p) (hlyFlatShellCap s p) (hlyFlatWidthBudget w p) :=
    hlyTerminalRelax Q₀ (by simp only [Nat.zero_add, le_refl])
      (by simp only [Nat.zero_add, le_refl]) (by simp only [Nat.zero_add, le_refl])
  have he : hlyTerminalEdgeMass Q = hlyTerminalEdgeMass G *
      hlyFlatTailWeight s p 0 1 (fun _ => a) u := by
    change hlyTerminalEdgeMass Q₀ = _
    exact he₀
  have hw : hlyTerminalWidthMass g Q = hlyTerminalWidthMass g G *
      hlyTerminalBirthTail g w p 0 1 := by
    change hlyTerminalWidthMass g Q₀ = _
    exact hw₀
  have hpts : Sum.elim (fun _ : Fin 1 => a) u = z := by
    funext i
    cases i with
    | inr i => rfl
    | inl i =>
      rw [show i = 0 from Subsingleton.elim i 0]
      rfl
  have hG : hlyTerminalEdgeMass G = D := by
    unfold hlyTerminalEdgeMass
    rw [Fin.prod_univ_one]
    simp only [G, hlyTerminalRootPacket, D, hlyAddressEdgeWeight, hlyAddressScalarShell,
      indicator_of_mem ha] <;> rfl
  have hW0 : hlyTerminalWidthMass g G = g (w 0) := by
    unfold hlyTerminalWidthMass
    calc
      _ = g (G.width (0 : Fin 1)) := Fin.prod_univ_one _
      _ = _ := rfl
  have hE : hlyTerminalEdgeMass (hlyTerminalCast hpts Q) = hlyFlatRootWeight s p t z := by
    rw [hly_terminal_cast_edge, he, hG] <;> rfl
  have hD : hlyTerminalWidthMass g (hlyTerminalCast hpts Q) = hlyTerminalRootBirthProduct g w p := by
    rw [hly_terminal_cast_width, hw, hW0]
    unfold hlyTerminalBirthTail hlyTerminalRootBirthProduct
    rw [hly_rooted_doubling_factor_flat]
    simp only [Nat.zero_add, Nat.one_mul]
  exact ⟨hlyTerminalCast hpts Q, hE, hD⟩

theorem hly_fin_terminal_product_packet [MeasurableSpace V] [BorelSpace V]
    (s w : ℕ → ℝ) (g : ℝ → ℝ) (hPos : ∀ k, 0 < s k) (hStep : ∀ k, s (k + 1) ≤ s k / 8)
    (hW : ∀ k, 0 < w k) (t : V) (p : ℕ) (z : Fin ((2 : ℕ) ^ p) → V)
    (hnz : hlyFinRootWeight s p t z ≠ 0) :
    ∃ G : HLYTerminalAddressPacket t z (hlyFlatShellFloor s p)
        (hlyFlatShellCap s p) (hlyFlatWidthBudget w p),
      hlyTerminalEdgeMass G = hlyFinRootWeight s p t z ∧
      hlyTerminalWidthMass g G = hlyTerminalRootBirthProduct g w p := by
  let e := hlyFlatRootLabelEquiv p
  obtain ⟨G, he, hw⟩ := hly_flat_terminal_product_packet s w g hPos hStep hW t p (z ∘ e) hnz
  have hpts : (z ∘ e) ∘ e.symm = z := by
    funext i
    simp only [Function.comp_def, Equiv.apply_symm_apply]
  refine ⟨hlyTerminalCast hpts (hlyTerminalReindex e.symm G), ?_, ?_⟩
  · rw [hly_terminal_cast_edge, hly_terminal_reindex_edge, he] <;> rfl
  · rw [hly_terminal_cast_width, hly_terminal_reindex_width, hw]

/-- This multiplies the true terminal inverse lengths by the actual birth
widths of the same packet used in the Gaussian soft statement. -/
theorem hly_terminal_factor_eq {n N d : ℕ} {t : EuclideanSpace ℝ (Fin N)}
    {z : Fin n → EuclideanSpace ℝ (Fin N)} {ell R B : ℝ}
    (G : HLYTerminalAddressPacket t z ell R B) :
    hlyRootedCriticalFactor N d G.width (hlyRootedEdgeLength (fun a => a.elim t z) G.parent) =
      (Real.exp (-((n * d : ℕ) : ℝ) / 6) *
          hlyTerminalWidthMass (fun w => (w / (4 * Real.pi * Real.sqrt (d : ℝ))) ^ d) G) *
        hlyTerminalEdgeMass G := by
  unfold hlyRootedCriticalFactor hlyTerminalWidthMass hlyTerminalEdgeMass
  simp only [Fintype.card_fin, hlyRootedEdgeLength, dist_eq_norm, finrank_euclideanSpace_fin,
    div_eq_mul_inv]
  rw [Finset.prod_mul_distrib]
  exact (mul_assoc _ _ _).symm

end CriticalRange
