import BrownianSpanComponent
import BrownianSpanGlobal
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace BrownianSpan

theorem comp_disjoint {U C D : Set Lag} (hc : LagComponent U C) (hd : LagComponent U D)
    (hcd : C≠D) : Disjoint C D := by
  obtain ⟨x,_,rfl⟩ := hc
  obtain ⟨y,_,rfl⟩ := hd
  refine Set.disjoint_left.2 fun z hx hy => hcd ?_
  exact (connectedComponentIn_eq hx).trans (connectedComponentIn_eq hy).symm

theorem comp_contains_interval {U C : Set Lag} (hc : LagComponent U C) :
    Ioo (sInf (Subtype.val '' C)) (sSup (Subtype.val '' C)) ⊆ Subtype.val '' C := by
  obtain ⟨hn,_,hc'⟩ := component_data hc
  have hor : (Subtype.val '' C : Set ℝ).OrdConnected :=
    (hc'.image Subtype.val continuous_subtype_val.continuousOn).ordConnected
  intro s hs
  obtain ⟨z,hz,hzs⟩ : ∃ z∈(Subtype.val '' C : Set ℝ), z<s := by
    by_contra! hbad
    exact (not_le_of_gt hs.1) (le_csInf (hn.image Subtype.val) hbad)
  obtain ⟨w,hw,hsw⟩ : ∃ w∈(Subtype.val '' C : Set ℝ), s<w := by
    by_contra! hbad
    exact (not_le_of_gt hs.2) (csSup_le (hn.image Subtype.val) hbad)
  exact hor.out hz hw ⟨hzs.le,hsw.le⟩

def phaseSet (W : ℝ→ℝ) (pos : Bool) : Set Lag :=
  if pos then interior (spanSet W) else (spanSet W)ᶜ

theorem phase_open {W : ℝ→ℝ} (hW : ContinuousOn W timeUnit) (pos : Bool) :
    IsOpen (phaseSet W pos) := by
  cases pos
  · exact (span_closed hW).isOpen_compl
  · exact isOpen_interior

theorem phase_frontier {W : ℝ→ℝ} (pos : Bool) :
    frontier (phaseSet W pos) ⊆ frontier (spanSet W) := by
  cases pos
  · simp [phaseSet,frontier_compl]
  · intro l hl
    exact ⟨closure_mono interior_subset hl.1,by simpa [phaseSet] using hl.2⟩

def LongComponents (W : ℝ→ℝ) (pos : Bool) (ε : ℝ) :=
  {C : Set Lag // LagComponent (phaseSet W pos) C ∧
    ε < sSup (Subtype.val '' C) - sInf (Subtype.val '' C)}

theorem actual_component_count {W : ℝ→ℝ} (hW : ContinuousOn W timeUnit) {n : ℕ}
    (F : Finset (CellIdx n)) (hF : CoversLags W 0 F) (pos : Bool) :
    Finite (LongComponents W pos (invScale n)) ∧
      Nat.card (LongComponents W pos (invScale n)) ≤ F.card+1 := by
  classical
  let T := LongComponents W pos (invScale n)
  let l (C : T) := (comp_left_closed C.property.1).choose
  let r (C : T) := (comp_right_closed C.property.1).choose
  have hl (C : T) := (comp_left_closed C.property.1).choose_spec
  have hr (C : T) := (comp_right_closed C.property.1).choose_spec
  have hLen (C : T) : invScale n < (r C:ℝ)-(l C:ℝ) := by
    rw [(hr C).1,(hl C).1]
    exact C.property.2
  have hDis : Pairwise (fun C D : T => Disjoint (Ioo (l C:ℝ) (r C:ℝ)) (Ioo (l D:ℝ) (r D:ℝ))) := by
    intro C D hcd
    refine Set.disjoint_left.2 fun s hsC hsD => ?_
    rw [(hl C).1,(hr C).1] at hsC
    rw [(hl D).1,(hr D).1] at hsD
    obtain ⟨v,hv,hvs⟩ := comp_contains_interval C.property.1 hsC
    obtain ⟨w,hw,hws⟩ := comp_contains_interval D.property.1 hsD
    have hvw : v=w := Subtype.ext (hvs.trans hws.symm)
    exact (Set.disjoint_left.1 (comp_disjoint C.property.1 D.property.1
      (fun h => hcd (Subtype.ext h)))) hv (hvw ▸ hw)
  have hbd (C : T) : (l C:ℝ)=0 ∨ l C∈frontier (spanSet W) :=
    (comp_left_zero_or_frontier (phase_open hW pos) C.property.1 (hl C).1 (hl C).2).imp_right
      (fun h => phase_frontier pos h)
  let f : T ↪ Option {k // k∈F} := disjoint_gaps_embedding F hF l r hLen hDis hbd
  letI : Finite T := Finite.of_injective f f.injective
  letI : Fintype T := Fintype.ofFinite T
  exact ⟨inferInstance,by simpa [Nat.card_eq_fintype_card] using Fintype.card_le_of_injective f f.injective⟩

end BrownianSpan
