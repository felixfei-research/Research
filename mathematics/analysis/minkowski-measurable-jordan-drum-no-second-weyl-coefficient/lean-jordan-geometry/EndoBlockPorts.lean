import EndoBlockLoop
import EndoGlobalExterior
noncomputable section
namespace EndoJordan
open Set

def portalX (D : ℝ) (q n : ℕ) := originX D q (n+1)
def portalY (D : ℝ) (q n : ℕ) :=
  (min (radius D q n) (radius D q (n+1))-interGap D q n)/2
def portalLow (D : ℝ) (q n : ℕ) : Plane := (portalX D q n,portalY D q n)
def portalHigh (D : ℝ) (q n : ℕ) : Plane :=
  (portalX D q n,portalY D q n+interGap D q n)
def closedPort (D : ℝ) (q n : ℕ) : Set Plane :=
  doorSpan (portalX D q n) (portalY D q n) (portalY D q n+interGap D q n)
def openPort (D : ℝ) (q n : ℕ) : Set Plane :=
  door (portalX D q n) (portalY D q n) (portalY D q n+interGap D q n)

theorem portalX_left (D : ℝ) (q n : ℕ) :
    portalX D q n - interGap D q n=originX D q n+boxX D q n := by
  unfold portalX
  rw [origin_succ]
  ring

theorem portalSpan_end_open (D : ℝ) (q n : ℕ) :
    closedPort D q n \ {portalLow D q n,portalHigh D q n}=openPort D q n :=
  doorSpan_diff_ends _ _ _

theorem port_bounds_y {D : ℝ} (hD : 0<D) (q n : ℕ) :
    0<portalY D q n ∧ portalY D q n+interGap D q n < radius D q (n+1) := by
  unfold portalY
  rw [min_eq_right (radius_antitone hD q (Nat.le_succ n))]
  have H := interGap_lt_next D q n
  exact ⟨by linarith,by linarith⟩

theorem block_x_interval {D : ℝ} (hD : 0<D) (q n : ℕ) (A : Bool) :
    assembledBlock D q n A⊆Icc (originX D q n) (originX D q (n+1))×ˢ (univ:Set ℝ) := by
  intro z hz
  have H := assembledBlock_contained D hD q n A hz
  have HX := H.1
  change originX D q n≤z.1 ∧ z.1≤originX D q n+(boxX D q n+interGap D q n) at HX
  have HE : originX D q n+(boxX D q n+interGap D q n)=originX D q (n+1) := by rw [origin_succ]; ring
  rw [HE] at HX
  exact ⟨HX,mem_univ _⟩

theorem incoming_port_strip {D : ℝ} (hD : 0<D) (q n : ℕ) (A : Bool) :
    rightTile (portalX D q n) (roomWidth D q (n+1) A 0)
      (portalY D q n) (portalY D q n+interGap D q n) ⊆ assembledBlock D q (n+1) A := by
  have H := port_bounds_y hD q n
  have hN : 0<rows q (n+1) := by unfold rows; positivity
  intro z hz
  apply Or.inl
  apply Or.inl
  apply Or.inl
  apply mem_iUnion.mpr
  refine ⟨⟨0,hN⟩,mem_iUnion.mpr ⟨⟨0,by omega⟩,?_⟩⟩
  simp only [room,rect,colX,rowY,Finset.range_zero,Finset.sum_empty,Fin.val_zero,Nat.cast_zero,zero_mul,
    add_zero,zero_add,mem_prod,mem_Icc]
  exact ⟨hz.1,H.1.le.trans hz.2.1,hz.2.2.trans H.2.le⟩

theorem outgoing_port_strip (D : ℝ) (q n : ℕ) (A : Bool) :
    leftTile (portalX D q n) (interGap D q n)
      (portalY D q n) (portalY D q n+interGap D q n) ⊆ assembledBlock D q n A := by
  rw [show leftTile (portalX D q n) (interGap D q n) (portalY D q n)
      (portalY D q n+interGap D q n)=interPassage D q n by
    unfold leftTile interPassage rect
    rw [portalX_left,show originX D q n + boxX D q n+interGap D q n = portalX D q n from
      (origin_succ D q n).symm]
    rfl]
  exact subset_union_right

theorem block_contact {D : ℝ} (hD : 0<D) (q n : ℕ) (A B : Bool) :
    assembledBlock D q n A∩assembledBlock D q (n+1) B=closedPort D q n := by
  ext z
  constructor
  · rintro ⟨hL,hR⟩
    have hx : z.1=portalX D q n := le_antisymm
      (block_x_interval hD q n A hL).1.2 (block_x_interval hD q (n+1) B hR).1.1
    rw [stack_block_exact] at hL
    rcases hL with hL|hL
    · have H := (rowStack_x_right D q n A _ hL).1
      change z.1≤originX D q n+boxX D q n at H
      have H' := portalX_left D q n
      have hP : 0 < interGap D q n := mul_pos (radius_pos _ _ _) (Real.exp_pos _)
      exfalso
      linarith
    · exact ⟨hx,hL.2⟩
  · rintro ⟨hx,hy⟩
    change z.1=portalX D q n at hx
    have hg : 0 < interGap D q n := mul_pos (radius_pos _ _ _) (Real.exp_pos _)
    have hw := roomWidth_pos D q (n+1) B 0
    exact ⟨outgoing_port_strip D q n A ⟨⟨by linarith,hx.le⟩,hy⟩,
      incoming_port_strip hD q n B ⟨⟨hx.ge,by linarith⟩,hy⟩⟩

theorem nonconsecutive_blocks_disjoint {D : ℝ} (hD : 0<D) (q : ℕ) {n m : ℕ}
    (hn : n+1<m) (A B : Bool) :
    Disjoint (assembledBlock D q n A) (assembledBlock D q m B) := by
  apply disjoint_left.mpr
  intro z hn' hm'
  have hl := (block_x_interval hD q n A hn').1.2
  have hr := (block_x_interval hD q m B hm').1.1
  linarith [(origin_strictMono D q) hn]

theorem block_open_port {D : ℝ} (hD : 0<D) (q n : ℕ) (A B : Bool) :
    openPort D q n⊆interior (assembledBlock D q n A∪assembledBlock D q (n+1) B) := by
  have hg : 0 < interGap D q n := mul_pos (radius_pos _ _ _) (Real.exp_pos _)
  exact (horizontal_open_join _ _ _ _ _ hg (roomWidth_pos _ _ _ _ _)).trans
    (interior_mono (union_subset_union (outgoing_port_strip _ _ _ _) (incoming_port_strip hD _ _ _)))

theorem block_port_endpoints_external {D : ℝ} (hD : 0<D) (q n : ℕ) (A B : Bool) :
    doorEnds (portalX D q n) (portalY D q n) (portalY D q n+interGap D q n) ⊆
      (interior (assembledBlock D q n A∪assembledBlock D q (n+1) B))ᶜ := by
  let E := rowStack D q n A (rows q n-1)
  let L := assembledBlock D q (n+1) B
  have he : E⊆Iic (portalX D q n-interGap D q n)×ˢ (univ:Set ℝ) := by
    rw [portalX_left]
    exact rowStack_x_right _ _ _ _ _
  have hL : L⊆Ici (portalX D q n)×ˢ (univ:Set ℝ) :=
    (block_x_interval hD q (n+1) B).trans (prod_mono Icc_subset_Ici_self Subset.rfl)
  have hg : 0 < interGap D q n := mul_pos (radius_pos _ _ _) (Real.exp_pos _)
  have h := left_band_limit_points (portalX D q n) (interGap D q n) (portalY D q n)
    (portalY D q n+interGap D q n) hg he hL
  have H : leftTile (portalX D q n) (interGap D q n) (portalY D q n) (portalY D q n+interGap D q n)
      = interPassage D q n := by
    unfold leftTile interPassage rect
    rw [portalX_left,show originX D q n + boxX D q n+interGap D q n = portalX D q n from
      (origin_succ D q n).symm]
    rfl
  rw [H] at h
  rw [stack_block_exact D q n A]
  exact h

theorem port_in_adjacent_frontiers {D : ℝ} (hD : 0<D) (q n : ℕ) (A B : Bool) :
    closedPort D q n⊆frontier (assembledBlock D q n A) ∧
      closedPort D q n⊆frontier (assembledBlock D q (n+1) B) := by
  have hf := block_contact hD q n A B
  refine ⟨open_door_external_vertical (assembledBlock_isClosed _ _ _ _)
    ((block_x_interval hD q n A).trans (prod_mono Icc_subset_Iic_self Subset.rfl))
    (fun z hz => ((hf.symm ▸ hz) : z∈assembledBlock D q n A∩assembledBlock D q (n+1) B).1),?_⟩
  intro z hz
  rw [(assembledBlock_isClosed D q (n+1) B).frontier_eq]
  refine ⟨((hf.symm ▸ hz) : z∈assembledBlock D q n A∩assembledBlock D q (n+1) B).2,?_⟩
  have h := (block_x_interval hD q (n+1) B).trans (prod_mono Icc_subset_Ici_self Subset.rfl)
  intro h'
  have H := interior_mono h h'
  simp only [interior_prod_eq,interior_Ici,interior_univ,mem_prod,mem_univ,and_true,mem_Ioi] at H
  have H' : z.1=portalX D q n := hz.1
  unfold portalX at H'
  linarith

#print axioms block_contact
#print axioms block_port_endpoints_external
end EndoJordan
