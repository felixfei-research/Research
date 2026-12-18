import EndoWalkIncidence
import EndoFullContent
noncomputable section
namespace EndoJordan
open Set Filter Metric
open scoped Topology

def pieceAtTime {D : ℝ} (hD : 0<D) (q : ℕ) (A : ℕ→Bool) (b : Bool) (n : ℕ) (t : ℝ) : Plane :=
  (buildAllPieces hD q A n).curve b (t-n)

def boundaryWalk {D : ℝ} (hD : 0<D) (q : ℕ) (A : ℕ→Bool) (b : Bool) : ℝ→Plane :=
  gluedRay (pieceAtTime hD q A b)

theorem maps_piece_time (n : ℕ) : MapsTo (fun t : ℝ => t-n) (timeCell n) (Icc 0 1) := by
  intro t ht
  have H₁ := ht.1
  have H₂ := ht.2
  change (n:ℝ)≤t at H₁
  change t≤(n:ℝ)+1 at H₂
  exact ⟨by linarith,by linarith⟩

theorem surj_piece_time (n : ℕ) : SurjOn (fun t : ℝ => t-n) (timeCell n) (Icc 0 1) := by
  intro t ht
  have H₁ := ht.1
  have H₂ := ht.2
  refine ⟨t+n,?_,by ring⟩
  change (n:ℝ)≤t+n ∧ t+n≤(n:ℝ)+1
  exact ⟨by linarith,by linarith⟩

theorem boundary_piece_edge {D : ℝ} (hD : 0<D) (q : ℕ) (A : ℕ→Bool) (b : Bool) (n : ℕ) :
    pieceAtTime hD q A b n (n+1) = pieceAtTime hD q A b (n+1) (n+1) := by
  have h := buildAllPieces_joint hD q A n
  simp only [pieceAtTime,Nat.cast_succ,sub_self]
  rw [show (n:ℝ)+1-n=1 by ring]
  cases b
  · exact h.1.symm
  · exact h.2.symm

theorem piece_collisions {D : ℝ} (hD : 0<D) (q : ℕ) (A : ℕ→Bool)
    (b c : Bool) (n m : ℕ) {t s : ℝ} (ht : t∈timeCell n) (hs : s∈timeCell m)
    (E : pieceAtTime hD q A b n t=pieceAtTime hD q A c m s) :
    (b=c ∧ t=s) ∨ (t=0 ∧ s=0) := by
  let P := buildAllPieces hD q A n
  let Q := buildAllPieces hD q A m
  have ht' := maps_piece_time n ht
  have hs' := maps_piece_time m hs
  change P.curve b (t-n)=Q.curve c (s-m) at E
  by_cases H : n=m
  · subst m
    by_cases h : b=c
    · subst c
      have he := (buildAllPieces hD q A n).curveI b ht' hs' E
      exact Or.inl ⟨rfl,by linarith⟩
    · have h' : c= !b := by cases b <;> cases c <;> simp_all
      subst c
      have HH := (buildAllPieces hD q A n).hitOtherCurve b ht' hs' E
      obtain ⟨rfl,hT,hS⟩ := HH
      right
      exact ⟨by simpa using hT,by simpa using hS⟩
  · by_cases H₁ : m=n+1
    · subst m
      obtain ⟨H,hT,hS⟩ := adj_piece_curve_collision hD q n A b c ht' hs' E
      refine Or.inl ⟨H,?_⟩
      push_cast at hS
      linarith
    · by_cases H₂ : n=m+1
      · subst n
        obtain ⟨H,hT,hS⟩ := adj_piece_curve_collision hD q m A c b hs' ht' E.symm
        refine Or.inl ⟨H.symm,?_⟩
        push_cast at hS
        linarith
      · have hn : P.curve b (t-n)∈assembledBlock D q n (A n) := P.curveInBlock b _ ht'
        have hm : Q.curve c (s-m)∈assembledBlock D q m (A m) := Q.curveInBlock c _ hs'
        rcases lt_or_gt_of_ne H with e|e
        · exact (disjoint_left.mp (nonconsecutive_blocks_disjoint hD q (show n+1<m by omega) _ _)
            hn (E.symm ▸ hm)).elim
        · exact (disjoint_left.mp (nonconsecutive_blocks_disjoint hD q (show m+1<n by omega) _ _)
            (E.symm ▸ hm) hn).elim

theorem walk_continuous {D : ℝ} (hD : 0<D) (q : ℕ) (A : ℕ→Bool) (b : Bool) :
    ContinuousOn (boundaryWalk hD q A b) (Ici 0) := by
  apply gluedRay_continuous _ (boundary_piece_edge hD q A b)
  intro n
  exact ((buildAllPieces hD q A n).curveC b).comp (by fun_prop) (maps_piece_time n)

theorem walk_collision {D : ℝ} (hD : 0<D) (q : ℕ) (A : ℕ→Bool) (b c : Bool)
    {t s : ℝ} (ht : t∈Ici (0:ℝ)) (hs : s∈Ici (0:ℝ))
    (E : boundaryWalk hD q A b t=boundaryWalk hD q A c s) :
    (b=c ∧ t=s) ∨ (t=0 ∧ s=0) := by
  exact piece_collisions hD q A b c _ _ ⟨Nat.floor_le ht,(Nat.lt_floor_add_one _).le⟩
    ⟨Nat.floor_le hs,(Nat.lt_floor_add_one _).le⟩ E

theorem walk_inj {D : ℝ} (hD : 0<D) (q : ℕ) (A : ℕ→Bool) (b : Bool) :
    InjOn (boundaryWalk hD q A b) (Ici 0) := by
  intro t ht s hs e
  exact (walk_collision hD q A b b ht hs e).elim And.right (fun h => h.1.trans h.2.symm)

theorem walk_range {D : ℝ} (hD : 0<D) (q : ℕ) (A : ℕ→Bool) :
    boundaryWalk hD q A false '' Ici 0∪boundaryWalk hD q A true '' Ici 0 =
      ⋃ n,blockTrace D q n (A n) := by
  ext z
  constructor
  · rintro (⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)
    · have ht' := maps_piece_time ⌊t⌋₊ ⟨Nat.floor_le ht,(Nat.lt_floor_add_one _).le⟩
      exact mem_iUnion.mpr ⟨⌊t⌋₊,(buildAllPieces hD q A ⌊t⌋₊).curveInTrace false _ ht'⟩
    · have ht' := maps_piece_time ⌊t⌋₊ ⟨Nat.floor_le ht,(Nat.lt_floor_add_one _).le⟩
      exact mem_iUnion.mpr ⟨⌊t⌋₊,(buildAllPieces hD q A ⌊t⌋₊).curveInTrace true _ ht'⟩
  · intro hz
    obtain ⟨n,hn⟩ := mem_iUnion.mp hz
    rw [← (buildAllPieces hD q A n).image] at hn
    have H (b : Bool) (h : z∈(buildAllPieces hD q A n).curve b '' Icc 0 1) :
        z∈ boundaryWalk hD q A b '' Ici 0 := by
      obtain ⟨t,ht,rfl⟩ := h
      obtain ⟨s,hs,he⟩ := surj_piece_time n ht
      refine ⟨s,(Nat.cast_nonneg n).trans hs.1,?_⟩
      unfold boundaryWalk
      rw [gluedRay_eq _ (boundary_piece_edge hD q A b) n hs]
      exact congrArg ((buildAllPieces hD q A n).curve b) he
    exact hn.imp (H false) (H true)

theorem walk_tendsto_tip {D : ℝ} (hD : 1<D) (hD₂ : D<2) (q : ℕ)
    (hq : (D-1)/(2-D)<(q:ℝ)) (A : ℕ→Bool) (b : Bool) :
    Tendsto (boundaryWalk (by linarith : 0<D) q A b) atTop (𝓝 (terminalPoint D q)) := by
  apply gluedRay_tendsto
  intro ε he
  refine (assembled_tails_in_ball hD hD₂ q hq A ε he).mono (fun n hn t ht => ?_)
  exact hn ((buildAllPieces (by linarith : 0<D) q A n).curveInBlock b _ (maps_piece_time n ht))

theorem walk_no_tip {D : ℝ} (hD : 1<D) (hD₂ : D<2) (q : ℕ)
    (hq : (D-1)/(2-D)<(q:ℝ)) (A : ℕ→Bool) (b : Bool) :
    terminalPoint D q∉boundaryWalk (by linarith : 0<D) q A b '' Ici 0 := by
  intro H
  have E := walk_range (by linarith : 0<D) q A
  have H' : terminalPoint D q∈⋃ n,blockTrace D q n (A n) := by
    rw [← E]
    cases b
    · exact Or.inl H
    · exact Or.inr H
  obtain ⟨n,hn⟩ := mem_iUnion.mp H'
  exact tip_not_block hD hD₂ q hq n (A n)
    ((assembledBlock_isClosed _ _ _ _).closure_eq ▸ frontier_subset_closure hn.1)

theorem actual_printed_boundary_is_jordan {D : ℝ} (hD : 1<D) (hD₂ : D<2) (q : ℕ)
    (hq : (D-1)/(2-D)<(q:ℝ)) (A : ℕ→Bool) :
    JordanImage (frontier (assembledDomain D q A)) := by
  have hP : 0<D := by linarith
  let p := terminalPoint D q
  let L := boundaryWalk hP q A false
  let R := boundaryWalk hP q A true
  have h0 : L 0=R 0 := by
    have H := (buildAllPieces hP q A 0).split
    rw [if_pos rfl] at H
    have Hfloor : ⌊(0:ℝ)⌋₊=0 := by norm_num
    change (buildAllPieces hP q A ⌊(0:ℝ)⌋₊).left (0-(⌊(0:ℝ)⌋₊:ℝ)) =
      (buildAllPieces hP q A ⌊(0:ℝ)⌋₊).right (0-(⌊(0:ℝ)⌋₊:ℝ))
    rw [Hfloor]
    norm_num only [Nat.cast_zero,sub_zero]
    exact H.2
  let f := attachTip L p
  let g := attachTip R p
  have hf := attachTip_continuousOn (walk_continuous hP q A false)
    (walk_tendsto_tip hD hD₂ q hq A false)
  have hg := attachTip_continuousOn (walk_continuous hP q A true)
    (walk_tendsto_tip hD hD₂ q hq A true)
  have hi := attachTip_inj (walk_inj hP q A false) (walk_no_tip hD hD₂ q hq A false)
  have hj := attachTip_inj (walk_inj hP q A true) (walk_no_tip hD hD₂ q hq A true)
  have hF0 : f 0=L 0 := by simp [f,attachTip,rayTime]
  have hG0 : g 0=R 0 := by simp [g,attachTip,rayTime]
  have hF1 : f 1=p := by simp [f,attachTip]
  have hG1 : g 1=p := by simp [g,attachTip]
  have hR : f '' Icc 0 1 ∪ g '' Icc 0 1=frontier (assembledDomain D q A) := by
    unfold f g
    rw [attachTip_range,attachTip_range,actual_frontier_traces hD hD₂ q hq A]
    rw [← walk_range hP q A]
    unfold L R p
    ext t
    simp only [mem_union]
    tauto
  have hX : f '' Icc 0 1 ∩ g '' Icc 0 1⊆{f 0,f 1} := by
    unfold f g
    rw [attachTip_range,attachTip_range]
    change (L '' Ici 0 ∪ {p}) ∩ (R '' Ici 0 ∪ {p}) ⊆ {f 0,f 1}
    rw [hF0,hF1]
    rintro z ⟨hL,hR⟩
    rcases hL with ⟨t,ht,rfl⟩|hL
    · rcases hR with ⟨s,hs,E⟩|hR
      · have H := walk_collision hP q A false true ht hs E.symm
        rcases H with H|⟨rfl,rfl⟩
        · exact (Bool.noConfusion H.1)
        · exact Or.inl rfl
      · exact Or.inr hR
    · exact Or.inr hL
  obtain ⟨F,hF,hFr⟩ := simple_loop_of_two_arcs hf hg hi hj (hF0.trans (h0.trans hG0.symm))
    (hF1.trans hG1.symm) hX
  rw [← hR,← hFr]
  exact simpleLoop_jordan_image _ hF

#print axioms actual_printed_boundary_is_jordan
end EndoJordan
