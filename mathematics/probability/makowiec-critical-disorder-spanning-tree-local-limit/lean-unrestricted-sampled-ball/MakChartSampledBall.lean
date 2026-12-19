import MakSampledBallLimit
open Filter Finset MeasureTheory Set
namespace MakWindow
variable {V W : Type*} [DecidableEq V] [DecidableEq W] [Encodable W]

def markedChartAdj (Q : Finset (W×W)) (m : {z // z∈Q}→Bool) (u v : W) : Prop :=
    ∃ i, m i=true ∧ (i.val=(u,v) ∨ i.val=(v,u))

/-- Read the actual finite graph induced on the present marked window.
Orienting the chart by an arbitrary fixed encoding does not choose a
direction for physical bonds. -/
theorem markedChart_adj_iff
    (A : CostPatch V) (e : V↪W)
    (G : V→V→Prop) (hs : ∀ x y,G x y→G y x) (hn : ∀ x,¬G x x)
    (ha : ∀ x y,G x y→A.adjacent x y)
    (m : {z // z∈chartBondPairs A e}→Bool)
    (hm : ∀ a∈A.vertices,∀ b∈A.vertices,
      ∀ h : (e a,e b)∈chartBondPairs A e, m ⟨(e a,e b),h⟩=true ↔ G a b)
    {a b : V} (hA : a∈A.vertices) (hB : b∈A.vertices) :
    markedChartAdj (chartBondPairs A e) m (e a) (e b) ↔ G a b := by
  classical
  constructor
  · rintro ⟨i,hi,he|he⟩
    · cases i with
      | mk z hz =>
        cases he
        exact (hm a hA b hB hz).mp hi
    · cases i with
      | mk z hz =>
        cases he
        exact hs _ _ ((hm b hB a hA hz).mp hi)
  · intro hab
    have hne : Encodable.encode (e a) ≠ Encodable.encode (e b) :=
      fun h => hn _ ((e.injective (Encodable.encode_injective h)).symm ▸ hab)
    rcases lt_or_gt_of_ne hne with h|h
    · have hP := (chartBondPairs_mem A e (e a,e b)).mpr ⟨a,hA,b,hB,rfl,rfl,ha _ _ hab,h⟩
      exact ⟨⟨_,hP⟩,(hm a hA b hB hP).mpr hab,Or.inl rfl⟩
    · have hP := (chartBondPairs_mem A e (e b,e a)).mpr ⟨b,hB,a,hA,rfl,rfl,ha _ _ (hs _ _ hab),h⟩
      exact ⟨⟨_,hP⟩,(hm b hB a hA hP).mpr (hs _ _ hab),Or.inr rfl⟩

theorem markedChart_endpoints_present
    (A : CostPatch V) (e : V↪W) (m : {z // z∈chartBondPairs A e}→Bool) (u v : W)
    (h : markedChartAdj (chartBondPairs A e) m u v) :
    ∃ a∈A.vertices,∃ b∈A.vertices,e a=u ∧ e b=v := by
  obtain ⟨i,_,he|he⟩ := h
  · have h' := (chartBondPairs_mem A e i.val).mp i.property
    rw [he] at h'
    obtain ⟨a,ha,b,hb,h₁,h₂,_,_⟩ := h'
    exact ⟨a,ha,b,hb,h₁,h₂⟩
  · have h' := (chartBondPairs_mem A e i.val).mp i.property
    rw [he] at h'
    obtain ⟨a,ha,b,hb,h₁,h₂,_,_⟩ := h'
    exact ⟨b,hb,a,ha,h₂,h₁⟩

/-- For every depth through r, the sampled reach set is exactly the
pullback of the finite marked window, not a supplied ball equivalence. -/
theorem chart_sampled_reach_identifies
    (A : CostPatch V) (e : V↪W) (o : V) (ho : o∈A.vertices) (r : ℕ)
    (G : V→V→Prop)
    (hInside : ∀ j≤r,∀ a,Near G o j a→a∈A.vertices)
    (m : {z // z∈chartBondPairs A e}→Bool)
    (hAdj : ∀ a∈A.vertices,∀ b∈A.vertices,
      markedChartAdj (chartBondPairs A e) m (e a) (e b) ↔ G a b) :
    ∀ z,Near (markedChartAdj (chartBondPairs A e) m) (e o) r z ↔
      ∃ a, Near G o r a ∧ e a=z := by
  have hf {j z} (p : Near (markedChartAdj (chartBondPairs A e) m) (e o) j z) :
      j≤r → ∃ a,Near G o j a ∧ e a=z := by
    induction p with
    | zero => exact fun _ => ⟨o,.zero,rfl⟩
    | @stay j x p ih =>
      intro hj
      obtain ⟨a,ha,he⟩ := ih ((Nat.le_succ j).trans hj)
      exact ⟨a,.stay ha,he⟩
    | @step j x y p hxy ih =>
      intro hj
      obtain ⟨a,ha,he⟩ := ih ((Nat.le_succ j).trans hj)
      obtain ⟨_,_,b,hb,_,heb⟩ := markedChart_endpoints_present A e m x y hxy
      have hG := (hAdj a (hInside j ((Nat.le_succ j).trans hj) a ha) b hb).mp (he.symm ▸ heb.symm ▸ hxy)
      exact ⟨b,.step ha hG,heb⟩
  have hb {j a} (p : Near G o j a) : j≤r →
      Near (markedChartAdj (chartBondPairs A e) m) (e o) j (e a) := by
    induction p with
    | zero => exact fun _ => .zero
    | stay _ ih => exact fun h => .stay (ih ((Nat.le_succ _).trans h))
    | @step j x y p hxy ih =>
      intro hj
      have hx := (Nat.le_succ j).trans hj
      exact .step (ih hx) ((hAdj x (hInside j hx x p) y
        (hInside (j+1) hj y (.step p hxy))).mpr hxy)
  intro z
  exact ⟨fun h => hf h le_rfl,fun ⟨a,h,he⟩ => he ▸ hb h le_rfl⟩

end MakWindow
