import MakPhysicalLocalRows
open Finset
namespace MakWindow
variable {U V : Type*} [DecidableEq U] [DecidableEq V]

noncomputable def chartCutRow {V : Type*} [DecidableEq V] (A : CostPatch V)
    (R : ℝ) (D : ℕ) (x : V) : Finset V := by
  classical
  exact (chartNeighbours A x R).filter
    (fun y => (chartNeighbours A x R).card≤D ∧ (chartNeighbours A y R).card≤D)

theorem mem_chartCutRow {V : Type*} [DecidableEq V] (A : CostPatch V)
    (R : ℝ) (D : ℕ) (x y : V) :
    y∈chartCutRow A R D x ↔ chartCutPair A R D x y := by
  classical
  simp [chartCutRow,chartCutPair]

theorem chart_cut_row_maps (A : CostPatch U) (B : CostPatch V) (e : U ↪ V)
    (δ R : ℝ) (D : ℕ) (hδ : 0≤δ) (h : A.matches B e δ)
    (hFresh : ∀ x∈B.vertices,∀ y∈B.vertices,B.adjacent x y → δ < |B.cost x y-R|)
    (a : U) (ha : a∈A.vertices) :
    (chartCutRow A R D a).map e = chartCutRow B R D (e a) := by
  have hB := (h.1 (e a)).mpr ⟨a,ha,rfl⟩
  ext v
  constructor
  · intro hv
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hv
    have hz' := (mem_chartCutRow _ _ _ _ _).mp hz
    have hzA := (chartNeighbours_member A a z R).mp hz'.1 |>.1
    have hzB := (h.1 _).mpr ⟨z,hzA,rfl⟩
    exact (mem_chartCutRow _ _ _ _ _).mpr
      ((chart_cut_pair_match A B e δ R D hδ h a z ha hzA (hFresh _ hB) (hFresh _ hzB)).mp hz')
  · intro hv
    have hv' := (mem_chartCutRow _ _ _ _ _).mp hv
    have hvB := (chartNeighbours_member B (e a) v R).mp hv'.1 |>.1
    obtain ⟨z,hz,rfl⟩ := (h.1 _).mp hvB
    exact mem_map.mpr ⟨z,(mem_chartCutRow _ _ _ _ _).mpr
      ((chart_cut_pair_match A B e δ R D hδ h a z ha hz (hFresh _ hB) (hFresh _ hvB)).mpr hv'),rfl⟩

end MakWindow

namespace MakWindow
open Finset WiredTransfer
variable {V E : Type*} [DecidableEq V] [DecidableEq E]

theorem true_mask_bounded_row_eq_chart (N : Network V E) (low : E→Prop) (inc : V→Finset E)
    (A : CostPatch V) (G : SimpleGraph V) (R : ℝ) (D : ℕ) (u : V)
    (hc : ∀ i j,G.Adj i j ↔ ∃ e, low e ∧ joins N i j e)
    (hn : ∀ i, i=u ∨ G.Adj u i → ∀ j,j∈chartNeighbours A i R ↔ G.Adj i j)
    (hi : ∀ i e,e∈inc i ↔ low e ∧ (N.head e=i ∨ N.tail e=i))
    (hu : ∀ i j e f,joins N i j e → joins N i j f → e=f)
    (T : BoundedIncidence (physicalDegreeCut N low inc D)) :
    T.nbr u = chartCutRow A R D u := by
  classical
  ext v
  rw [T.mem_nbr_iff,mem_chartCutRow]
  change (∃ e : {e // degreeKeep N low (fun i => (inc i).card) D e},
    joins (physicalDegreeCut N low inc D) u v e) ↔ _
  have hz : (∃ e : {e // degreeKeep N low (fun i => (inc i).card) D e},
    joins (physicalDegreeCut N low inc D) u v e) ↔
    (∃ e,degreeKeep N low (fun i => (inc i).card) D e ∧ joins N u v e) :=
    ⟨fun ⟨e,he⟩ => ⟨e.val,e.property,he⟩,fun ⟨e,hp,he⟩ => ⟨⟨e,hp⟩,he⟩⟩
  rw [hz]
  by_cases had : G.Adj u v
  · exact physical_cut_pair_iff_chart N low inc A G R D u v hc
      (fun i hil => hn i (hil.elim Or.inl (fun e => Or.inr (e.symm ▸ had)))) hi hu
  · constructor
    · rintro ⟨e,hp,he⟩
      exact (had ((hc u v).mpr ⟨e,hp.1,he⟩)).elim
    · intro hp
      exact (had ((hn u (Or.inl rfl) v).mp hp.1)).elim
end MakWindow
