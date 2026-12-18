import SylvesterGeometry
import SylvesterGrid
import Mathlib.MeasureTheory.Constructions.Pi

open Set MeasureTheory
open scoped ENNReal BigOperators
namespace Sylvester
open SylvesterGrid (Tile corner corners positive pair pairDirect good)

noncomputable def lowX (i : Tile) : ℝ := ((i.val % 11 : Nat):ℝ)/11
noncomputable def highX (i : Tile) : ℝ := lowX i+1/11
noncomputable def lowY (i : Tile) : ℝ := e + 99*((i.val / 11 : Nat):ℝ)/1100
noncomputable def highY (i : Tile) : ℝ := lowY i+99/1100

noncomputable def C (i : Tile) : Set Pt := Ico (lowX i) (highX i) ×ˢ Ico (lowY i) (highY i)

theorem cell_closed (i : Tile) :
    C i ⊆ Icc (lowX i) (highX i) ×ˢ Icc (lowY i) (highY i) := by
  intro z h
  exact ⟨⟨h.1.1,h.1.2.le⟩,⟨h.2.1,h.2.2.le⟩⟩

theorem cell_in_P (i : Tile) : C i ⊆ P := by
  intro z hz
  apply p_top
  have hx : i.val%11 < 11 := Nat.mod_lt _ (by decide)
  have hy : i.val/11 < 11 := by have h := i.isLt; norm_num at h ⊢; omega
  have hx' : ((i.val%11:Nat):ℝ) ≤ 10 := by exact_mod_cast (show i.val%11≤10 by omega)
  have hy' : ((i.val/11:Nat):ℝ) ≤ 10 := by exact_mod_cast (show i.val/11≤10 by omega)
  rcases hz with ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩
  simp only [lowX,highX,lowY,highY,e] at *
  change (0≤z.1 ∧ z.1≤1) ∧ (1/100≤z.2 ∧ z.2≤1)
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · linarith [Nat.cast_nonneg (α:=ℝ) (i.val%11)]
  · linarith only [hx', h2]
  · linarith [Nat.cast_nonneg (α:=ℝ) (i.val/11)]
  · linarith only [hy', h4]

theorem cell_disjoint {i j : Tile} (hij : i ≠ j) : Disjoint (C i) (C j) := by
  rw [disjoint_left]
  intro z hi hj
  have hxf : i.val%11=j.val%11 := by
    rcases lt_trichotomy (i.val%11) (j.val%11) with h|h|h
    · have ht : ((i.val%11:Nat):ℝ)+1 ≤ (j.val%11:Nat) := by exact_mod_cast h
      have hi' := hi.1.2
      have hj' := hj.1.1
      unfold highX lowX at hi' hj'
      linarith
    · exact h
    · have ht : ((j.val%11:Nat):ℝ)+1 ≤ (i.val%11:Nat) := by exact_mod_cast h
      have hi' := hi.1.1
      have hj' := hj.1.2
      unfold highX lowX at hi' hj'
      linarith
  have hyf : i.val/11=j.val/11 := by
    rcases lt_trichotomy (i.val/11) (j.val/11) with h|h|h
    · have ht : ((i.val/11:Nat):ℝ)+1 ≤ (j.val/11:Nat) := by exact_mod_cast h
      have hi' := hi.2.2
      have hj' := hj.2.1
      unfold highY lowY at hi' hj'
      linarith
    · exact h
    · have ht : ((j.val/11:Nat):ℝ)+1 ≤ (i.val/11:Nat) := by exact_mod_cast h
      have hi' := hi.2.1
      have hj' := hj.2.2
      unfold highY lowY at hi' hj'
      linarith
  apply hij
  apply Fin.ext
  omega

noncomputable def raw (x : SylvesterGrid.IPoint) : Pt := ((x.1:ℝ)/1100,(x.2:ℝ)/1100)
theorem orient_raw (x y z : SylvesterGrid.IPoint)
    (h : 0 < SylvesterGrid.orient x y z) : 0 < orient (raw x) (raw y) (raw z) := by
  have ht : (0:ℝ) < ((SylvesterGrid.orient x y z : ℤ):ℝ) := by exact_mod_cast h
  simp only [raw,orient,SylvesterGrid.orient,Int.cast_sub,Int.cast_mul] at *
  nlinarith

theorem raw_corner (i : Tile) (s t : Bool) :
    raw (corner i s t) = (if s then highX i else lowX i, if t then highY i else lowY i) := by
  cases s <;> cases t <;> ext <;>
    simp only [raw,corner,lowX,highX,lowY,highY,e, Bool.false_eq_true, if_false,
      if_true, Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_ofNat, Int.cast_zero] <;> ring

theorem lift_right (a b : Pt) (i : Tile) (z : Pt) (hz : z ∈ C i)
    (h : ∀ q ∈ corners i, 0 < orient a b (raw q)) : 0 < orient a b z := by
  apply affine_rect (f := orient a b) (orient_affine_right a b)
    (by unfold highX; linarith) (by unfold highY; linarith) _ (cell_closed i hz)
  intro s t
  rw [← raw_corner]
  exact h _ (SylvesterGrid.corner_mem i s t)

theorem lift_mid (a b : Pt) (i : Tile) (z : Pt) (hz : z ∈ C i)
    (h : ∀ q ∈ corners i, 0 < orient a (raw q) b) : 0 < orient a z b := by
  apply affine_rect (f := fun x => orient a x b) (orient_affine_mid a b)
    (by unfold highX; linarith) (by unfold highY; linarith) _ (cell_closed i hz)
  intro s t
  rw [← raw_corner]
  exact h _ (SylvesterGrid.corner_mem i s t)

theorem lift_left (a b : Pt) (i : Tile) (z : Pt) (hz : z ∈ C i)
    (h : ∀ q ∈ corners i, 0 < orient (raw q) a b) : 0 < orient z a b := by
  apply affine_rect (f := fun x => orient x a b) (orient_affine_left a b)
    (by unfold highX; linarith) (by unfold highY; linarith) _ (cell_closed i hz)
  intro s t
  rw [← raw_corner]
  exact h _ (SylvesterGrid.corner_mem i s t)

theorem positive_means {a b c : List SylvesterGrid.IPoint}
    (h : positive a b c = true) :
    ∀ x ∈ a, ∀ y ∈ b, ∀ z ∈ c, 0 < orient (raw x) (raw y) (raw z) := by
  simp only [positive,List.all_eq_true,decide_eq_true_eq] at h
  intro x hx y hy z hz
  exact orient_raw x y z (h x hx y hy z hz)

theorem pair_real {i j : Tile} (h : pair i j = true)
    {a b : Pt} (ha : a ∈ C i) (hb : b ∈ C j) :
    0 < orient (0,0) a b ∧ 0 < orient (e,0) a b := by
  rw [SylvesterGrid.pair_eq] at h
  simp only [pairDirect,Bool.and_eq_true] at h
  constructor
  · apply lift_right _ _ j b hb
    intro q hq
    apply lift_mid _ _ i a ha
    intro r hr
    simpa [raw] using positive_means h.1 (0,0) (by simp) r hr q hq
  · apply lift_right _ _ j b hb
    intro q hq
    apply lift_mid _ _ i a ha
    intro r hr
    have he : raw (11,0) = (e,0) := by norm_num [raw,e]
    simpa only [he] using positive_means h.2 (11,0) (by simp) r hr q hq

theorem triple_real {i j k : Tile} (h : positive (corners i) (corners j) (corners k) = true)
    {a b c : Pt} (ha : a ∈ C i) (hb : b ∈ C j) (hc : c ∈ C k) : 0 < orient a b c := by
  apply lift_right _ _ k c hc
  intro x hx
  apply lift_mid _ _ j b hb
  intro y hy
  apply lift_left _ _ i a ha
  intro z hz
  exact positive_means h z hz y hy x hx

theorem orient_T (a b c : Pt) : orient (T a) (T b) (T c) = orient a b c / mass := by
  simp only [T,Prod.map,orient]
  field_simp [epos.ne',mass_pos.ne']

def event (z : Fin 3 → Pt) : Prop :=
  ∀ i, z i ∈ frontier (convexHull ℝ ({(0,0),(1,0)} ∪ Set.range z))

theorem good_geom {i j k : Tile} (h : good i j k = true)
    {a b c : Pt} (ha : a ∈ C i) (hb : b ∈ C j) (hc : c ∈ C k)
    (z : Fin 3 → Pt) (h0 : z 0 = T a) (h1 : z 1 = T b) (h2 : z 2 = T c) :
    event z := by
  simp only [good,Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨hij,hik⟩,hjk⟩,htr⟩
  have hor0 : 0 < orient (0,0) (e,0) a := by
    have ha2 : lowY i ≤ a.2 := ha.2.1
    have he : e ≤ lowY i := by
      unfold lowY
      exact le_add_of_nonneg_right (by positivity)
    have hp : 0<a.2 := epos.trans_le (he.trans ha2)
    simpa [orient] using mul_pos epos hp
  have h₁ := pair_real hij ha hb
  have h₂ := pair_real hik ha hc
  have h₃ := pair_real hjk hb hc
  have ht := triple_real htr ha hb hc
  have hO : T (0,0) = (0,0) := by simp [T]
  have hE : T (e,0) = (1,0) := by simp [T,epos.ne']
  have trans (a b c : Pt) (h : 0 < orient a b c) : 0 < orient (T a) (T b) (T c) := by
    rw [orient_T]
    exact div_pos h mass_pos
  have hh := ordered_frontiers (T (0,0)) (T (e,0)) (T a) (T b) (T c)
    (trans _ _ _ hor0) (trans _ _ _ h₁.1) (trans _ _ _ h₃.1)
    (trans _ _ _ h₁.2) (trans _ _ _ h₃.2) (trans _ _ _ h₂.2) (trans _ _ _ ht)
  rw [hO,hE,← h0,← h1,← h2] at hh
  have hs : ({(0,0),(1,0)} ∪ Set.range z) = ({(0,0),(1,0),z 0,z 1,z 2}:Set Pt) := by
    ext x
    simp only [mem_union,mem_insert_iff,mem_singleton_iff,mem_range]
    constructor
    · rintro ((rfl|rfl)|⟨i,rfl⟩) <;> try tauto
      fin_cases i <;> tauto
    · rintro (rfl|rfl|rfl|rfl|rfl)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨0,rfl⟩
      · exact Or.inr ⟨1,rfl⟩
      · exact Or.inr ⟨2,rfl⟩
  intro i
  rw [hs]
  fin_cases i
  exacts [hh.1,hh.2.1,hh.2.2]

end Sylvester
