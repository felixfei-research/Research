import MakEq3Physical
open Set Filter Finset MeasureTheory
open scoped Topology
namespace MakWindow

noncomputable def chartBondPairs {V W : Type*} [DecidableEq V] [DecidableEq W] [Encodable W]
    (A : CostPatch V) (e : V ↪ W) : Finset (W×W) := by
  classical
  exact ((A.vertices.product A.vertices).filter
    (fun p => A.adjacent p.1 p.2 ∧ Encodable.encode (e p.1) < Encodable.encode (e p.2))).image
      (fun p => (e p.1,e p.2))

theorem chartBondPairs_mem {V W : Type*} [DecidableEq V] [DecidableEq W] [Encodable W]
    (A : CostPatch V) (e : V ↪ W) (z : W×W) :
    z∈chartBondPairs A e ↔ ∃ a∈A.vertices,∃ b∈A.vertices, e a=z.1 ∧ e b=z.2 ∧
       A.adjacent a b ∧ Encodable.encode z.1 < Encodable.encode z.2 := by
  classical
  constructor
  · intro h
    unfold chartBondPairs at h
    obtain ⟨⟨a,b⟩,hm,rfl⟩ := mem_image.mp h
    obtain ⟨hp,hA,he⟩ := mem_filter.mp hm
    exact ⟨a,(mem_product.mp hp).1,b,(mem_product.mp hp).2,rfl,rfl,hA,he⟩
  · rintro ⟨a,ha,b,hb,hea,heb,hA,he⟩
    exact mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,hA,hea.symm ▸ heb.symm ▸ he⟩,
      Prod.ext hea heb⟩

theorem chartBondPairs_exact_match {V W : Type*} [DecidableEq V] [DecidableEq W] [Encodable W]
    (A : CostPatch V) (B : CostPatch W) (e : V ↪ W) (δ : ℝ) (h : A.matches B e δ) :
    chartBondPairs A e = chartBondPairs B (Function.Embedding.refl W) := by
  ext z
  rw [chartBondPairs_mem,chartBondPairs_mem]
  constructor
  · rintro ⟨a,ha,b,hb,hea,heb,hG,he⟩
    have ha' := (h.1 (e a)).mpr ⟨a,ha,rfl⟩
    have hb' := (h.1 (e b)).mpr ⟨b,hb,rfl⟩
    have had := ((h.2 a ha b hb).1).mp hG
    exact ⟨e a,ha',e b,hb',hea,heb,had,he⟩
  · rintro ⟨a,ha,b,hb,hea,heb,hab,he⟩
    change a=z.1 at hea
    change b=z.2 at heb
    obtain ⟨a',ha',rfl⟩ := (h.1 a).mp ha
    obtain ⟨b',hb',rfl⟩ := (h.1 b).mp hb
    exact ⟨a',ha',b',hb',hea,heb,((h.2 a' ha' b' hb').1).mpr hab,he⟩

theorem both_orientations_unique {W : Type*} [Encodable W] (x y : W×W)
    (hx : Encodable.encode x.1 < Encodable.encode x.2)
    (hy : Encodable.encode y.1 < Encodable.encode y.2)
    (h : Sym2.mk x=Sym2.mk y) : x=y := by
  rcases Sym2.mk_eq_mk_iff.mp h with rfl|h'
  · rfl
  · exfalso
    rw [h'] at hx
    exact (not_lt_of_ge hy.le) hx

end MakWindow
