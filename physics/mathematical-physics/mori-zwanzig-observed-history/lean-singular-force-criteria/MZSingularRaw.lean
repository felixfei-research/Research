import MZSingularExtrapolation
import MZRawRangeSufficiency

open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace MZResidue
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (K : Submodule ℂ H) [K.HasOrthogonalProjection] [CompleteSpace K]
variable (L : H →ₗ.[ℂ] H)

theorem singular_rawCompression_graph (x y : K) :
    (x,y) ∈ (MZYosida.rawCompression K L).graph ↔
      ∃ f : H, ((x:H),f)∈L.graph ∧ K.starProjection f=(y:H) := by
  let A := MZYosida.rawCompression K L
  constructor
  · intro h
    obtain ⟨u,hu,huy⟩ := A.mem_graph_iff.mp h
    let v : L.domain := ⟨(u.1:H),u.2⟩
    have he : (v:H)=(x:H) := congrArg (fun u : K=>(u:H)) hu
    refine ⟨L v,L.mem_graph_iff.mpr ⟨v,he,rfl⟩,?_⟩
    rw [← MZYosida.raw_apply_coe u,huy]
  · rintro ⟨f,hf,hy⟩
    obtain ⟨u,hu,huf⟩ := L.mem_graph_iff.mp hf
    change (u:H)=(x:H) at hu
    let v : A.domain := ⟨x, by
      change (x:H) ∈ L.domain
      rw [← hu]
      exact u.2⟩
    refine A.mem_graph_iff.mpr ⟨v,rfl,?_⟩
    apply Subtype.ext
    rw [MZYosida.raw_apply_coe]
    have he : (⟨(v.1:H),v.2⟩ : L.domain)=u := Subtype.ext hu.symm
    rw [he,huf,hy]

theorem singular_minimum_graph_dissipative
    (U : ℝ→H→L[ℂ] H) (hc : ∀ t≥0,∀ v, ‖U t v‖≤‖v‖)
    (h0 : ∀ v,U 0 v=v) (hgen : MZRawDyson.GeneratedBy L U)
    (hA : (MZYosida.rawCompression K L).IsClosable) :
    ∀ {x y : K}, (x,y)∈(MZYosida.rawCompression K L).closure.graph → (inner ℂ x y).re≤0 := by
  intro x y hp
  rw [← hA.graph_closure_eq_closure_graph] at hp
  let C : Set (K×K) := {v | (inner ℂ v.1 v.2).re≤0}
  have hC : IsClosed C := isClosed_le
    (Complex.continuous_re.comp (continuous_fst.inner continuous_snd)) continuous_const
  apply hC.closure_subset (closure_mono ?_ hp)
  intro w hw
  obtain ⟨f,hf,hqf⟩ := (singular_rawCompression_graph K L w.1 w.2).mp hw
  have hM := generatorGraph_dissipative U hc h0 ((hgen _ _).mp hf)
  have he := K.starProjection_inner_eq_zero f (w.1:H) w.1.property
  rw [inner_sub_left,sub_eq_zero,hqf] at he
  have hh := congrArg (starRingEnd ℂ) he
  change (starRingEnd ℂ) (inner ℂ f (w.1:H)) = (starRingEnd ℂ) (inner ℂ (w.2:H) (w.1:H)) at hh
  rw [inner_conj_symm,inner_conj_symm] at hh
  change (inner ℂ (w.1:H) (w.2:H)).re≤0
  rwa [hh] at hM

theorem singular_integrated_forced_unique {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (G : Submodule ℂ (V×V))
    (hG : ∀ {x y}, (x,y)∈G → (inner ℂ x y).re≤0)
    (T : ℝ) (hT : 0<T) (F : ℝ→V) (u v : ℝ→V) (hu : Continuous u) (hv : Continuous v)
    (hU : ∀ t∈Icc 0 T, (primitive u t,u t-F t)∈G)
    (hV : ∀ t∈Icc 0 T, (primitive v t,v t-F t)∈G) : ∀ t∈Icc 0 T,u t=v t := by
  let Z := fun s => primitive u s-primitive v s
  have hZ (s : ℝ) : HasDerivAt Z (u s-v s) s := (MZRaw.prim_der hu s).sub (MZRaw.prim_der hv s)
  have hG' (s) (hs : s∈Icc 0 T) : (Z s,u s-v s)∈G := by
    have he := G.sub_mem (hU s hs) (hV s hs)
    change (Z s,(u s-F s)-(v s-F s))∈G at he
    rwa [show (u s-F s)-(v s-F s)=u s-v s by abel] at he
  have h0 (s) (hs : s∈Icc 0 T) : Z s=0 := by
    have h := MZRaw.norm_energy (⊤ : Submodule ℂ V) G (ω:=0)
      (fun {_ _} he=>by simpa using hG he) Z (fun s _=>(hZ s).continuousAt.continuousWithinAt)
      (fun _ _=>Submodule.mem_top) (fun t ht=>⟨u t-v t,
        hG' t ⟨ht.1.le,ht.2.le.trans hs.2⟩,by simpa [Submodule.starProjection_top] using hZ t⟩) hs.1
    simpa [Z,primitive] using h
  intro t ht
  have hd : HasDerivWithinAt Z (u t-v t) (Icc 0 T) t := (hZ t).hasDerivWithinAt
  have hdc : HasDerivWithinAt Z 0 (Icc 0 T) t :=
    (hasDerivWithinAt_const t (Icc 0 T) (0:V)).congr (fun s hs=>h0 _ hs) (h0 _ ht)
  have hh := uniqueDiffOn_Icc hT t ht
  exact sub_eq_zero.mp ((hd.derivWithin hh).symm.trans (hdc.derivWithin hh))

theorem singular_integrated_unique {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (G : Submodule ℂ (V×V))
    (hG : ∀ {x y}, (x,y)∈G → (inner ℂ x y).re≤0)
    (T : ℝ) (hT : 0<T) (g : V) (u v : ℝ→V) (hu : Continuous u) (hv : Continuous v)
    (hU : ∀ t∈Icc 0 T, (primitive u t,u t-g)∈G)
    (hV : ∀ t∈Icc 0 T, (primitive v t,v t-g)∈G) : ∀ t∈Icc 0 T,u t=v t :=
  singular_integrated_forced_unique G (fun h=>hG h) T hT (fun _=>g) u v hu hv hU hV

#print axioms singular_minimum_graph_dissipative
#print axioms singular_integrated_unique
end MZResidue
