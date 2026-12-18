import WiredStrongLimit
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
open Set Filter Topology Submodule Finset
open scoped ENNReal InnerProductSpace
namespace WiredTransfer
variable {V E : Type*} [DecidableEq V]

noncomputable def vertexDelta (v : V) : L2 V := lp.single 2 v 1

theorem vertexDelta_finite (v : V) : {i | vertexDelta v i≠0}.Finite := by
  apply (Set.finite_singleton v).subset
  intro i hi
  by_contra h
  exact hi (by simp [vertexDelta,lp.single_apply,h,Ne.symm h])

noncomputable def edgeColumn (N : Network V E) (v : V) : L2 E :=
  ⟨edgeGrad N (vertexDelta v),ℓ2_mk_sq _
    (finite_support_energy N (vertexDelta v) (vertexDelta_finite v))⟩

theorem edgeColumn_pair (N : Network V E) (v : V) :
    (vertexDelta v,edgeColumn N v)∈graph N := fun _=>rfl

noncomputable def finiteWiredSpace (N : Network V E) (s : Finset V) : Submodule ℝ (L2 E) :=
  Submodule.span ℝ ((edgeColumn N) '' (s : Set V))

noncomputable instance finiteWiredFiniteDimensional (N : Network V E) (s : Finset V) :
    FiniteDimensional ℝ (finiteWiredSpace N s) :=
  Module.Finite.span_of_finite _ (s.finite_toSet.image _)

noncomputable def finiteWiredProjection (N : Network V E) (s : Finset V) (y : L2 E) : L2 E :=
  (finiteWiredSpace N s).starProjection y

theorem finiteWired_mono (N : Network V E) : Monotone (finiteWiredSpace N) := by
  intro a b hab
  apply Submodule.span_mono
  exact image_subset _ hab

theorem finiteWired_le_range (N : Network V E) (s : Finset V) :
    finiteWiredSpace N s≤gradientRange N := by
  apply Submodule.span_le.mpr
  rintro _ ⟨v,_,rfl⟩
  exact ⟨(vertexDelta v,edgeColumn N v),edgeColumn_pair N v,rfl⟩

theorem finite_support_gradient_mem (N : Network V E) (z : graph N) (s : Finset V)
    (hz : ∀ v ∉ s,z.val.1 v=0) : z.val.2∈finiteWiredSpace N s := by
  let vv : L2 V := ∑ v ∈ s,(z.val.1 v:ℝ) • vertexDelta v
  let ee : L2 E := ∑ v ∈ s,(z.val.1 v:ℝ) • edgeColumn N v
  have hEE : ee∈finiteWiredSpace N s := by
    apply (finiteWiredSpace N s).sum_mem
    intro v hv
    apply (finiteWiredSpace N s).smul_mem
    exact Submodule.subset_span ⟨v,hv,rfl⟩
  have hPair : (vv,ee)∈graph N := by
    have h : (∑ v ∈ s,(z.val.1 v:ℝ) • (vertexDelta v,edgeColumn N v))∈graph N := by
      apply (graph N).sum_mem
      intro v _
      exact (graph N).smul_mem _ (edgeColumn_pair N v)
    convert h using 1
    apply Prod.ext
    · simp [vv,Prod.fst_sum,Prod.smul_fst]
    · simp [ee,Prod.snd_sum,Prod.smul_snd]
  have hvv : vv=z.val.1 := by
    ext i
    classical
    change (∑ v ∈ s,(z.val.1 v:ℝ) • vertexDelta v) i=z.val.1 i
    simp only [lp.coeFn_sum,lp.coeFn_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      vertexDelta,lp.single_apply,mul_ite,mul_one,mul_zero]
    by_cases hi : i∈s
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j hj hji
        simp [hji,Ne.symm hji]
      · exact fun h=>False.elim (h hi)
    · rw [Finset.sum_eq_zero, hz _ hi]
      intro j hj
      have hji : j≠i:=fun h=>hi (h ▸ hj)
      simp [hji,Ne.symm hji]
  have hee : ee=z.val.2 := by
    ext e
    have p := hPair e
    change ee e=edgeGrad N vv e at p
    rw [hvv] at p
    exact p.trans (z.property e).symm
  rwa [hee] at hEE

theorem finite_wiring_closure (N : Network V E) :
    (⨆ s : Finset V,finiteWiredSpace N s).topologicalClosure=wiredSpace N := by
  let H := (⨆ s : Finset V,finiteWiredSpace N s).topologicalClosure
  apply le_antisymm
  · apply Submodule.topologicalClosure_minimal
    · exact iSup_le (fun s=>(finiteWired_le_range N s).trans (le_topologicalClosure _))
    · exact isClosed_closure
  · apply Submodule.topologicalClosure_minimal _ _ isClosed_closure
    rintro _ ⟨⟨u,g⟩,hG,rfl⟩
    let z : graph N := ⟨(u,g),hG⟩
    have ht : Tendsto (fun δ=>(positiveCut N z δ).val.2) (𝓝[>] 0) (𝓝 g) :=
      continuous_snd.continuousAt.tendsto.comp (cutGraph_tendsto N z)
    apply IsClosed.mem_of_tendsto (s:=(H : Set (L2 E))) isClosed_closure ht
    filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with δ hδ
    have hp : 0<δ := hδ
    let w := positiveCut N z δ
    have hz : {v | w.val.1 v≠0}.Finite := by
      simpa only [w,positiveCut,max_eq_left hp.le] using cutGraph_finite N z hp
    have hm := finite_support_gradient_mem N w hz.toFinset (fun v hv=>by
      by_contra h
      exact hv ((Set.Finite.mem_toFinset hz).2 h))
    exact le_topologicalClosure _ (le_iSup (finiteWiredSpace N) hz.toFinset hm)

theorem finite_wiring_strong_limit (N : Network V E) (y : L2 E) :
    Tendsto (fun s : Finset V=>finiteWiredProjection N s y) atTop (𝓝 (wiredProjection N y)) := by
  have h := starProjection_tendsto_closure_iSup (finiteWiredSpace N) (finiteWired_mono N) y
  have he := eq_starProjection_of_eq_submodule (finite_wiring_closure N) y
  change (⨆ i, finiteWiredSpace N i).topologicalClosure.starProjection y =
    wiredProjection N y at he
  rw [he] at h
  exact h

end WiredTransfer
