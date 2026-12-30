import ASEP1DGapProductPrefix
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
def gapInfiniteMeasure (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1):Measure (Sum ℕ ℕ→ℕ):=
  Measure.infinitePi (fun _ : Sum ℕ ℕ=>geometricPalmMeasure ρ hρ hρ1)
theorem gapInfinite_prefix_product (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (m n:ℕ):
    Measure.map (gapPrefixProjection m n) (gapInfiniteMeasure ρ hρ hρ1)=
      Measure.pi (fun _ : Sum (Fin m) (Fin n)=>geometricPalmMeasure ρ hρ hρ1):=by
  apply Measure.ext_of_singleton
  intro x
  rw [Measure.map_apply (gapPrefixProjection_measurable m n) (measurableSet_singleton _)]
  let e:=gapPrefixEmbedding m n
  -- Avoid an inhabitance requirement when the prefix is empty.
  let w:Sum ℕ ℕ→ℕ:=fun i=>if h:∃j:Sum (Fin m) (Fin n),e j=i then x (Classical.choose h) else 0
  let T:Finset (Sum ℕ ℕ):=Finset.univ.map e
  have hw:∀j,w (e j)=x j:=by
    intro j
    unfold w
    have h:∃j':Sum (Fin m) (Fin n),e j'=e j:=⟨j,rfl⟩
    rw [dif_pos h,e.injective (Classical.choose_spec h)]
  have he:(gapPrefixProjection m n)⁻¹'{x}=(↑T:Set (Sum ℕ ℕ)).pi (fun i=>{w i}):=by
    ext y
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_pi,Finset.mem_coe]
    constructor
    · intro H i hi
      obtain ⟨j,_,rfl⟩:=Finset.mem_map.mp hi
      rw [hw]
      exact congrFun H j
    · intro H
      funext i
      have HH:=H (e i) (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
      rw [hw] at HH
      exact HH
  rw [he]
  unfold gapInfiniteMeasure
  rw [Measure.infinitePi_pi _ (fun i _=>measurableSet_singleton _)]
  have hx:{x}=Set.univ.pi (fun i=>{x i}):=by
    ext y;simp only [Set.mem_singleton_iff,Set.mem_pi,Set.mem_univ,true_implies];exact funext_iff
  rw [hx,Measure.pi_pi]
  unfold T
  rw [Finset.prod_map]
  simp_rw [hw]
theorem gapPair_infinite_product (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1):
    Measure.map gapPair (palmMeasure ρ hρ hρ1)=gapInfiniteMeasure ρ hρ hρ1:=by
  apply Measure.eq_infinitePi
  intro S A hA
  -- Each finite cylinder factors through a common prefix length.
  let num:Sum ℕ ℕ→ℕ:=Sum.elim id id
  let U:=insert 0 (S.image num)
  have hU:U.Nonempty:=⟨0,Finset.mem_insert_self _ _⟩
  let N:=U.max' hU+1
  have hn:∀i∈S,num i<N:=fun i hi=>Nat.lt_succ_of_le (Finset.le_max' U (num i) (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,hi,rfl⟩)))
  let e:=gapPrefixEmbedding N N
  let inv: S→Sum (Fin N) (Fin N):=fun i=>match hi:i.val with
    | .inl j=>.inl ⟨j,by simpa [num,hi] using hn i.val i.2⟩
    | .inr j=>.inr ⟨j,by simpa [num,hi] using hn i.val i.2⟩
  have hinv:∀i:S,e (inv i)=i.val:=by
    rintro ⟨i,hi⟩
    cases i <;> rfl
  let B:Set (Sum (Fin N) (Fin N)→ℕ):={w|∀i:S,w (inv i)∈A i.val}
  have hB:MeasurableSet B:=MeasurableSet.of_discrete
  have he:(↑S:Set (Sum ℕ ℕ)).pi A=(gapPrefixProjection N N)⁻¹' B:=by
    ext g
    simp only [Set.mem_pi,Finset.mem_coe,Set.mem_preimage,B,Set.mem_setOf_eq,gapPrefixProjection]
    simp_rw [show ∀i:S,g (gapPrefixEmbedding N N (inv i))=g i.val from fun i=>congrArg g (hinv i)]
    exact ⟨fun H i=>H i i.2,fun H i hi=>H ⟨i,hi⟩⟩
  have h1:Measure.map (gapPrefixProjection N N) (Measure.map gapPair (palmMeasure ρ hρ hρ1))=
    Measure.map (gapPrefixProjection N N) (gapInfiniteMeasure ρ hρ hρ1):=by
    rw [Measure.map_map (gapPrefixProjection_measurable _ _) gapPair_measurable]
    exact (gapPair_prefix_product ρ hρ hρ1 N N).trans (gapInfinite_prefix_product ρ hρ hρ1 N N).symm
  have h2:(Measure.map gapPair (palmMeasure ρ hρ hρ1)) ((↑S:Set (Sum ℕ ℕ)).pi A)=gapInfiniteMeasure ρ hρ hρ1 ((↑S:Set (Sum ℕ ℕ)).pi A):=by
    rw [he,←Measure.map_apply (gapPrefixProjection_measurable _ _) hB,←Measure.map_apply (gapPrefixProjection_measurable _ _) hB,h1]
  exact h2.trans (Measure.infinitePi_pi _ hA)
theorem actualGapPair_infinite_product (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z) (t:NNReal):
    Measure.map (fun a=>gapPair (envAt S a t)) (pathLaw S ρ hρ hρ1 p hp)=gapInfiniteMeasure ρ hρ hρ1:=by
  change Measure.map (gapPair ∘ (fun a=>envAt S a t)) (pathLaw S ρ hρ hρ1 p hp)=_
  rw [←Measure.map_map gapPair_measurable (envAt_measurable S t),envAt_stationary S hS ρ hρ hρ1 p hp t,gapPair_infinite_product]
#print axioms gapInfinite_prefix_product
#print axioms gapPair_infinite_product
#print axioms actualGapPair_infinite_product
end
end ASEP1D
