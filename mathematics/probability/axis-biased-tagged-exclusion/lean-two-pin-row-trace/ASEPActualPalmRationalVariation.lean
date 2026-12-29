import ASEPActualPalmFiniteVariationDeletion
import ASEPActualPalmFinitePathVariationBound
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def actualPalmBoundedRatTimes (N:ℕ) (S:Finset ℚ):Finset ℝ:=
  insert 0 ((S.filter fun q:ℚ=>-(N:ℝ)≤(q:ℝ)∧(q:ℝ)≤N).image fun q:ℚ=>(q:ℝ))

theorem actualPalmBoundedRatTimesNonempty (N:ℕ) (S:Finset ℚ):
    (actualPalmBoundedRatTimes N S).Nonempty:=⟨0,Finset.mem_insert_self _ _⟩

theorem actualPalmBoundedRatTimesBound (N:ℕ) (S:Finset ℚ) (t:ℝ) (ht:t∈actualPalmBoundedRatTimes N S):
    -(N:ℝ)≤t∧t≤N:=by
  unfold actualPalmBoundedRatTimes at ht
  rcases Finset.mem_insert.mp ht with rfl|h
  · exact ⟨neg_nonpos.mpr (Nat.cast_nonneg _),Nat.cast_nonneg _⟩
  · obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp h
    exact (Finset.mem_filter.mp hq).2

theorem actualPalmBoundedRatTimesMono (N:ℕ) (S T:Finset ℚ) (h:S⊆T):
    actualPalmBoundedRatTimes N S⊆actualPalmBoundedRatTimes N T:=by
  intro t ht
  unfold actualPalmBoundedRatTimes at *
  rcases Finset.mem_insert.mp ht with rfl|h'
  · exact Finset.mem_insert_self _ _
  · obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp h'
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨q,Finset.mem_filter.mpr ⟨h (Finset.mem_filter.mp hq).1,(Finset.mem_filter.mp hq).2⟩,rfl⟩)

def actualPalmRatVariation (N:ℕ) (S:Finset ℚ) (x:Site) (a:ActualPalmRealTimePath):ℝ≥0∞:=
  actualBoolFiniteVariation (actualPalmTimeSize (actualPalmBoundedRatTimes N S))
    (fun i=>a (actualPalmTimeGrid _ (actualPalmBoundedRatTimesNonempty N S) i,x))

theorem actualPalmRatVariationMeasurable (N:ℕ) (S:Finset ℚ) (x:Site):
    Measurable (actualPalmRatVariation N S x):=
  actualBoolFiniteVariationMeasurable _ _ (fun i=>measurable_pi_apply _)

theorem actualPalmRatVariationMono (N:ℕ) (S T:Finset ℚ) (h:S⊆T) (x:Site) (a:ActualPalmRealTimePath):
    actualPalmRatVariation N S x a≤actualPalmRatVariation N T x a:=by
  let s:=actualPalmBoundedRatTimes N S
  let t:=actualPalmBoundedRatTimes N T
  let hs:=actualPalmBoundedRatTimesNonempty N S
  let ht:=actualPalmBoundedRatTimesNonempty N T
  let e:=actualPalmTimeSetEmbedding s t hs ht (actualPalmBoundedRatTimesMono N S T h)
  let b:=fun i=>a (actualPalmTimeGrid t ht i,x)
  have hb:(fun i=>a (actualPalmTimeGrid s hs i,x))=b∘e:=by
    funext i
    change a (actualPalmTimeGrid s hs i,x)=a (actualPalmTimeGrid t ht (e i),x)
    unfold e
    rw [actualPalmTimeSetEmbeddingExact]
  unfold actualPalmRatVariation
  change actualBoolFiniteVariation _ (fun i=>a (actualPalmTimeGrid s hs i,x))≤actualBoolFiniteVariation _ b
  rw [hb]
  exact actualBoolFiniteVariationRestrict _ _ b e

theorem actualPalmRatVariationExpected (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (x:Site):
    ∃C:ℝ,0≤C∧∀N:ℕ,∀S:Finset ℚ,
      (∫⁻a,actualPalmRatVariation N S x a ∂actualPalmRealTimeMeasure ρ hρ hρ1 p hp)≤ENNReal.ofReal (C*(2*N)):=by
  obtain ⟨C,hC,H⟩:=actualPalmRealTimeVariationBound ρ hρ hρ1 p hp hpos x
  refine ⟨C,hC,?_⟩
  intro N S
  let s:=actualPalmBoundedRatTimes N S
  let hs:=actualPalmBoundedRatTimesNonempty N S
  let n:=actualPalmTimeSize s
  let τ:=actualPalmTimeGrid s hs
  have h0:=actualPalmBoundedRatTimesBound N S (τ 0) (Finset.orderEmbOfFin_mem s (actualPalmTimeCard s hs) 0)
  have h1:=actualPalmBoundedRatTimesBound N S (τ (Fin.last n)) (Finset.orderEmbOfFin_mem s (actualPalmTimeCard s hs) _)
  exact (H n τ τ.monotone).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by linarith [h0.1,h1.2]) hC))

theorem actualPalmRatVariationFiniteAE (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i):
    ∀ᵐa ∂actualPalmRealTimeMeasure ρ hρ hρ1 p hp,∀N:ℕ,∀x:Site,(⨆S:Finset ℚ,actualPalmRatVariation N S x a)<⊤:=by
  rw [ae_all_iff]
  intro N
  rw [ae_all_iff]
  intro x
  obtain ⟨C,hC,H⟩:=actualPalmRatVariationExpected ρ hρ hρ1 p hp hpos x
  have hm:∀S:Finset ℚ,Measurable (actualPalmRatVariation N S x):=fun S=>actualPalmRatVariationMeasurable N S x
  have hd:Directed (·≤·) (fun S:Finset ℚ=>actualPalmRatVariation N S x):=by
    intro S T
    refine ⟨S∪T,fun a=>actualPalmRatVariationMono N S _ Finset.subset_union_left x a,fun a=>actualPalmRatVariationMono N T _ Finset.subset_union_right x a⟩
  apply ae_lt_top (Measurable.iSup hm)
  rw [lintegral_iSup_directed (fun S=>(hm S).aemeasurable) hd]
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iSup_le (H N))

#print axioms actualPalmBoundedRatTimesBound
#print axioms actualPalmBoundedRatTimesMono
#print axioms actualPalmRatVariationMeasurable
#print axioms actualPalmRatVariationMono
#print axioms actualPalmRatVariationExpected
#print axioms actualPalmRatVariationFiniteAE
end
end ASEPTwoPin
