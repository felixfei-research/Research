import ASEPActualPalmGridWeightTimeReversal
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 12000000

def actualPalmGridRectangle {n:ℕ} (S:Fin n→Set ActualPalmConfig):Set (Fin n→ActualPalmConfig):={a|∀i,a i∈S i}

theorem actualPalmGridRectangleMeasurable {n:ℕ} (S:Fin n→Set ActualPalmConfig) (hS:∀i,MeasurableSet (S i)):
    MeasurableSet (actualPalmGridRectangle S):=by
  have he:actualPalmGridRectangle S=⋂i,(fun a:Fin n→ActualPalmConfig=>a i) ⁻¹' S i:=by ext a; simp [actualPalmGridRectangle]
  rw [he]
  exact MeasurableSet.iInter fun i=>measurable_pi_apply i (hS i)

def actualPalmGridRectangles (n:ℕ):Set (Set (Fin n→ActualPalmConfig)):=
  {s|∃S, (∀i,MeasurableSet (S i)) ∧ s=actualPalmGridRectangle S}

theorem actualPalmGridRectangleGenerate (n:ℕ):
    (inferInstance:MeasurableSpace (Fin n→ActualPalmConfig))=MeasurableSpace.generateFrom (actualPalmGridRectangles n):=by
  apply le_antisymm
  · change MeasurableSpace.pi≤_
    unfold MeasurableSpace.pi
    apply iSup_le
    intro i s hs
    obtain ⟨t,ht,rfl⟩:=MeasurableSpace.measurableSet_comap.mp hs
    apply MeasurableSpace.measurableSet_generateFrom
    refine ⟨fun j=>if j=i then t else univ,fun j=>by by_cases hj:j=i <;> simp [hj,ht],?_⟩
    ext a
    constructor
    · intro ha j
      change a i∈t at ha
      by_cases hj:j=i
      · subst j;simpa using ha
      · simp [hj]
    · intro ha
      have hh:=ha i
      simpa using hh
  · apply MeasurableSpace.generateFrom_le
    intro s hs
    obtain ⟨S,hS,rfl⟩:=hs
    exact actualPalmGridRectangleMeasurable S hS

theorem actualPalmGridRectanglePiSystem (n:ℕ):IsPiSystem (actualPalmGridRectangles n):=by
  intro s hs t ht _
  obtain ⟨S,hS,rfl⟩:=hs
  obtain ⟨T,hT,rfl⟩:=ht
  refine ⟨fun i=>S i∩T i,fun i=>(hS i).inter (hT i),?_⟩
  ext a
  constructor
  · intro h i;exact ⟨h.1 i,h.2 i⟩
  · intro h;exact ⟨fun i=>(h i).1,fun i=>(h i).2⟩

theorem actualPalmGridRectangleMeasureExt {n:ℕ} (μ ν:Measure (Fin n→ActualPalmConfig)) [IsFiniteMeasure μ]
    (h:∀S:Fin n→Set ActualPalmConfig,(∀i,MeasurableSet (S i))→μ (actualPalmGridRectangle S)=ν (actualPalmGridRectangle S)):μ=ν:=by
  apply Measure.ext_of_generateFrom_of_iUnion (actualPalmGridRectangles n) (fun _:ℕ=>univ)
    (actualPalmGridRectangleGenerate n) (actualPalmGridRectanglePiSystem n)
  · change (⋃_:ℕ,(univ:Set (Fin n→ActualPalmConfig)))=univ;ext a;simp
  · intro i;exact ⟨fun _=>univ,fun _=>MeasurableSet.univ,by ext a;simp [actualPalmGridRectangle]⟩
  · intro i;exact measure_ne_top _ _
  · intro s hs;obtain ⟨S,hS,rfl⟩:=hs;exact h S hS

theorem actualPalmGridRectangleIndicator {n:ℕ} (S:Fin n→Set ActualPalmConfig) (a:Fin n→ActualPalmConfig):
    (∏i,(S i).indicator (1:ActualPalmConfig→ℝ≥0∞) (a i))=(actualPalmGridRectangle S).indicator (1:(Fin n→ActualPalmConfig)→ℝ≥0∞) a:=by
  by_cases ha:a∈actualPalmGridRectangle S
  · rw [Set.indicator_of_mem ha]
    apply Finset.prod_eq_one
    intro i _
    rw [Set.indicator_of_mem (ha i)]
    rfl
  · rw [Set.indicator_of_notMem ha]
    change ¬(∀i,a i∈S i) at ha
    push_neg at ha
    obtain ⟨i,hi⟩:=ha
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact Set.indicator_of_notMem hi _

theorem actualPalmGridWeightedRectangle (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (n:ℕ) (τ:Fin (n+1)→ℝ) (hτ:Monotone τ) (S:Fin (n+1)→Set ActualPalmConfig) (hS:∀i,MeasurableSet (S i)):
    actualPalmGridWeightedIntegral ρ hρ hρ1 p hp n τ hτ (fun i=>(S i).indicator 1)=
    actualPalmFiniteGridLaw ρ hρ hρ1 p hp n τ hτ (actualPalmGridRectangle S):=by
  unfold actualPalmGridWeightedIntegral
  simp_rw [actualPalmGridRectangleIndicator]
  rw [lintegral_indicator (actualPalmGridRectangleMeasurable S hS)]
  simp

theorem actualPalmFiniteGridTimeReversal (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (n:ℕ) (τ:Fin (n+1)→ℝ) (hτ:Monotone τ):
    Measure.map (fun a:Fin (n+1)→ActualPalmConfig=>fun i=>a i.rev) (actualPalmFiniteGridLaw ρ hρ hρ1 p hp n τ hτ)=
    actualPalmFiniteGridLaw ρ hρ hρ1 (actualPalmReflectRate p) (actualPalmReflectRateNonneg p hp) n
      (fun i=>-τ i.rev) (actualPalmReverseGridMonotone n τ hτ):=by
  let ν:=actualPalmFiniteGridLaw ρ hρ hρ1 p hp n τ hτ
  haveI:IsProbabilityMeasure ν:=actualPalmFiniteGridProbability ρ hρ hρ1 p hp n τ hτ
  let rev:=fun a:Fin (n+1)→ActualPalmConfig=>fun (i:Fin (n+1))=>a i.rev
  have hr:Measurable rev:=measurable_pi_lambda _ fun i=>measurable_pi_apply i.rev
  haveI:IsProbabilityMeasure (Measure.map rev ν):=⟨by rw [Measure.map_apply hr MeasurableSet.univ,preimage_univ,measure_univ]⟩
  change Measure.map rev ν=_
  apply actualPalmGridRectangleMeasureExt
  intro S hS
  rw [Measure.map_apply hr (actualPalmGridRectangleMeasurable S hS)]
  have he:rev ⁻¹' actualPalmGridRectangle S=actualPalmGridRectangle (fun i=>S i.rev):=by
    ext a
    constructor
    · intro h i
      have H:=h i.rev
      simpa [rev] using H
    · intro h i
      have H:=h i.rev
      simpa [rev] using H
  rw [he]
  unfold ν
  rw [←actualPalmGridWeightedRectangle _ _ _ _ _ _ _ _ _ (fun i=>hS i.rev)]
  have hm:∀i:Fin (n+1),Measurable ((S i.rev).indicator (1:ActualPalmConfig→ℝ≥0∞)):=fun i=>measurable_const.indicator (hS i.rev)
  rw [actualPalmGridWeightedTimeReversal ρ hρ hρ1 p hp hpos _ _ _ _ hm]
  simp only [Fin.rev_rev]
  exact actualPalmGridWeightedRectangle _ _ _ _ _ _ _ _ _ hS

#print axioms actualPalmGridRectangleGenerate
#print axioms actualPalmGridRectanglePiSystem
#print axioms actualPalmGridRectangleMeasureExt
#print axioms actualPalmGridRectangleIndicator
#print axioms actualPalmGridWeightedRectangle
#print axioms actualPalmFiniteGridTimeReversal
end
end ASEPTwoPin
