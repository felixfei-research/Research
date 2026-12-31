import KlingerStreamMeasurable

noncomputable section
open Set MeasureTheory Filter
open Classical
open scoped BigOperators NNReal ENNReal Topology
namespace PushyBethe
variable {b k : ℕ}

def UniformConductance (b : ℕ) (W : Set Address) : Prop :=
  ∃ c : ℝ,0<c ∧ ∀ n,c≤rootConductance b W n

theorem uniformConductance_nat (b : ℕ) (W : Set Address) :
    UniformConductance b W ↔ ∃ N : ℕ,∀ n,1/((N:ℝ)+1)≤rootConductance b W n := by
  constructor
  · rintro ⟨c,hc,h⟩
    obtain ⟨N,hN⟩:=exists_nat_gt (1/c)
    refine ⟨N,fun n=>(?_ : 1/((N:ℝ)+1)≤c).trans (h n)⟩
    apply (div_le_iff₀ (by positivity)).mpr
    have hh := (div_lt_iff₀ hc).mp hN
    nlinarith
  · rintro ⟨N,h⟩
    exact ⟨_,by positivity,h⟩

theorem branchConductance_measurable (hb : 0<b) (r : LocalRoute b k) (n : ℕ) (a : Address) :
    Measurable (fun ω : Address ⊕ ℕ→Bool=>branchConductance b (actualWalkable hb r.toPolicy ω) n a) := by
  induction n generalizing a with
  | zero => exact measurable_const
  | succ n ih =>
    let g (ω : Address ⊕ ℕ→Bool) := ∑ x∈physicalChildren b a,
      if x∈actualWalkable hb r.toPolicy ω then branchConductance b (actualWalkable hb r.toPolicy ω) n x else 0
    have hg : Measurable g := Finset.measurable_sum _ (fun x _=>
      Measurable.ite (actualWalkable_mem_measurable hb r.toPolicy x) (ih x) measurable_const)
    have he : (fun ω=>branchConductance b (actualWalkable hb r.toPolicy ω) (n+1) a)=
        (fun ω=>g ω/(1+g ω)) := by
      funext ω
      simp only [branchConductance,walkChildren,Finset.sum_filter,g]
    rw [he]; exact hg.div (measurable_const.add hg)

theorem rootConductance_measurable (hb : 0<b) (r : LocalRoute b k) (n : ℕ) :
    Measurable (fun ω : Address ⊕ ℕ→Bool=>rootConductance b (actualWalkable hb r.toPolicy ω) n) := by
  simp only [rootConductance,walkChildren,Finset.sum_filter]
  exact Finset.measurable_sum _ (fun a _=>Measurable.ite (actualWalkable_mem_measurable hb r.toPolicy a)
    (branchConductance_measurable hb r n a) measurable_const)

def physicalConductanceGood (hb : 0<b) (r : LocalRoute b k) : Set (Address ⊕ ℕ→Bool) :=
  {ω | (actualWalkable hb r.toPolicy ω).Finite ∨ UniformConductance b (actualWalkable hb r.toPolicy ω)}

theorem physicalConductanceGood_measurable (hb : 0<b) (r : LocalRoute b k) :
    MeasurableSet (physicalConductanceGood hb r) := by
  have hfinite : MeasurableSet (physicalFiniteTree hb r) := by
    rw [physicalFiniteTree_stream]
    apply MeasurableSet.preimage _ (exposureStream_measurable _)
    exact MeasurableSet.iUnion (fun n=>queueHit_measurable (b^(k+1)) n (VacancyMachine.initialCount b k))
  have he : physicalConductanceGood hb r=physicalFiniteTree hb r ∪
      ⋃ N : ℕ, ⋂ n : ℕ,{ω | 1/((N:ℝ)+1)≤rootConductance b (actualWalkable hb r.toPolicy ω) n} := by
    ext ω; simp [physicalConductanceGood,physicalFiniteTree,uniformConductance_nat]
  rw [he]
  exact hfinite.union (MeasurableSet.iUnion fun N=>MeasurableSet.iInter fun n=>
    measurableSet_le measurable_const (rootConductance_measurable hb r n))

theorem actualWalkable_stream_determined (hb : 0<b) (r : LocalRoute b k) (ω ω' : Address ⊕ ℕ→Bool)
    (h : exposureStream (VacancyMachine.machineExposure hb r.toPolicy) ω =
      exposureStream (VacancyMachine.machineExposure hb r.toPolicy) ω') :
    actualWalkable hb r.toPolicy ω=actualWalkable hb r.toPolicy ω' := by
  ext a
  simp only [actualWalkable,mem_setOf_eq]
  simp_rw [physicalRun_stream_determined hb r.toPolicy ω ω' h]

theorem conductanceGood_actual_ae (hb : 2≤b) (r : LocalRoute b k)
    (p : ℝ≥0) (hp : p≤1) (hs : 1<((b^(k+1):ℕ):ℝ)*p) :
    ∀ᵐ ω ∂siteVacancyLaw (Address ⊕ ℕ) p hp,ω∈physicalConductanceGood (by omega) r := by
  let hb0 : 0<b := by omega
  let R := VacancyMachine.machineExposure hb0 r.toPolicy
  let F := streamRealization R
  let E := F ⁻¹' physicalConductanceGood hb0 r
  have hE : MeasurableSet E := (physicalConductanceGood_measurable hb0 r).preimage (streamRealization_measurable R)
  have hae : ∀ᵐ η ∂siteVacancyLaw (Address ⊕ ℕ) p hp,virtualStream hb0 r η∈E := by
    filter_upwards [virtual_supercritical_flow_ae hb r p hp hs] with η hη
    change virtualPhysicalField hb0 r η∈physicalConductanceGood hb0 r
    by_cases h:(actualWalkable hb0 r.toPolicy (virtualPhysicalField hb0 r η)).Finite
    · exact Or.inl h
    · exact Or.inr (unitFlow_uniform_conductance b _ (hη h))
  have hstream : ∀ᵐ w ∂vacancyStreamLaw p hp,w∈E := by
    rw [←virtualStream_law hb0 r p hp]
    exact (ae_map_iff (exposureStream_measurable (LabeledMachine.exposure hb0 r)).aemeasurable (p:=fun w=>w∈E) hE).mpr hae
  have hreal : ∀ᵐ ω ∂siteVacancyLaw (Address ⊕ ℕ) p hp,exposureStream R ω∈E := by
    apply (ae_map_iff (exposureStream_measurable R).aemeasurable (p:=fun w=>w∈E) hE).mp
    rw [exposureStream_iid]
    exact hstream
  filter_upwards [hreal] with ω hω
  change F (exposureStream R ω)∈physicalConductanceGood hb0 r at hω
  have he := actualWalkable_stream_determined hb0 r ω (F (exposureStream R ω)) (by
    change exposureStream R ω=exposureStream R (streamRealization R (exposureStream R ω))
    rw [exposureStream_realization])
  change (actualWalkable hb0 r.toPolicy ω).Finite ∨ UniformConductance b (actualWalkable hb0 r.toPolicy ω)
  rw [he]; exact hω

#print axioms conductanceGood_actual_ae
end PushyBethe
