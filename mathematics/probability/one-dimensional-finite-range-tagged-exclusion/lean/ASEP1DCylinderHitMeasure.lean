import ASEP1DCylinderHitLimit
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
def eventualGridHit {Ω:Type*} (G:ℕ→Set Ω):Set Ω:={a|∀ᶠn:ℕ in atTop,a∈G n}
theorem eventualGridHit_eq {Ω:Type*} (G:ℕ→Set Ω):
    eventualGridHit G=⋃N:ℕ,⋂n:ℕ,⋂(_ : N≤n),G n:=by
  ext a;simp only [eventualGridHit,mem_setOf_eq,mem_iUnion,mem_iInter,eventually_atTop]
theorem eventualGridHit_measure_bound {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) (G:ℕ→Set Ω) (hG:∀n,MeasurableSet (G n))
    (C:ℕ→ℝ≥0∞) (L:ℝ≥0∞) (hC:Tendsto C atTop (𝓝 L)) (hB:∀ᶠn:ℕ in atTop,μ (G n)≤C n):
    μ (eventualGridHit G)≤L:=by
  let E:=fun N:ℕ=>⋂n:ℕ,⋂(_ : N≤n),G n
  have hE:Monotone E:=by
    intro i j hij a ha
    simp only [E,mem_iInter] at ha ⊢
    exact fun n hn=>ha n (hij.trans hn)
  have hEm:∀N,MeasurableSet (E N):=fun N=>MeasurableSet.iInter fun n=>MeasurableSet.iInter fun _=>hG n
  rw [eventualGridHit_eq]
  change μ (⋃N:ℕ,E N)≤L
  rw [hE.measure_iUnion]
  apply iSup_le;intro N
  apply ge_of_tendsto hC
  filter_upwards [hB,eventually_ge_atTop N] with n hn hN
  apply (measure_mono _).trans hn
  exact fun a ha=>by simp only [E,mem_iInter] at ha;exact ha n hN
theorem localCylinderGridBound_limit (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D V:Finset Site) (p:Site→ℝ) (hp:∀z,0≤p z)
    (A:Set ActualPalmConfig) (T:NNReal):
    Tendsto (fun n:ℕ=>actualPalmBernoulliMeasure ρ hρ hρ1 A *
        (1+(n+1:ℕ)*ENNReal.ofReal (localCylinderExitBound D V p (rankMeshWidth 0 T n:ℝ)))) atTop
      (𝓝 (actualPalmBernoulliMeasure ρ hρ hρ1 A *
        (1+ENNReal.ofReal ((T:ℝ)*((2*(V.card:ℝ)+1)*(∑z∈D,p z)))))):=by
  let B:ℝ:=(2*(V.card:ℝ)+1)*(∑z∈D,p z)
  let K:ℝ:=(8*(∑z∈D,p z))^2*actualPalmMarkedTaylorTailConstant V.card
  have he:∀n:ℕ,(n+1:ℕ)*ENNReal.ofReal (localCylinderExitBound D V p (rankMeshWidth 0 T n:ℝ))=
      ENNReal.ofReal ((T:ℝ)*B+(T:ℝ)*K*(rankMeshWidth 0 T n:ℝ)):=by
    intro n
    rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hD:((n+1:ℕ):ℝ)*(rankMeshWidth 0 T n:ℝ)=(T:ℝ):=by
      have H:=congrArg (fun x:NNReal=>(x:ℝ)) (rankMeshWidth_mul 0 T n)
      simpa using H
    unfold localCylinderExitBound B K
    calc
      _=(((n+1:ℕ):ℝ)*(rankMeshWidth 0 T n:ℝ))*((2*(V.card:ℝ)+1)*(∑z∈D,p z))+
        (((n+1:ℕ):ℝ)*(rankMeshWidth 0 T n:ℝ))*((8*(∑z∈D,p z))^2*actualPalmMarkedTaylorTailConstant V.card)*(rankMeshWidth 0 T n:ℝ):=by ring
      _=_:=by rw [hD]
  have hd:Tendsto (fun n:ℕ=>(rankMeshWidth 0 T n:ℝ)) atTop (𝓝 0):=by
    apply tendsto_order.mpr
    exact ⟨fun x hx=>Eventually.of_forall fun n=>hx.trans_le (rankMeshWidth 0 T n).2,fun x hx=>rankMeshWidth_small 0 T (zero_le _) x hx⟩
  have H:=(tendsto_const_nhds (x:=(T:ℝ)*B)).add ((tendsto_const_nhds (x:=(T:ℝ)*K)).mul hd)
  have H':Tendsto (fun n:ℕ=>(T:ℝ)*B+(T:ℝ)*K*(rankMeshWidth 0 T n:ℝ)) atTop (𝓝 ((T:ℝ)*B)):=by simpa only [mul_zero,add_zero] using H
  simp_rw [he]
  have h2:=(tendsto_const_nhds (x:=(1:ℝ≥0∞))).add (ENNReal.tendsto_ofReal H')
  exact ENNReal.Tendsto.const_mul h2 (by simp)
theorem envCylinderEventualGridHit_mass (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D V:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ) (hp:∀z,0≤p z)
    (A:Set ActualPalmConfig) (hA:∀η ξ:ActualPalmConfig,(∀x∈V,η x=ξ x)→(η∈A↔ξ∈A))
    (T:NNReal) (hT:0<T):
    asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
      (eventualGridHit (fun n=>cylinderGridHit (fun i=>envCylinderEvent D A (rankMeshTime 0 (rankMeshWidth 0 T n) i)) (n+1)))≤
      actualPalmBernoulliMeasure ρ hρ hρ1 A *
        (1+ENNReal.ofReal ((T:ℝ)*((2*(V.card:ℝ)+1)*(∑z∈D,p z)))):=by
  apply eventualGridHit_measure_bound _ _ _ _ _ (localCylinderGridBound_limit ρ hρ hρ1 D V p hp A T)
  · have hM:0≤8*(∑z∈D,p z):=mul_nonneg (by norm_num) (Finset.sum_nonneg fun z _=>hp z)
    have H:=rankMeshWidth_small 0 T (zero_le _) (1/(2*(8*(∑z∈D,p z)+1))) (by positivity)
    filter_upwards [H] with n hn
    apply envCylinderGridHit_bound ρ hρ hρ1 D V hD p hp A hA T hT n
    have h:= (lt_div_iff₀ (by linarith:0<2*(8*(∑z∈D,p z)+1))).mp hn
    nlinarith [(rankMeshWidth 0 T n).2]
  · intro n
    apply cylinderGridHit_measurable
    intro i
    exact envCylinderEvent_measurable D A (actualPalmCylinderSetMeasurable ⟨V,hA⟩) _
#print axioms eventualGridHit_eq
#print axioms eventualGridHit_measure_bound
#print axioms localCylinderGridBound_limit
#print axioms envCylinderEventualGridHit_mass
end
end ASEP1D
