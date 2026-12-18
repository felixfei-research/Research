import BBMAngularCapPath

open scoped ENNReal NNReal
open Set Filter Topology MeasureTheory
noncomputable section
namespace BBMAngular
set_option maxHeartbeats 1000000

def cap {X : Type*} [MetricSpace X] (z : X) (t : ℝ) : Set X :=
  Metric.ball z (Real.sqrt (1/t))

def childMass {X Ξ : Type*} [MetricSpace X] [MeasurableSpace X] (σ : Measure X)
    (child : Ξ→X→ℝ≥0) (z : X) (t : ℝ) (ξ : Ξ) : ℝ≥0∞ :=
  ∫⁻ x in cap z t,(child ξ x:ℝ≥0∞) ∂σ

theorem cap_parameters_measurable {X Ξ : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [MeasurableSpace Ξ] (σ : Measure X) [IsFiniteMeasure σ]
    (child : Ξ→X→ℝ≥0) (hChild : Measurable (Function.uncurry child)) :
    Measurable (fun v : (X×ℝ)×Ξ => childMass σ child v.1.1 v.1.2 v.2) := by
  have hA : MeasurableSet {w : ((X×ℝ)×Ξ)×X | w.2∈cap w.1.1.1 w.1.1.2} := by
    change MeasurableSet {w : ((X×ℝ)×Ξ)×X | dist w.2 w.1.1.1 < Real.sqrt (1/w.1.1.2)}
    apply measurableSet_lt
    · exact (measurable_snd.dist (measurable_fst.fst.fst))
    · exact Real.continuous_sqrt.measurable.comp ((measurable_const.div measurable_fst.fst.snd))
  have hZ : Measurable (fun w : ((X×ℝ)×Ξ)×X=>(child w.1.2 w.2:ℝ≥0∞)) :=
    (hChild.comp (measurable_fst.snd.prodMk measurable_snd)).coe_nnreal_ennreal
  have hh := (hZ.indicator hA).lintegral_prod_right' (ν:=σ)
  convert hh using 1
  ext v
  unfold childMass
  rw [←lintegral_indicator (show MeasurableSet (cap v.1.1 v.1.2) from Metric.isOpen_ball.measurableSet)]
  apply lintegral_congr
  intro x
  by_cases hx : x∈cap v.1.1 v.1.2
  · have hh : (v,x)∈{w : ((X×ℝ)×Ξ)×X | w.2∈cap w.1.1.1 w.1.1.2} := hx
    rw [indicator_of_mem hx,indicator_of_mem hh]
  · have hh : (v,x)∉{w : ((X×ℝ)×Ξ)×X | w.2∈cap w.1.1.1 w.1.1.2} := hx
    rw [indicator_of_notMem hx,indicator_of_notMem hh]

theorem cap_volume_measurable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (σ : Measure X) [IsFiniteMeasure σ] :
    Measurable (fun v : X×ℝ=>σ (cap v.1 v.2)) := by
  have hA : MeasurableSet {w : (X×ℝ)×X | w.2∈cap w.1.1 w.1.2} := by
    change MeasurableSet {w : (X×ℝ)×X | dist w.2 w.1.1 < Real.sqrt (1/w.1.2)}
    apply measurableSet_lt
    · exact measurable_snd.dist measurable_fst.fst
    · exact Real.continuous_sqrt.measurable.comp ((measurable_const.div measurable_fst.snd))
  exact measurable_measure_prodMk_left hA

theorem selected_actual_cap_success {Ω H Ξ X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace H] [MeasurableSpace Ξ]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ξ) [IsProbabilityMeasure Q]
    (σ : Measure X) [IsFiniteMeasure σ] (child : Ξ→X→ℝ≥0)
    (hChild : Measurable (Function.uncurry child))
    (mark : Ω→H×Ξ) (hMark : Measurable mark)
    (τ : H→ℝ) (hτ : Measurable τ) (center : H→X) (hCenter : Measurable center)
    (joint : Measure.map mark P = (Measure.map (Prod.fst ∘ mark) P).prod Q)
    (T c : ℝ) (ε : ℝ≥0∞) (hTime : ∀ᵐ ω ∂P,T≤τ (mark ω).1)
    (uniform : ∀ z t, T≤t → 1-ε ≤ Q {ξ |
      ENNReal.ofReal c*σ (cap z t)≤childMass σ child z t ξ}) :
    1-ε ≤ P {ω | ENNReal.ofReal c*σ (cap (center (mark ω).1) (τ (mark ω).1)) ≤
      childMass σ child (center (mark ω).1) (τ (mark ω).1) (mark ω).2} := by
  let A : Set (H×Ξ) := {v | ENNReal.ofReal c*σ (cap (center v.1) (τ v.1))≤
      childMass σ child (center v.1) (τ v.1) v.2}
  let f : H×Ξ → X×ℝ := fun v => (center v.1,τ v.1)
  have hf : Measurable f := (hCenter.comp measurable_fst).prodMk (hτ.comp measurable_fst)
  let g : H×Ξ → (X×ℝ)×Ξ := fun v => (f v,v.2)
  have hg : Measurable g := hf.prodMk measurable_snd
  have hLeft : Measurable (fun v : H×Ξ => ENNReal.ofReal c * σ (cap (center v.1) (τ v.1))) :=
    measurable_const.mul ((cap_volume_measurable σ).comp hf)
  have hRight : Measurable (fun v : H×Ξ => childMass σ child (center v.1) (τ v.1) v.2) := by
    change Measurable ((fun v : (X×ℝ)×Ξ => childMass σ child v.1.1 v.1.2 v.2) ∘ g)
    exact (cap_parameters_measurable σ child hChild).comp hg
  have hA : MeasurableSet A := measurableSet_le hLeft hRight
  let R := Measure.map (Prod.fst ∘ mark) P
  letI : IsProbabilityMeasure R := Measure.isProbabilityMeasure_map (measurable_fst.comp hMark).aemeasurable
  have hTime' : ∀ᵐ h ∂R,T≤τ h :=
    (ae_map_iff (measurable_fst.comp hMark).aemeasurable (measurableSet_le measurable_const hτ)).mpr hTime
  change 1-ε ≤ P (mark ⁻¹' A)
  rw [←Measure.map_apply hMark hA,joint,Measure.prod_apply hA]
  have hh : (∫⁻ _ : H,1-ε ∂R)≤∫⁻ h,Q (Prod.mk h ⁻¹' A) ∂R := by
    apply lintegral_mono_ae
    filter_upwards [hTime'] with h hh
    exact uniform (center h) (τ h) hh
  simpa only [lintegral_const,measure_univ,mul_one] using hh

#print axioms selected_actual_cap_success
end BBMAngular
