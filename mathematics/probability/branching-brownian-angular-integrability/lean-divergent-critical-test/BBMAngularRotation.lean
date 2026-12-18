import BBMAngularSelection
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

open scoped ENNReal NNReal
open Set Filter Topology MeasureTheory
noncomputable section
namespace BBMAngular
set_option maxHeartbeats 1000000

def childAverage {X Ξ : Type*} [MetricSpace X] [MeasurableSpace X] (σ : Measure X)
    (child : Ξ→X→ℝ≥0) (z : X) (t : ℝ) (ξ : Ξ) : ℝ≥0 :=
  (childMass σ child z t ξ / σ (cap z t)).toNNReal

theorem childAverage_measurable {X Ξ : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [MeasurableSpace Ξ] (σ : Measure X) [IsFiniteMeasure σ]
    (child : Ξ→X→ℝ≥0) (hChild : Measurable (Function.uncurry child)) (z : X) (t : ℝ) :
    Measurable (childAverage σ child z t) := by
  let g : Ξ → (X×ℝ)×Ξ := fun ξ=>((z,t),ξ)
  have hg : Measurable g := measurable_const.prodMk measurable_id
  have hmass : Measurable (fun ξ=>childMass σ child z t ξ) := by
    change Measurable ((fun v : (X×ℝ)×Ξ=>childMass σ child v.1.1 v.1.2 v.2) ∘ g)
    exact (cap_parameters_measurable σ child hChild).comp hg
  exact (hmass.div measurable_const).ennreal_toNNReal

theorem cap_mass_rotation {X Ξ : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [MeasurableSpace Ξ] (σ : Measure X) [IsFiniteMeasure σ]
    (child : Ξ→X→ℝ≥0) (hChild : Measurable (Function.uncurry child))
    (S : X→X) (hS : Isometry S) (hσ : MeasurePreserving S σ σ)
    (R : Ξ→Ξ) (hSym : ∀ ξ x,child (R ξ) (S x)=child ξ x) (z : X) (t : ℝ) (ξ : Ξ) :
    σ (cap (S z) t)=σ (cap z t) ∧
      childMass σ child (S z) t (R ξ)=childMass σ child z t ξ := by
  have hPre : S ⁻¹' cap (S z) t = cap z t := by
    ext x
    simp [cap,Metric.mem_ball,hS.dist_eq]
  have hm : MeasurableSet (cap (S z) t) := Metric.isOpen_ball.measurableSet
  constructor
  · rw [←hPre,←Measure.map_apply hσ.measurable hm,hσ.map_eq]
  · unfold childMass
    rw [←lintegral_indicator hm,←lintegral_indicator (show MeasurableSet (cap z t) from Metric.isOpen_ball.measurableSet)]
    have hf : Measurable (fun x=>(child (R ξ) x:ℝ≥0∞)) :=
      (hChild.comp (measurable_const.prodMk measurable_id)).coe_nnreal_ennreal
    have step := lintegral_map (μ:=σ) (g:=S) (hf.indicator hm) hσ.measurable
    rw [hσ.map_eq] at step
    rw [step]
    apply lintegral_congr
    intro x
    by_cases hx : x∈cap z t
    · have hx' : S x∈cap (S z) t := by simpa [cap,Metric.mem_ball,hS.dist_eq] using hx
      simp [hx,hx',hSym]
    · have hx' : S x∉cap (S z) t := by simpa [cap,Metric.mem_ball,hS.dist_eq] using hx
      simp [hx,hx']

theorem eventual_uniform_actual_cap_average {X Ξ : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [MeasurableSpace Ξ] (Q : Measure Ξ) [IsProbabilityMeasure Q] (σ : Measure X) [IsFiniteMeasure σ]
    (child : Ξ→X→ℝ≥0) (hChild : Measurable (Function.uncurry child))
    (z0 : X) (hLimit : ∀ᵐ ξ ∂Q,Tendsto (fun t=>childAverage σ child z0 t ξ) atTop (𝓝 (child ξ z0)))
    (hPos : ∀ᵐ ξ ∂Q,0<child ξ z0)
    (sym : ∀ z : X, ∃ (S : X→X) (R : Ξ→Ξ), S z0=z ∧ Isometry S ∧ MeasurePreserving S σ σ ∧
      MeasurePreserving R Q Q ∧ ∀ ξ x,child (R ξ) (S x)=child ξ x)
    (ε : ℝ≥0∞) (hε : 0<ε) (hε' : ε<1) :
    ∃ c : ℝ≥0,0<c ∧ ∃ T : ℝ,∀ z t, T≤t→
      1-ε ≤ Q {ξ | (c:ℝ≥0∞)*σ (cap z t)≤childMass σ child z t ξ} := by
  let F := fun ξ=>child ξ z0
  have hF : Measurable F := hChild.comp (measurable_id.prodMk measurable_const)
  let avg := fun t=>childAverage σ child z0 t
  have hAvg (t : ℝ) : Measurable (avg t) := childAverage_measurable σ child hChild z0 t
  have Hlim : TendstoInMeasure Q avg atTop F := by
    intro δ hδ
    apply Filter.tendsto_of_seq_tendsto
    intro u hu
    have hh : ∀ᵐ ξ ∂Q,Tendsto (fun i : ℕ=> avg (u i) ξ) atTop (𝓝 (F ξ)) := by
      filter_upwards [hLimit] with ξ hx using hx.comp hu
    exact tendstoInMeasure_of_tendsto_ae (fun n=>(hAvg (u n)).aestronglyMeasurable) hh δ hδ
  let c (n : ℕ) : ℝ≥0 := 1/(n+1)
  have hc (n : ℕ) : 0<c n := by unfold c; positivity
  have hct : Tendsto c atTop (𝓝 0) := by
    apply NNReal.tendsto_coe.mp
    simp only [c,NNReal.coe_div,NNReal.coe_one,NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_zero]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  let G (n : ℕ) : Set Ξ := {ξ | 2*c n≤F ξ}
  have hG : Monotone G := by
    intro i j hij ξ hξ
    have hh : c j≤c i := by dsimp [c]; gcongr
    exact (mul_le_mul_left' hh 2).trans hξ
  have hFull : Q (⋃ n,G n)=1 := by
    have ha : ∀ᵐ ξ ∂Q,ξ∈⋃ n,G n := by
      filter_upwards [hPos] with ξ hξ
      have htz := (hct.const_mul (2:ℝ≥0))
      have hf : ∀ᶠ i in atTop,2*c i<F ξ := htz.eventually
        (show Set.Iio (F ξ) ∈ 𝓝 (2*0) from Iio_mem_nhds (by simpa using hξ))
      obtain ⟨n,hn⟩ := hf.exists
      exact mem_iUnion.mpr ⟨n,hn.le⟩
    exact (mem_ae_iff_prob_eq_one (μ:=Q) (MeasurableSet.iUnion fun n=>
      (measurableSet_le measurable_const hF : MeasurableSet (G n)))).mp ha
  have he2 : (0:ℝ≥0∞)<ε/2 := ENNReal.div_pos hε.ne' (by norm_num)
  have htε : 1-ε/2 < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero he2.ne'
  rw [hG.measure_iUnion] at hFull
  obtain ⟨n,hn⟩ := lt_iSup_iff.mp (htε.trans_eq hFull.symm)
  have hf : Tendsto (fun t=>Q {ξ | (c n:ℝ≥0∞)≤edist (avg t ξ) (F ξ)}) atTop (𝓝 0) :=
    Hlim (c n:ℝ≥0∞) (by exact_mod_cast hc n)
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hf.eventually_lt_const he2)
  refine ⟨c n,hc n,T,?_⟩
  intro z t ht
  have h0 : 1-ε≤Q {ξ | (c n:ℝ≥0∞)*σ (cap z0 t)≤childMass σ child z0 t ξ} := by
    let A := {ξ | c n≤avg t ξ}
    have hmA : MeasurableSet A := measurableSet_le measurable_const (hAvg t)
    have hmG : MeasurableSet (G n) := measurableSet_le measurable_const hF
    have hBad : Aᶜ ⊆ (G n)ᶜ ∪ {ξ | (c n:ℝ≥0∞)≤edist (avg t ξ) (F ξ)} := by
      intro ξ hξ
      by_cases hξG : ξ∈G n
      · right
        have hg : 2*c n≤F ξ := hξG
        have ha : avg t ξ < c n := lt_of_not_ge hξ
        change (c n:ℝ≥0∞)≤edist (avg t ξ) (F ξ)
        have hg' : (2:ℝ)*(c n:ℝ)≤(F ξ:ℝ) := by exact_mod_cast hg
        have ha' : (avg t ξ:ℝ)<(c n:ℝ) := by exact_mod_cast ha
        have hc' : (0:ℝ)≤c n := NNReal.coe_nonneg _
        rw [edist_dist,NNReal.dist_eq,abs_of_nonpos (by linarith),←ENNReal.ofReal_coe_nnreal]
        apply ENNReal.ofReal_le_ofReal
        linarith
      · exact Or.inl hξG
    have hGbad : Q (G n)ᶜ≤ε/2 := by
      rw [measure_compl hmG (measure_ne_top _ _),measure_univ]
      exact tsub_le_iff_right.mpr ((show (1:ℝ≥0∞)≤1-ε/2+ε/2 from le_tsub_add).trans
        (by simpa only [add_comm] using add_le_add_right hn.le (ε/2)))
    have hAε : Q Aᶜ≤ε := by
      calc
        _ ≤ Q (G n)ᶜ+Q {ξ | (c n:ℝ≥0∞)≤edist (avg t ξ) (F ξ)} :=
          (measure_mono hBad).trans (measure_union_le _ _)
        _ ≤ ε/2+ε/2 := add_le_add hGbad (hT t ht).le
        _ = ε := ENNReal.add_halves _
    have hM : 1-ε≤Q A := by
      apply tsub_le_iff_right.mpr
      have hk := measure_add_measure_compl (μ:=Q) hmA
      rw [measure_univ] at hk
      exact hk.ge.trans (add_le_add_left hAε _)
    apply hM.trans (measure_mono fun ξ hξ=>?_)
    change (c n:ℝ≥0∞)*σ (cap z0 t)≤childMass σ child z0 t ξ
    by_cases hvol : σ (cap z0 t)=0
    · simp [hvol]
    apply (ENNReal.le_div_iff_mul_le (Or.inl hvol) (Or.inl (measure_ne_top _ _))).mp
    exact (ENNReal.coe_le_coe.mpr hξ).trans ENNReal.coe_toNNReal_le_self
  obtain ⟨S,R,hz,hS,hσ,hQ,hSym⟩ := sym z
  let A := {ξ | (c n:ℝ≥0∞)*σ (cap z t)≤childMass σ child z t ξ}
  let g : Ξ → (X×ℝ)×Ξ := fun ξ=>((z,t),ξ)
  have hg : Measurable g := measurable_const.prodMk measurable_id
  have hin : Measurable (fun ξ=>childMass σ child z t ξ) := by
    change Measurable ((fun v : (X×ℝ)×Ξ=>childMass σ child v.1.1 v.1.2 v.2) ∘ g)
    exact (cap_parameters_measurable σ child hChild).comp hg
  have hA : MeasurableSet A := measurableSet_le measurable_const hin
  have hPre : R ⁻¹' A={ξ | (c n:ℝ≥0∞)*σ (cap z0 t)≤childMass σ child z0 t ξ} := by
    ext ξ
    have hh := cap_mass_rotation σ child hChild S hS hσ R hSym z0 t ξ
    rw [hz] at hh
    change ((c n:ℝ≥0∞)*σ (cap z t)≤childMass σ child z t (R ξ)) ↔ _
    rw [hh.1,hh.2]
    rfl
  change _≤Q A
  rwa [←hQ.map_eq,Measure.map_apply hQ.measurable hA,hPre]

#print axioms eventual_uniform_actual_cap_average
end BBMAngular
