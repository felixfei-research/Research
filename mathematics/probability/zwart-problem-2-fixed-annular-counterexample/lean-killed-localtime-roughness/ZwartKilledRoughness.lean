import ZwartDyadicScale
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace ZwartRough

def spatialIncrement (L : ℝ→ℝ) (x h : ℝ) := L (x+h)-L x

theorem shifted_law_prob {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    (μ : Measure P) (ν : Measure Q) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (U : P→ℝ) (V : Q→ℝ) (hu : Measurable U) (hv : Measurable V)
    {A δ b : ℝ} (hb : 0<b) (hAb : b≤A) (hδ : |δ|≤b)
    (hK : KilledIncrementMoments (ν.map V) A δ b) :
    ENNReal.ofReal (1/6144:ℝ)≤
      (μ.prod ν) {z | Real.sqrt (A*b)/2 < |V z.2+U z.1| } := by
  letI := Measure.isProbabilityMeasure_map (μ:=ν) hv.aemeasurable
  let E := {z : P×Q | Real.sqrt (A*b)/2 < |V z.2+U z.1| }
  have hm : MeasurableSet E := measurableSet_lt measurable_const
    (continuous_abs.measurable.comp ((hv.comp measurable_snd).add (hu.comp measurable_fst)))
  change _ ≤ (μ.prod ν) E
  rw [Measure.prod_apply hm]
  calc
    _ = ∫⁻ _ : P,ENNReal.ofReal (1/6144:ℝ) ∂μ := by simp
    _ ≤ _ := lintegral_mono (fun u => by
      have h := killed_increment_uniform_shift hb hAb hδ hK (U u)
      have hm' : MeasurableSet {x : ℝ | Real.sqrt (A*b)/2 < |x+U u| } :=
        measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_id.add measurable_const))
      have e := (ENNReal.ofReal_le_iff_le_toReal
        (measure_ne_top (ν.map V) {x | Real.sqrt (A*b)/2 < |x+U u| })).2 h
      rwa [Measure.map_apply hv hm'] at e)

/-- The positive-probability spatial roughness event in the window-statistic argument.
The independent post-hit profile is sampled from the killed-law space. Its finite
moment data is the cited marked-potential/Kac identity, not a roughness assumption. -/
theorem killed_stable_localtime_no_right_holder {P Q : Type*}
    [MeasurableSpace P] [MeasurableSpace Q]
    (μ : Measure P) (ν : Measure Q) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (pre : P→ℝ→ℝ) (post : Q→ℝ→ℝ)
    (hp : ∀ y,Measurable (fun ω=>pre ω y)) (hq : ∀ y,Measurable (fun ω=>post ω y))
    (W : ℝ→ℝ) {x α β k L : ℝ} (hA : 0<W x) (hα0 : 1<α) (hα1 : α<2)
    (hβ : (α-1)/2<β) (hk : 0<k) (hL : 0≤L)
    (hAsym : Tendsto (fun h=>W h/h^(α-1)) (𝓝[>] 0) (𝓝 k))
    (hLip : ∀ᶠ h : ℝ in 𝓝[>] 0, |W (x+h)-W x|≤L*h)
    (hKac : ∀ n, KilledIncrementMoments
      (ν.map (fun ω=>spatialIncrement (post ω) x (dyadic n)))
      (W x) (W (x+dyadic n)-W x) (W (dyadic n))) :
    ∃ S : Set (P×Q), MeasurableSet S ∧ ENNReal.ofReal (1/6144:ℝ)≤(μ.prod ν) S ∧
      ∀ z∈S, ¬rightPointHolder (fun y=>pre z.1 y+post z.2 y) x β := by
  obtain ⟨a,ha,hscale⟩ := physical_dyadic_scale W hA (by linarith : 0<α-1)
    (by linarith : α-1<1) hk hL hAsym hLip
  let E := fun n => {z : P×Q | a*(dyadic n)^((α-1)/2) <
    |spatialIncrement (post z.2) x (dyadic n)+spatialIncrement (pre z.1) x (dyadic n)| }
  have hmU (n) : Measurable (fun ω=>spatialIncrement (pre ω) x (dyadic n)) :=
    (hp _).sub (hp _)
  have hmV (n) : Measurable (fun ω=>spatialIncrement (post ω) x (dyadic n)) :=
    (hq _).sub (hq _)
  have hm (n) : MeasurableSet (E n) := measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (((hmV n).comp measurable_snd).add ((hmU n).comp measurable_fst)))
  have hE : ∀ᶠ n in atTop, ENNReal.ofReal (1/6144:ℝ)≤(μ.prod ν) (E n) := by
    filter_upwards [hscale] with n ⟨hn0,hn1,hn2,hn3⟩
    have hh := shifted_law_prob μ ν (fun ω=>spatialIncrement (pre ω) x (dyadic n))
      (fun ω=>spatialIncrement (post ω) x (dyadic n)) (hmU n) (hmV n)
      hn0 hn1 hn2 (hKac n)
    exact hh.trans (measure_mono (fun z hz => hn3.trans_lt hz))
  let S := {z : P×Q | ∀ N : ℕ,∃ n≥N,z∈E n}
  have eS : S=(⋂ N : ℕ, ⋃ n : ℕ, ⋃ _ : n≥N,E n) := by
    ext z
    simp [S]
  refine ⟨S,?_,often_event_mass (μ.prod ν) E hm hE,?_⟩
  · rw [eS]
    exact MeasurableSet.iInter (fun N => MeasurableSet.iUnion
      (fun n => MeasurableSet.iUnion (fun _ : n≥N => hm n)))
  · intro z hz
    apply no_holder_from_dyadic hβ ha
    intro N
    obtain ⟨n,hn,he⟩ := hz N
    refine ⟨n,hn,?_⟩
    have e : pre z.1 (x+dyadic n) + post z.2 (x+dyadic n) - (pre z.1 x + post z.2 x) =
        spatialIncrement (post z.2) x (dyadic n)+spatialIncrement (pre z.1) x (dyadic n) := by
      unfold spatialIncrement
      ring
    rw [e]
    exact he

end ZwartRough
