import BBMAngularRotation
import BranchingAngular
import BBMAngularCrossingIntegral

open scoped ENNReal NNReal BigOperators
open Set Filter Topology MeasureTheory
noncomputable section
namespace BBMAngular
set_option maxHeartbeats 1000000

/-- Exact finite restart identity inputs at one direction. The previous
public finite split proves the selected domination, not an assumed comparison. -/
structure RestartDerivativeAt (parentValue childValue : ℝ≥0) (selectedShift : ℝ) where
  current : Finset ℕ
  selected : ℕ
  mem_current : selected∈current
  descendants : ℕ→ℕ→Finset ℕ
  shift : ℕ→ℝ
  projected : ℕ→ℕ→ℕ→ℝ
  limits : ℕ→ℝ≥0
  selected_shift : shift selected=selectedShift
  selected_limit : limits selected=childValue
  additive_zero : ∀ i∈current, Tendsto (fun n=>∑ j ∈ descendants n i, Real.exp (projected n i j)) atTop (𝓝 0)
  derivative_limit : ∀ i∈current, Tendsto (fun n=>∑ j ∈ descendants n i,
    -projected n i j*Real.exp (projected n i j)) atTop (𝓝 (limits i:ℝ))
  parent_limit : Tendsto (fun n=>∑ i ∈ current, ∑ j ∈ descendants n i,
    -(shift i+projected n i j)*Real.exp (shift i+projected n i j)) atTop (𝓝 (parentValue:ℝ))

theorem RestartDerivativeAt.dominates {parentValue childValue : ℝ≥0} {selectedShift : ℝ}
    (M : RestartDerivativeAt parentValue childValue selectedShift) :
    ENNReal.ofReal (Real.exp selectedShift) * (childValue:ℝ≥0∞)≤(parentValue:ℝ≥0∞) := by
  obtain ⟨hlim,hdom⟩ := BranchingAngular.selected_domination M.current M.descendants M.shift
    M.projected (fun i=>(M.limits i:ℝ)) M.additive_zero M.derivative_limit (fun i _=>(M.limits i).coe_nonneg)
  have hEq := tendsto_nhds_unique hlim M.parent_limit
  have h := hdom M.selected M.mem_current
  rw [hEq,M.selected_shift,M.selected_limit] at h
  convert ENNReal.ofReal_le_ofReal h using 1
  · rw [ENNReal.ofReal_mul (Real.exp_pos _).le,ENNReal.ofReal_coe_nnreal]
  · rw [ENNReal.ofReal_coe_nnreal]

/-- The cited radial crossing and strong branching property, together with
the finite restart descendant-law inputs, for one deterministic neighborhood. -/
structure SelectedCrossing {Ω H Ξ X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace H] [MeasurableSpace Ξ]
    [MetricSpace X] [MeasurableSpace X]
    (P : Measure Ω) (Q : Measure Ξ) (σ : Measure X) (child : Ξ→X→ℝ≥0)
    (parent : Ω→X→ℝ≥0) (U : Set X) (p a : ℝ) (L : ℝ→ℝ) (K T : ℝ) where
  mark : Ω→H×Ξ
  measurable_mark : Measurable mark
  time : H→ℝ
  measurable_time : Measurable time
  center : H→X
  measurable_center : Measurable center
  radius : H→ℝ
  fresh : Measure.map mark P = (Measure.map (Prod.fst ∘ mark) P).prod Q
  crosses : ∀ᵐ ω ∂P, let h := (mark ω).1
    T≤time h ∧ radialThreshold p a K L (time h)≤radius h ∧ cap (center h) (time h)⊆U
  derivatives : ∀ᵐ ω ∂P, let h := (mark ω).1
    ∀ᵐ x ∂σ.restrict (cap (center h) (time h)),
      Nonempty (RestartDerivativeAt (parent ω x) (child (mark ω).2 x)
        (radius h*Real.cos (dist x (center h))-2*time h))

theorem SelectedCrossing.dominates {Ω H Ξ X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace H] [MeasurableSpace Ξ]
    [MetricSpace X] [MeasurableSpace X]
    {P : Measure Ω} {Q : Measure Ξ} {σ : Measure X} {child : Ξ→X→ℝ≥0}
    {parent : Ω→X→ℝ≥0} {U : Set X} {p a : ℝ} {L : ℝ→ℝ} {K T : ℝ}
    (M : SelectedCrossing (H:=H) P Q σ child parent U p a L K T) :
    ∀ᵐ ω ∂P, let h := (M.mark ω).1
      ∀ᵐ x ∂σ.restrict (cap (M.center h) (M.time h)),
        ENNReal.ofReal (Real.exp (M.radius h*Real.cos (dist x (M.center h))-2*M.time h)) *
          (child (M.mark ω).2 x:ℝ≥0∞) ≤ (parent ω x:ℝ≥0∞) := by
  filter_upwards [M.derivatives] with ω hω
  filter_upwards [hω] with x hx
  obtain ⟨R⟩ := hx
  exact R.dominates

theorem divergent_critical_angular_integral {Ω H Ξ X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace H] [MeasurableSpace Ξ]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ξ) [IsProbabilityMeasure Q]
    (σ : Measure X) [IsFiniteMeasure σ]
    (child : Ξ→X→ℝ≥0) (parent : Ω→X→ℝ≥0)
    (hChild : Measurable (Function.uncurry child)) (hParent : Measurable (Function.uncurry parent))
    (z0 : X) (hLimit : ∀ᵐ ξ ∂Q,Tendsto (fun t=>childAverage σ child z0 t ξ) atTop (𝓝 (child ξ z0)))
    (hPos : ∀ᵐ ξ ∂Q,0<child ξ z0)
    (sym : ∀ z : X, ∃ (S : X→X) (R : Ξ→Ξ), S z0=z ∧ Isometry S ∧ MeasurePreserving S σ σ ∧
      MeasurePreserving R Q Q ∧ ∀ ξ x,child (R ξ) (S x)=child ξ x)
    (U : Set X) (hU : MeasurableSet U)
    (p a C Y v : ℝ) (hp : 1<p) (ha : 0<a) (hC : 0≤C) (hY : 0<Y) (hv : 0<v)
    (L L' : ℝ→ℝ) (hLm : Measurable L) (hLg : ∀ z≥1,0<L z)
    (hL : ∀ y≥Y,0<L y) (hDeriv : ∀ y≥Y,HasDerivAt L (L' y) y)
    (hCtrl : ∀ y≥Y,|L' y|≤C*L y/y) (hMono : MonotoneOn L (Ici Y))
    (vol : ∀ z t,1≤t → ENNReal.ofReal (v/t^(a*p))≤σ (cap z t))
    (cross : ∀ K T : ℝ, Nonempty (SelectedCrossing (H:=H) P Q σ child parent U p a L K T)) :
    ∀ᵐ ω ∂P,angularCost σ U p L (parent ω)=⊤ := by
  apply ae_infinite_of_late_levels P
  · have hm : Measurable (fun ωx : Ω×X => ENNReal.ofReal (orlicz p L (parent ωx.1 ωx.2:ℝ))) := by
      unfold orlicz
      have f : Measurable (fun ωx : Ω×X => (parent ωx.1 ωx.2:ℝ)) := hParent.coe_nnreal_real
      exact ((f.pow_const p).div (hLm.comp (Real.measurable_log.comp (measurable_const.add f)))).ennreal_ofReal
    exact hm.lintegral_prod_right' (ν:=σ.restrict U)
  intro N ε hε
  let η := min ε (1/2:ℝ≥0∞)
  have hη : 0<η := lt_min hε (by norm_num)
  have hη1 : η<1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨c,hc,T0,hProb⟩ := eventual_uniform_actual_cap_average Q σ child hChild z0 hLimit hPos sym η hη hη1
  obtain ⟨u,hu,_,hmon⟩ := orlicz_ratio_monotone_eventually p hp L L' C Y hC hY hL hDeriv hCtrl
  obtain ⟨B,hB,hScale⟩ := scale_orlicz_eventual p a C Y hp ha hC hY L L' hL hDeriv hCtrl hMono
  have hKlim : Tendsto (fun K : ℝ => v*((c:ℝ)*Real.exp (K-2)/2)^p/B) atTop atTop := by
    have hE := Real.tendsto_exp_atTop.comp (tendsto_atTop_add_const_right _ (-2) tendsto_id)
    have hCe : 0<(c:ℝ) := hc
    have hArg : Tendsto (fun K : ℝ=>(c:ℝ)*Real.exp (K-2)/2) atTop atTop := by
      have ht := hE.const_mul_atTop (show 0<(c:ℝ)/2 by positivity)
      refine ht.congr' (Eventually.of_forall fun x=>?_); dsimp [Function.comp_def]; ring
    have hpow := (tendsto_rpow_atTop (show 0<p by linarith)).comp hArg
    refine (hpow.const_mul_atTop (div_pos hv hB)).congr' (Eventually.of_forall fun x=>?_)
    dsimp [Function.comp_def]; ring
  obtain ⟨K,hK⟩ := (hKlim.eventually (eventually_ge_atTop (N:ℝ))).exists
  let k := (c:ℝ)*Real.exp (K-2)/2
  have hk : 0<k := by dsimp [k]; exact div_pos (mul_pos (show 0<(c:ℝ) from hc) (Real.exp_pos _)) (by norm_num)
  obtain ⟨T1,hT1⟩ := eventually_atTop.mp (hScale k hk u)
  obtain ⟨T2,hT2⟩ := eventually_atTop.mp (radial_cap_multiplier p a C Y hp ha hC hY L L' hL hDeriv hCtrl K)
  let T := max (max T0 T1) (max (Real.exp 1) T2)
  obtain ⟨M⟩ := cross K T
  let good : Set Ω := {ω | let h := (M.mark ω).1
    (c:ℝ≥0∞)*σ (cap (M.center h) (M.time h)) ≤
      childMass σ child (M.center h) (M.time h) (M.mark ω).2}
  have hGood : 1-η≤P good := by
    simpa only [good,ENNReal.ofReal_coe_nnreal] using selected_actual_cap_success P Q σ child hChild
      M.mark M.measurable_mark M.time M.measurable_time M.center M.measurable_center M.fresh
      T0 (c:ℝ) η (M.crosses.mono fun ω hω=>
        (le_max_left _ _).trans ((le_max_left _ _).trans hω.1)) (by simpa only [ENNReal.ofReal_coe_nnreal] using hProb)
  have hIncl : ∀ᵐ ω ∂P, ω∈good → (N:ℝ≥0∞)≤angularCost σ U p L (parent ω) := by
    filter_upwards [M.crosses,M.dominates] with ω hCω hDom hGoodω
    let h := (M.mark ω).1
    let t := M.time h
    let z := M.center h
    let A := cap z t
    let m := k*t^a*(L (Real.log t))^(1/p)
    let w := Real.exp (K-2)*t^a*(L (Real.log t))^(1/p)
    have ht : T≤t := hCω.1
    have htE : Real.exp 1≤t := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
    have ht1 : 1≤t := (Real.one_lt_exp_iff.mpr (by norm_num : (0:ℝ)<1)).le.trans htE
    have ht0 : 0<t := zero_lt_one.trans_le ht1
    have hT1' : T1≤t := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
    have hT2' : T2≤t := (le_max_right _ _).trans ((le_max_right _ _).trans ht)
    have hLt : 0<L (Real.log t) := by
      have hh := Real.log_le_log (Real.exp_pos 1) htE
      rw [Real.log_exp] at hh
      exact hLg _ hh
    have hW : 0≤w := by dsimp [w]; positivity
    have hD : ∀ᵐ x ∂σ.restrict A, ENNReal.ofReal w*(child (M.mark ω).2 x:ℝ≥0∞)≤(parent ω x:ℝ≥0∞) := by
      filter_upwards [hDom,ae_restrict_mem (Metric.isOpen_ball.measurableSet : MeasurableSet A)] with x hx hA
      have hA' : dist x z<Real.sqrt (1/t) := hA
      have hl := hT2 t hT2' (M.radius h) (dist x z) hCω.2.1 dist_nonneg hA'
      exact (mul_le_mul_right' (ENNReal.ofReal_le_ofReal hl) _).trans hx
    have hZ : Measurable (parent ω) := hParent.comp (measurable_const.prodMk measurable_id)
    have hq : AEMeasurable (fun x=>(child (M.mark ω).2 x:ℝ≥0∞)) (σ.restrict A) :=
      ((hChild.comp (measurable_const.prodMk measurable_id)).coe_nnreal_ennreal).aemeasurable
    have hMean : ENNReal.ofReal (2*m)*σ A ≤ ∫⁻ x in A,(parent ω x:ℝ≥0∞) ∂σ := by
      have h := lintegral_mono_ae hD
      rw [lintegral_const_mul'' _ hq] at h
      have hx : ENNReal.ofReal (2*m)=ENNReal.ofReal w*(c:ℝ≥0∞) := by
        rw [←ENNReal.ofReal_coe_nnreal,←ENNReal.ofReal_mul hW]
        congr 1
        dsimp [m,w,k]
        ring
      rw [hx,mul_assoc]
      exact (mul_le_mul_left' hGoodω _).trans h
    have hK' : (N:ℝ≥0∞)≤ENNReal.ofReal (v*k^p/B) := by
      rw [←ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hK
    exact hK'.trans (critical_cap_path_lower σ U A hCω.2.2 (parent ω) hZ p a L hLg u m k t v B
      hu (hT1 t hT1').1 hk ht0 hv hB hmon hMean (vol z t ht1) (hT1 t hT1').2)
  exact (tsub_le_tsub_left (min_le_left _ _) _).trans
    (hGood.trans (measure_mono_ae hIncl))

theorem bbm_divergent_critical_test_all_open {Ω H Ξ X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace H] [MeasurableSpace Ξ]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ξ) [IsProbabilityMeasure Q]
    (σ : Measure X) [IsFiniteMeasure σ]
    (child : Ξ→X→ℝ≥0) (parent : Ω→X→ℝ≥0)
    (hChild : Measurable (Function.uncurry child)) (hParent : Measurable (Function.uncurry parent))
    (hσ0 : σ≠0)
    (hDifferentiation : ∀ᵐ z0 ∂σ, ∀ᵐ ξ ∂Q,
      Tendsto (fun t=>childAverage σ child z0 t ξ) atTop (𝓝 (child ξ z0)) ∧ 0<child ξ z0)
    (sym : ∀ z0 z : X, ∃ (S : X→X) (R : Ξ→Ξ), S z0=z ∧ Isometry S ∧ MeasurePreserving S σ σ ∧
      MeasurePreserving R Q Q ∧ ∀ ξ x,child (R ξ) (S x)=child ξ x)
    (d : ℕ) (hd : 3≤d)
    (C Y v : ℝ) (hC : 0≤C) (hY : 0<Y) (hv : 0<v)
    (L L' : ℝ→ℝ) (hLm : Measurable L) (hLg : ∀ z≥1,0<L z)
    (hL : ∀ y≥Y,0<L y) (hDeriv : ∀ y≥Y,HasDerivAt L (L' y) y)
    (hCtrl : ∀ y≥Y,|L' y|≤C*L y/y) (hMono : MonotoneOn L (Ici Y))
    (vol : ∀ z t,1≤t → ENNReal.ofReal (v/t^(((d:ℝ)-1)/2))≤σ (cap z t))
    (divergence : criticalTest (((d:ℝ)-1)/((d:ℝ)-2)) L=⊤)
    (cross : radialCrossingTest (((d:ℝ)-1)/((d:ℝ)-2)) L=⊤ →
      ∀ U : Set X, IsOpen U → U.Nonempty → ∀ K T : ℝ,
      Nonempty (SelectedCrossing (H:=H) P Q σ child parent U (((d:ℝ)-1)/((d:ℝ)-2)) (((d:ℝ)-2)/2) L K T)) :
    ∀ᵐ ω ∂P,∀ U : Set X, IsOpen U → U.Nonempty →
      angularCost σ U (((d:ℝ)-1)/((d:ℝ)-2)) L (parent ω)=⊤ := by
  haveI : NeBot (ae σ) := ae_neBot.2 hσ0
  obtain ⟨z0,hz0⟩ := hDifferentiation.exists
  have hLimit := hz0.mono fun ξ hξ=>hξ.1
  have hPos := hz0.mono fun ξ hξ=>hξ.2
  let p := ((d:ℝ)-1)/((d:ℝ)-2)
  let a := ((d:ℝ)-2)/2
  have hD : 3≤(d:ℝ) := by exact_mod_cast hd
  have hD2 : 0<(d:ℝ)-2 := by linarith
  have hp : 1<p := (lt_div_iff₀ hD2).2 (by linarith)
  have ha : 0<a := by dsimp [a]; positivity
  have he : a*p=((d:ℝ)-1)/2 := by
    dsimp [a,p]
    field_simp [hD2.ne']
    <;> ring
  haveI : Countable (TopologicalSpace.countableBasis X) :=
    (TopologicalSpace.countable_countableBasis X).to_subtype
  have hb (V : TopologicalSpace.countableBasis X) :
      ∀ᵐ ω ∂P, angularCost σ (V:Set X) p L (parent ω)=⊤ := by
    have hV := TopologicalSpace.isOpen_of_mem_countableBasis V.property
    exact divergent_critical_angular_integral P Q σ child parent hChild hParent z0 hLimit hPos (sym z0)
      V hV.measurableSet p a C Y v hp ha hC hY hv L L' hLm hLg hL hDeriv hCtrl hMono
      (by simpa only [he] using vol)
      (cross ((critical_test_log_change p L hLg).symm.trans divergence) V hV (TopologicalSpace.nonempty_of_mem_countableBasis V.property))
  filter_upwards [ae_all_iff.mpr hb] with ω hω
  intro U hU hUne
  obtain ⟨x,hx⟩ := hUne
  obtain ⟨V,hV,hxV,hVU⟩ := (TopologicalSpace.isBasis_countableBasis X).exists_subset_of_mem_open hx hU
  apply top_unique
  rw [←hω ⟨V,hV⟩]
  exact lintegral_mono' (Measure.restrict_mono hVU le_rfl) le_rfl

#print axioms RestartDerivativeAt.dominates
#print axioms SelectedCrossing.dominates
#print axioms divergent_critical_angular_integral
#print axioms bbm_divergent_critical_test_all_open
end BBMAngular
