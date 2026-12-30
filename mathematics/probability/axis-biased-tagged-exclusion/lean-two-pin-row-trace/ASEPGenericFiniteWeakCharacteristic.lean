import ASEPGenericTorusEncode
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory
namespace ASEPTwoPin
noncomputable section
local instance : MeasurableSpace Circle := borel Circle
local instance : BorelSpace Circle := ⟨rfl⟩
set_option maxHeartbeats 5000000
theorem asepGenericFiniteTorusTransfer {I α:Type*} [Fintype I] (l:Filter α) (μ:α→Measure (I→ℝ)) (ν:Measure (I→ℝ))
    [∀n,IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν]
    (h:∀k:I→ℝ,Tendsto (fun n=>∫x,asepCharacteristicPhase (∑i:I,k i*x i) ∂μ n) l (𝓝 (∫x,asepCharacteristicPhase (∑i:I,k i*x i) ∂ν)))
    (r:ℝ) (f:C(I→Circle,ℂ)):
    Tendsto (fun n=>∫x,f (asepTorusEncode r x) ∂μ n) l (𝓝 (∫x,f (asepTorusEncode r x) ∂ν)):=by
  let E:C(I→ℝ,I→Circle):=asepTorusEncode r
  let μ':=fun n=>Measure.map E (μ n)
  let ν':=Measure.map E ν
  haveI (n:α):IsProbabilityMeasure (μ' n):=⟨by rw [Measure.map_apply E.continuous.measurable MeasurableSet.univ,preimage_univ,measure_univ]⟩
  haveI:IsProbabilityMeasure ν':=⟨by rw [Measure.map_apply E.continuous.measurable MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have H(ξ:Measure (I→ℝ))(g:C(I→Circle,ℂ)):(∫x,g x ∂Measure.map E ξ)=(∫x,g (E x) ∂ξ):=
    integral_map E.continuous.measurable.aemeasurable g.continuous.measurable.aestronglyMeasurable
  have h'(k:I→ℤ):Tendsto (fun n=>∫x,asepTorusCharacter k x ∂μ' n) l (𝓝 (∫x,asepTorusCharacter k x ∂ν')):=by
    simp only [μ',ν',H,E,asepTorusEncodeCharacter]
    exact h (fun i=>r*(k i:ℝ))
  have HH:=asepGenericTorusWeak l μ' ν' h' f
  simpa only [μ',ν',H] using HH
theorem asepGenericFiniteWeakCharacteristic {I α:Type*} [Fintype I] (l:Filter α) (μ:α→Measure (I→ℝ)) (ν:Measure (I→ℝ))
    [∀n,IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν]
    (h:∀k:I→ℝ,Tendsto (fun n=>∫x,asepCharacteristicPhase (∑i:I,k i*x i) ∂μ n) l (𝓝 (∫x,asepCharacteristicPhase (∑i:I,k i*x i) ∂ν)))
    (ht:∀δ:ℝ,0<δ→∃R:ℝ,0<R∧(∀ᶠn in l,(μ n).real {x|∃i:I,R < |x i|}<δ)∧ν.real {x|∃i:I,R < |x i|}<δ)
    (f:C(I→ℝ,ℂ)) (B:ℝ) (hB:0≤B) (hf:∀x,‖f x‖≤B):
    Tendsto (fun n=>∫x,f x ∂μ n) l (𝓝 (∫x,f x ∂ν)):=by
  apply Metric.tendsto_nhds.2
  intro ε hε
  let δ:=ε/(6*(B+1))
  obtain ⟨R,hR,hμ,hν⟩:=ht δ (by unfold δ;positivity)
  let r:=Real.pi/(2*R)
  have hr:0<r:=by unfold r;exact div_pos Real.pi_pos (by positivity)
  let g:=f.comp (asepTorusDecode r)
  have Hg:=asepGenericFiniteTorusTransfer l μ ν h r g
  have hb(x:I→Circle):‖g x‖≤B:=hf _
  have hS:MeasurableSet {x:I→ℝ|∃i:I,R < |x i|}:=by
    rw [show {x:I→ℝ|∃i:I,R < |x i|}=(⋃i:I,{x:I→ℝ|R < |x i|}) by ext x;simp]
    apply MeasurableSet.iUnion
    intro i
    exact measurableSet_lt measurable_const (continuous_abs.comp (continuous_apply i)).measurable
  have hApprox(ξ:Measure (I→ℝ))[IsProbabilityMeasure ξ]:
      ‖(∫x,f x ∂ξ)-(∫x,g (asepTorusEncode r x) ∂ξ)‖≤2*B*ξ.real {x|∃i:I,R < |x i|}:=by
    have hfI:Integrable f ξ:=Integrable.of_bound f.continuous.measurable.aestronglyMeasurable B (Eventually.of_forall hf)
    have hgI:Integrable (fun x=>g (asepTorusEncode r x)) ξ:=Integrable.of_bound (g.continuous.comp (asepTorusEncode r).continuous).measurable.aestronglyMeasurable B (Eventually.of_forall fun x=>hb _)
    let S: Set (I→ℝ):={x|∃i:I,R < |x i|}
    have hBound(x:I→ℝ):‖f x-g (asepTorusEncode r x)‖≤S.indicator (fun _=>2*B) x:=by
      by_cases hx:x∈S
      · rw [Set.indicator_of_mem hx]
        exact (norm_sub_le _ _).trans (by linarith [hf x,hb (asepTorusEncode r x)])
      · rw [Set.indicator_of_notMem hx]
        have hX:∀i,|x i|≤R:=by intro i;exact le_of_not_gt fun hi=>hx ⟨i,hi⟩
        have hY:∀i,|r*x i|≤Real.pi/2:=by
          intro i
          rw [abs_mul,abs_of_nonneg hr.le]
          calc
            _≤r*R:=mul_le_mul_of_nonneg_left (hX i) hr.le
            _=_:=by unfold r;field_simp
        change ‖f x-f (asepTorusDecode r (asepTorusEncode r x))‖≤0
        rw [asepTorusDecodeEncode r hr x hY,sub_self,norm_zero]
    rw [←integral_sub hfI hgI]
    calc
      _≤∫x,S.indicator (fun _=>2*B) x ∂ξ:=norm_integral_le_of_norm_le ((integrable_const _).indicator hS) (Eventually.of_forall hBound)
      _=_:=by rw [integral_indicator hS,integral_const];simp [Measure.real,S,mul_comm,smul_eq_mul]
  filter_upwards [hμ,(Metric.tendsto_nhds.mp Hg) (ε/3) (by positivity)] with n hn hg
  rw [dist_eq_norm] at hg ⊢
  calc
    _≤‖(∫x,f x ∂μ n)-(∫x,g (asepTorusEncode r x) ∂μ n)‖+
      ‖(∫x,g (asepTorusEncode r x) ∂μ n)-(∫x,g (asepTorusEncode r x) ∂ν)‖+
      ‖(∫x,g (asepTorusEncode r x) ∂ν)-(∫x,f x ∂ν)‖:=by
        have H:(∫x,f x ∂μ n)-(∫x,f x ∂ν)=((∫x,f x ∂μ n)-(∫x,g (asepTorusEncode r x) ∂μ n))+((∫x,g (asepTorusEncode r x) ∂μ n)-(∫x,g (asepTorusEncode r x) ∂ν))+((∫x,g (asepTorusEncode r x) ∂ν)-(∫x,f x ∂ν)):=by ring
        rw [H];exact (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _<ε:=by
      have h1:=(hApprox (μ n)).trans (mul_le_mul_of_nonneg_left hn.le (by positivity:0≤2*B))
      have h2:=(hApprox ν).trans (mul_le_mul_of_nonneg_left hν.le (by positivity:0≤2*B))
      rw [norm_sub_rev] at h2
      have hδ:2*B*δ≤ε/3:=by
        unfold δ
        have he:0<6*(B+1):=by positivity
        rw [←mul_div_assoc]
        exact (div_le_iff₀ he).2 (by nlinarith)
      linarith
#print axioms asepGenericFiniteTorusTransfer
#print axioms asepGenericFiniteWeakCharacteristic
end
end ASEPTwoPin
