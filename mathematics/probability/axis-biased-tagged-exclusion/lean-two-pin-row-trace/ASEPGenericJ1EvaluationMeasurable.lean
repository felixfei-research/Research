import ASEPGenericJ1ContinuousLimit
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
def asepJ1OpenValueHit (k:Fin 2)(a b c:ℝ):Set ASEPJ1Path:={x|∃t:ASEPBrownianInterval,a<(t:ℝ)∧(t:ℝ)<b∧c<x.eval k t}
theorem asepJ1OpenValueHitOpen (k:Fin 2)(a b c:ℝ):IsOpen (asepJ1OpenValueHit k a b c):=by
  apply Metric.isOpen_iff.mpr
  intro x hx
  obtain ⟨t,ht1,ht2,ht3⟩:=hx
  let e:=min 1 (min ((t:ℝ)-a) (min (b-(t:ℝ)) (x.eval k t-c)))
  have he:0<e:=lt_min (by norm_num) (lt_min (sub_pos.mpr ht1) (lt_min (sub_pos.mpr ht2) (sub_pos.mpr ht3)))
  refine ⟨e,he,?_⟩
  intro y hy
  have h:dist x y<e:=by rw [dist_comm];exact hy
  obtain ⟨l,hl,hp⟩:=asepJ1DistSmallTimeChange x y e he (min_le_left _ _) h
  have h1:e≤(t:ℝ)-a:=(min_le_right _ _).trans (min_le_left _ _)
  have h2:e≤b-(t:ℝ):=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h3:e≤x.eval k t-c:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hh:=abs_lt.mp (hl t)
  have hh':=abs_lt.mp (hp k t)
  exact ⟨l t,by linarith,by linarith,by linarith⟩
theorem asepJ1TopEvalContinuous (k:Fin 2):Continuous (fun x:ASEPJ1Path=>x.eval k (⊤:ASEPBrownianInterval)):=by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.continuousAt_iff.mpr
  intro e he
  let d:=min 1 e
  have hd:0<d:=lt_min (by norm_num) he
  refine ⟨d,hd,?_⟩
  intro y hy
  have H:dist y x<d:=hy
  obtain ⟨l,hl,hp⟩:=asepJ1DistSmallTimeChange y x d hd (min_le_left _ _) H
  have h:=hp k (⊤:ASEPBrownianInterval)
  rw [OrderIso.map_top] at h
  exact (show dist (y.eval k ⊤) (x.eval k ⊤)<d by rw [Real.dist_eq];exact h).trans_le (min_le_right _ _)
theorem asepJ1EvalSuperlevel (x:ASEPJ1CadlagPath)(k:Fin 2)(t:ASEPBrownianInterval)(ht:(t:ℝ)<1)(a:ℝ):
    a<x.val.eval k t↔∃b:ℚ,a<(b:ℝ)∧∀n:ℕ,x.val∈asepJ1OpenValueHit k (t:ℝ) ((t:ℝ)+1/((n:ℝ)+1)) (b:ℝ):=by
  constructor
  · intro h
    obtain ⟨b,hb,hb'⟩:=exists_rat_btwn h
    refine ⟨b,hb,?_⟩
    intro n
    obtain ⟨d,hd,H⟩:=Metric.continuousWithinAt_iff.mp (x.property.1 k t) (x.val.eval k t-(b:ℝ)) (sub_pos.mpr hb')
    let e:=min d (min (1-(t:ℝ)) (1/((n:ℝ)+1)))/2
    have he:0<e:=div_pos (lt_min hd (lt_min (sub_pos.mpr ht) (by positivity))) (by norm_num)
    have he1:e<d:=lt_of_le_of_lt (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)) (by linarith)
    have he2:e<1-(t:ℝ):=lt_of_le_of_lt (div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)) (by linarith)
    have he3:e<1/((n:ℝ)+1):=lt_of_le_of_lt (div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)) (by
      have hn : 0 < (1:ℝ) / ((n:ℝ)+1) := by positivity
      linarith)
    let u:ASEPBrownianInterval:=⟨(t:ℝ)+e,⟨by linarith [t.property.1],by linarith⟩⟩
    have hu:u∈Set.Ici t:=by change (t:ℝ)≤(t:ℝ)+e;linarith
    have hud:dist u t<d:=by rw [Subtype.dist_eq,Real.dist_eq];change |(t:ℝ)+e-(t:ℝ)|<d;rw [add_sub_cancel_left,abs_of_pos he];exact he1
    have hv:=H hu hud
    rw [Real.dist_eq] at hv
    exact ⟨u,by change (t:ℝ)<(t:ℝ)+e;linarith,by change (t:ℝ)+e<(t:ℝ)+1/((n:ℝ)+1);linarith,by linarith [(abs_lt.mp hv).1]⟩
  · rintro ⟨b,hb,H⟩
    by_contra! h
    obtain ⟨d,hd,Hy⟩:=Metric.continuousWithinAt_iff.mp (x.property.1 k t) ((b:ℝ)-a) (sub_pos.mpr hb)
    obtain ⟨n,hn⟩:=exists_nat_one_div_lt hd
    obtain ⟨u,hu1,hu2,hu3⟩:=H n
    have hu:u∈Set.Ici t:=hu1.le
    have hud:dist u t<d:=by rw [Subtype.dist_eq,Real.dist_eq,abs_of_pos (sub_pos.mpr hu1)];linarith
    have hv:=Hy hu hud
    rw [Real.dist_eq] at hv
    linarith [(abs_lt.mp hv).2]
theorem asepJ1CadlagEvalMeasurable (k:Fin 2)(t:ASEPBrownianInterval):Measurable (fun x:ASEPJ1CadlagPath=>x.val.eval k t):=by
  by_cases ht:(t:ℝ)=1
  · have htop:t=(⊤:ASEPBrownianInterval):=Subtype.ext ht
    rw [htop]
    exact (asepJ1TopEvalContinuous k).measurable.comp measurable_subtype_coe
  · have ht':(t:ℝ)<1:=lt_of_le_of_ne t.property.2 ht
    apply measurable_of_Ioi
    intro a
    let E:ℚ→Set ASEPJ1CadlagPath:=fun b=>⋂n:ℕ,Subtype.val ⁻¹' asepJ1OpenValueHit k (t:ℝ) ((t:ℝ)+1/((n:ℝ)+1)) (b:ℝ)
    have hE:∀b,MeasurableSet (E b):=fun b=>MeasurableSet.iInter fun n=>(asepJ1OpenValueHitOpen k _ _ _).measurableSet.preimage measurable_subtype_coe
    have he:(fun x:ASEPJ1CadlagPath=>x.val.eval k t) ⁻¹' Set.Ioi a=⋃b:{b:ℚ//a<(b:ℝ)},E b.val:=by
      ext x
      change a<x.val.eval k t↔_
      rw [asepJ1EvalSuperlevel x k t ht' a]
      simp [E,Set.mem_iUnion,Set.mem_iInter,Subtype.exists]
    rw [he]
    exact MeasurableSet.iUnion fun b=>hE b.val
#print axioms asepJ1EvalSuperlevel
#print axioms asepJ1CadlagEvalMeasurable
#print axioms asepJ1OpenValueHitOpen
#print axioms asepJ1TopEvalContinuous
end
end ASEPTwoPin
