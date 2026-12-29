import ASEPActualPalmRationalOneSidedLimits
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def actualPalmRightTrue (t:ℝ) (x:Site) (a:ActualPalmRealTimePath):Prop:=
  ∃u:ℚ,t<(u:ℝ)∧∀q:ℚ,t<(q:ℝ)→(q:ℝ)<(u:ℝ)→a ((q:ℝ),x)=true

def actualPalmRightValue (a:ActualPalmRealTimePath) (t:ℝ) (x:Site):Bool:=
  if actualPalmRightTrue t x a then true else false

theorem actualPalmRightTrueMeasurable (t:ℝ) (x:Site):MeasurableSet {a|actualPalmRightTrue t x a}:=by
  let A:=fun u:ℚ=>if t<(u:ℝ) then (⋂q:ℚ,if t<(q:ℝ)∧(q:ℝ)<(u:ℝ) then {a:ActualPalmRealTimePath|a ((q:ℝ),x)=true} else univ) else ∅
  have hA:∀u,MeasurableSet (A u):=by
    intro u
    unfold A
    split_ifs
    · apply MeasurableSet.iInter
      intro q
      split_ifs
      · have hm:Measurable (fun a:ActualPalmRealTimePath=>a ((q:ℝ),x)):=measurable_pi_apply _
        exact hm (measurableSet_singleton true)
      · exact MeasurableSet.univ
    · exact MeasurableSet.empty
  have he:{a|actualPalmRightTrue t x a}=⋃u,A u:=by
    ext a
    unfold actualPalmRightTrue
    rw [mem_iUnion]
    constructor
    · rintro ⟨u,hu,h⟩
      refine ⟨u,?_⟩
      unfold A;rw [if_pos hu,mem_iInter]
      intro q
      split_ifs with hq
      · exact h q hq.1 hq.2
      · exact mem_univ _
    · rintro ⟨u,hu⟩
      unfold A at hu
      split_ifs at hu with h
      · refine ⟨u,h,?_⟩
        intro q hq hqu
        have H:=mem_iInter.mp hu q
        rw [if_pos ⟨hq,hqu⟩] at H
        exact H
      · exact False.elim hu
  rw [he];exact MeasurableSet.iUnion hA

theorem actualPalmRightValueMeasurable (t:ℝ) (x:Site):Measurable (fun a=>actualPalmRightValue a t x):=
  Measurable.ite (actualPalmRightTrueMeasurable t x) measurable_const measurable_const

theorem actualPalmRightValueExact (a:ActualPalmRealTimePath) (t u:ℝ) (x:Site) (b:Bool) (htu:t<u)
    (h:∀q:ℚ,t<(q:ℝ)→(q:ℝ)<u→a ((q:ℝ),x)=b):
    actualPalmRightValue a t x=b:=by
  cases b with
  | false=>
    have hn:¬actualPalmRightTrue t x a:=by
      rintro ⟨r,hr,hR⟩
      obtain ⟨q,hqt,hqu⟩:=exists_rat_btwn (lt_min htu hr)
      have h0:=h q hqt (lt_of_lt_of_le hqu (min_le_left _ _))
      have h1:=hR q hqt (lt_of_lt_of_le hqu (min_le_right _ _))
      rw [h0] at h1
      exact Bool.false_ne_true h1
    simp [actualPalmRightValue,hn]
  | true=>
    obtain ⟨r,hr,hru⟩:=exists_rat_btwn htu
    have he:actualPalmRightTrue t x a:=⟨r,hr,fun q hqt hqr=>h q hqt (hqr.trans hru)⟩
    simp [actualPalmRightValue,he]

theorem actualPalmRightCoordinateRightLocallyConstant (a:ActualPalmRealTimePath) (x:Site) (t:ℝ)
    (hfinite:∀N:ℕ,(⨆S:Finset ℚ,actualPalmRatVariation N S x a)<⊤):
    ∃u:ℝ,t<u∧∀v:ℝ,t≤v→v<u→actualPalmRightValue a v x=actualPalmRightValue a t x:=by
  obtain ⟨u,htu,b,hb⟩:=actualPalmRationalRightEventuallyConst a x t hfinite
  refine ⟨u,htu,fun v htv hvu=>?_⟩
  rw [actualPalmRightValueExact a t u x b htu hb]
  exact actualPalmRightValueExact a v u x b hvu (fun q hvq hqu=>hb q (htv.trans_lt hvq) hqu)

def actualPalmRightPath (a:ActualPalmRealTimePath):ActualPalmRealTimePath:=fun k=>actualPalmRightValue a k.1 k.2

theorem actualPalmRightPathMeasurable:Measurable actualPalmRightPath:=
  measurable_pi_lambda _ fun k=>actualPalmRightValueMeasurable k.1 k.2

#print axioms actualPalmRightTrueMeasurable
#print axioms actualPalmRightValueMeasurable
#print axioms actualPalmRightValueExact
#print axioms actualPalmRightCoordinateRightLocallyConstant
#print axioms actualPalmRightPathMeasurable
end
end ASEPTwoPin
