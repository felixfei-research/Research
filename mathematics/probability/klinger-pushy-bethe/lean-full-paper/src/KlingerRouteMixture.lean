import KlingerParameterizedEvents
noncomputable section
set_option maxHeartbeats 2000000
open Set MeasureTheory Classical Filter
open scoped BigOperators ENNReal NNReal Topology
namespace PushyBethe
variable {b k : ℕ} {σ : Type*} [MeasurableSpace σ]

def mixedWalkEscape (hb : 0<b) (R : σ→LocalRoute b k) (c : WalkConvention) :
    Set (σ×(SiteField×WalkerField b)) := {q | q.2∈actualEscape hb (R q.1) c}

def mixedWalkRangeSize (hb : 0<b) (R : σ→LocalRoute b k) (c : WalkConvention) (m : ℕ) :
    Set (σ×(SiteField×WalkerField b)) := {q | q.2∈actualFiniteRangeSize hb (R q.1) c m}

def mixedWalkFinite (hb : 0<b) (R : σ→LocalRoute b k) (c : WalkConvention) :
    Set (σ×(SiteField×WalkerField b)) := {q | q.2∈actualFiniteRange hb (R q.1) c}

theorem mixedWalkEscape_measurable (hb : 0<b) (R : σ→LocalRoute b k)
    (hR:∀ x A,Measurable (fun s=>(R s).terminal x A)) (c : WalkConvention) :
    MeasurableSet (mixedWalkEscape hb R c) := by
  let W (q : σ×SiteField):=actualWalkable hb (R q.1).toPolicy q.2
  let f (q : σ×(SiteField×WalkerField b)):=((q.1,q.2.1),q.2.2)
  have hf:Measurable f := (measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd
  have H:MeasurableSet (f ⁻¹' parameterEscape (b:=b) W c) := (parameterEscape_measurable (b:=b) W (actualWalkable_route_measurable hb R hR) c).preimage hf
  have he:mixedWalkEscape hb R c=f ⁻¹' parameterEscape (b:=b) W c := by ext q; rfl
  rw [he]; exact H

theorem mixedWalkRangeSize_measurable (hb : 0<b) (R : σ→LocalRoute b k)
    (hR:∀ x A,Measurable (fun s=>(R s).terminal x A)) (c : WalkConvention) (m : ℕ) :
    MeasurableSet (mixedWalkRangeSize hb R c m) := by
  let W (q : σ×SiteField):=actualWalkable hb (R q.1).toPolicy q.2
  let f (q : σ×(SiteField×WalkerField b)):=((q.1,q.2.1),q.2.2)
  have hf:Measurable f := (measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd
  have H:MeasurableSet (f ⁻¹' parameterFiniteRangeSize (b:=b) W c m) := (parameterFiniteRangeSize_measurable (b:=b) W (actualWalkable_route_measurable hb R hR) c m).preimage hf
  have he:mixedWalkRangeSize hb R c m=f ⁻¹' parameterFiniteRangeSize (b:=b) W c m := by ext q; rfl
  rw [he]; exact H

theorem mixedWalkFinite_measurable (hb : 0<b) (R : σ→LocalRoute b k)
    (hR:∀ x A,Measurable (fun s=>(R s).terminal x A)) (c : WalkConvention) :
    MeasurableSet (mixedWalkFinite hb R c) := by
  have he : mixedWalkFinite hb R c=⋃ m,mixedWalkRangeSize hb R c m := by
    ext q; change q.2∈actualFiniteRange hb (R q.1) c ↔ _
    rw [actualFiniteRange_union,mem_iUnion,mem_iUnion]; rfl
  rw [he]
  exact MeasurableSet.iUnion (mixedWalkRangeSize_measurable hb R hR c)

instance actualWalkerLaw_prob (b : ℕ) (p : ℝ≥0) (hp:p≤1) : IsProbabilityMeasure (actualWalkerLaw b p hp) :=
  inferInstanceAs (IsProbabilityMeasure ((siteVacancyLaw (Address ⊕ ℕ) p hp).prod (walkerLaw b)))

theorem mixture_const_probability (μ : Measure σ) [IsProbabilityMeasure μ]
    (ν : Measure (SiteField×WalkerField b)) [IsProbabilityMeasure ν]
    (E : Set (σ×(SiteField×WalkerField b))) (hE:MeasurableSet E) (K : ℝ)
    (h:∀ s,(ν (Prod.mk s ⁻¹' E)).toReal=K) :
    ((μ.prod ν) E).toReal=K := by
  have he : (fun s=>ν (Prod.mk s ⁻¹' E))=fun _=>ENNReal.ofReal K := by
    funext s
    rw [←h s,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [Measure.prod_apply hE,he,lintegral_const,measure_univ,mul_one,ENNReal.toReal_ofReal]
  have hn : Nonempty σ := by
    by_contra! hn
    have he : (univ : Set σ)=∅ := by ext x; exact False.elim (hn.false x)
    have hh:=measure_univ (μ:=μ)
    rw [he,measure_empty] at hh; norm_num at hh
  rw [←h (Classical.choice hn)]
  exact ENNReal.toReal_nonneg

theorem mixedWalk_probabilities (hb : 2≤b) (R : σ→LocalRoute b k)
    (hR:∀ x A,Measurable (fun s=>(R s).terminal x A)) (μ : Measure σ) [IsProbabilityMeasure μ]
    (c : WalkConvention) (p : ℝ≥0) (hp:p≤1) :
    let ν:=μ.prod (actualWalkerLaw b p hp)
    let D:=b^(k+1)
    let C:=VacancyMachine.initialCount b k
    (ν (mixedWalkEscape (by omega) R c)).toReal=1-(leastVacancyRoot D p)^C ∧
    (ν (mixedWalkFinite (by omega) R c)).toReal=(leastVacancyRoot D p)^C ∧
    ∀ m,(ν (mixedWalkRangeSize (by omega) R c m)).toReal=rangeMass D C m p := by
  refine ⟨?_,?_,?_⟩
  · exact mixture_const_probability μ _ _ (mixedWalkEscape_measurable _ R hR c) _ (fun s=>actual_escape_probability hb (R s) c p hp)
  · exact mixture_const_probability μ _ _ (mixedWalkFinite_measurable _ R hR c) _ (fun s=>actual_finite_total_probability hb (R s) c p hp)
  · intro m
    exact mixture_const_probability μ _ _ (mixedWalkRangeSize_measurable _ R hR c m) _ (fun s=>actual_finite_range_probability hb (R s) c p hp m)

#print axioms mixedWalk_probabilities
end PushyBethe
