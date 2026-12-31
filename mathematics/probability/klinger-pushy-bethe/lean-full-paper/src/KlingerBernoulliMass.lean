import KlingerQueueReverse
import Mathlib.Probability.ProbabilityMassFunction.Binomial
import Mathlib.Probability.Independence.InfinitePi

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
namespace PushyBethe

def vacancyBernoulli (p : ℝ≥0) (hp : p≤1) : Measure Bool :=
  (PMF.bernoulli p hp).toMeasure

instance vacancyBernoulli_prob (p : ℝ≥0) (hp : p≤1) :
    IsProbabilityMeasure (vacancyBernoulli p hp) := by
  unfold vacancyBernoulli
  infer_instance

theorem vacancy_bernoulli_singleton (p : ℝ≥0) (hp : p≤1) (b : Bool) :
    vacancyBernoulli p hp {b} =
      if b=true then (p:ℝ≥0∞) else ((1-p:ℝ≥0):ℝ≥0∞) := by
  rw [vacancyBernoulli,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  cases b <;> simp [PMF.bernoulli_apply]

def vacancyFiniteLaw (L : ℕ) (p : ℝ≥0) (hp : p≤1) : Measure (Fin L → Bool) :=
  Measure.pi fun _ => vacancyBernoulli p hp

theorem vacancy_word_singleton {L m : ℕ} (p : ℝ≥0) (hp : p≤1) (w : VacancyWord L m) :
    vacancyFiniteLaw L p hp {w.val} =
      (p:ℝ≥0∞)^m * (((1-p:ℝ≥0):ℝ≥0∞)^(L-m)) := by
  rw [vacancyFiniteLaw,←Set.univ_pi_singleton,Measure.pi_pi]
  simp_rw [vacancy_bernoulli_singleton]
  rw [Finset.prod_ite]
  have hc := Finset.filter_card_add_filter_neg_card_eq_card (s:=Finset.univ) (fun j : Fin L => w.val j=true)
  simp [w.property] at hc
  have hf : (Finset.univ.filter fun j : Fin L => w.val j=false).card=L-m := by omega
  simp [w.property,hf]

def vacancyQueueEvent (D C L m : ℕ) : Set (Fin L → Bool) :=
  {w | ∃ v : VacancyWord L m, v.val=w ∧ queueStops D C v}

theorem vacancyQueueEvent_mass_card {D C L m : ℕ} (p : ℝ≥0) (hp : p≤1) :
    vacancyFiniteLaw L p hp (vacancyQueueEvent D C L m) =
      (Nat.card {v : VacancyWord L m // queueStops D C v}:ℝ≥0∞) *
        ((p:ℝ≥0∞)^m * ((1-p:ℝ≥0):ℝ≥0∞)^(L-m)) := by
  classical
  let G := {v : VacancyWord L m // queueStops D C v}
  let f : G → Set (Fin L → Bool) := fun v => {v.val.val}
  have he : vacancyQueueEvent D C L m=⋃ i∈(Finset.univ : Finset G), f i := by
    ext w
    simp only [vacancyQueueEvent,mem_setOf_eq,mem_iUnion,Finset.mem_univ,true_and,f,mem_singleton_iff]
    constructor
    · rintro ⟨v,he,hq⟩
      exact ⟨⟨v,hq⟩,trivial,he.symm⟩
    · rintro ⟨v,_,he⟩
      exact ⟨v.val,he.symm,v.property⟩
  rw [he,measure_biUnion_finset]
  · change (∑ i : G, vacancyFiniteLaw L p hp {i.val.val})=_
    simp_rw [vacancy_word_singleton p hp]
    simp [←Nat.card_eq_fintype_card,nsmul_eq_mul,G]
  · intro i hi j hj hij
    apply Set.disjoint_singleton.mpr
    intro he
    exact hij (Subtype.ext (Subtype.ext he))
  · intro i hi
    exact measurableSet_singleton _

theorem vacancyQueueEvent_real_mass {D C L m : ℕ} [NeZero L] (hC : 0<C)
    (hL : L=C+D*m) (p : ℝ≥0) (hp : p≤1) :
    (vacancyFiniteLaw L p hp (vacancyQueueEvent D C L m)).toReal =
      (C:ℝ)/L*(L.choose m:ℝ)*(p:ℝ)^m*(1-(p:ℝ))^(L-m) := by
  rw [vacancyQueueEvent_mass_card]
  simp_rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_natCast,ENNReal.coe_toReal,NNReal.coe_sub hp,NNReal.coe_one]
  have hh := queue_word_count (L:=L) (m:=m) (D:=D) hC hL
  have hhr : (L:ℝ)*(Nat.card {w : VacancyWord L m // queueStops D C w}:ℝ)=(C:ℝ)*(L.choose m:ℝ) := by exact_mod_cast hh
  have hL0 : (L:ℝ)≠0 := by exact_mod_cast (NeZero.ne L)
  have hc : (Nat.card {w : VacancyWord L m // queueStops D C w}:ℝ)=(C:ℝ)/L*(L.choose m:ℝ) := by
    field_simp
    nlinarith
  rw [hc]
  ring

#print axioms vacancy_bernoulli_singleton
#print axioms vacancy_word_singleton
#print axioms vacancyQueueEvent_mass_card
#print axioms vacancyQueueEvent_real_mass
end PushyBethe
