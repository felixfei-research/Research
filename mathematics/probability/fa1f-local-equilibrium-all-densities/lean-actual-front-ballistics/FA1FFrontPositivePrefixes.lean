import FA1FFrontPinnedPaths
open Filter MeasureTheory
open scoped Topology BigOperators ENNReal
noncomputable section
namespace FA1FFront

def prefixAtom {m : ℕ} (v : FiniteState m) : Set State := {x | restrictState m x=v}

def prefixIndicator {m : ℕ} (v : FiniteState m) : FrontContinuumObs :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun x=>if restrictState m x=v then 1 else 0,continuous_of_prefixObservable (m:=m) (by
      intro x y h
      have E : restrictState m x=restrictState m y := funext fun i=>h _ i.isLt
      simp only [E])⟩

lemma prefixIndicator_apply {m : ℕ} (v : FiniteState m) (x : State) :
    prefixIndicator v x=(if restrictState m x=v then 1 else 0) := rfl

lemma prefixAtom_measurable {m : ℕ} (v : FiniteState m) :
    MeasurableSet (prefixAtom v) := by
  have H : Measurable (restrictState m) := measurable_pi_lambda _ fun i=>measurable_pi_apply i.val
  exact H (measurableSet_singleton v)

lemma prefixIndicator_nonneg {m : ℕ} (v : FiniteState m) (x : State) : 0≤prefixIndicator v x := by
  rw [prefixIndicator_apply]
  split <;> norm_num

lemma prefixIndicator_prefix {m : ℕ} (v : FiniteState m) : prefixObservable m (prefixIndicator v) := by
  intro x y H
  have E : restrictState m x=restrictState m y := funext fun i=>H _ i.isLt
  simp only [prefixIndicator_apply,E]

lemma pinned_update_reaches {m : ℕ} {u v : FiniteState m} {i : Fin m}
    (H : pinnedEnabled u i) (hrest : ∀ j : Fin m, j≠i→u j=v j) {x : State} (hx : x∈prefixAtom u) :
    restrictState m (legalRefresh x i.val (v i))=v := by
  funext j
  have E : legal x i.val=true := pinnedEnabled_full H x hx
  have HE : x j.val=u j := congrFun hx j
  change (if j.val=i.val ∧ legal x i.val then v i else x j.val)=v j
  by_cases h : j=i
  · subst j; simp [E]
  · have hev : j.val≠i.val := fun H=>h (Fin.ext H)
    simp [hev,HE,hrest j h]

lemma pinned_transition_generator_lower {m : ℕ} {q : ℝ} (hq : 0≤q) (hQ : q≤1)
    {u v : FiniteState m} (huv : u≠v) (H : pinnedReach u v) {x : State} (hx : x∈prefixAtom u) :
    min q (1-q)≤frontGenerator m q (prefixIndicator v) x := by
  obtain ⟨i,hi,hr⟩ := H
  have Hpos : prefixIndicator v (legalRefresh x i.val (v i))=1 := by
    rw [prefixIndicator_apply,pinned_update_reaches hi hr hx,if_pos rfl]
  have Hzero : prefixIndicator v x=0 := by
    rw [prefixIndicator_apply,show restrictState m x=u from hx,if_neg huv]
  let D (k : ℕ) := if legal x k then
    q*prefixIndicator v (legalRefresh x k true)+(1-q)*prefixIndicator v (legalRefresh x k false) else 0
  have HD (k : ℕ) : 0≤D k := by
    unfold D
    split
    · exact add_nonneg (mul_nonneg hq (prefixIndicator_nonneg v _))
        (mul_nonneg (sub_nonneg.mpr hQ) (prefixIndicator_nonneg v _))
    · exact le_rfl
  have HDi : min q (1-q) ≤ D i.val := by
    unfold D
    rw [if_pos (pinnedEnabled_full hi x hx)]
    cases hb : v i
    · rw [hb] at Hpos
      rw [Hpos,mul_one]
      exact (min_le_right _ _).trans (le_add_of_nonneg_left (mul_nonneg hq (prefixIndicator_nonneg _ _)))
    · rw [hb] at Hpos
      rw [Hpos,mul_one]
      exact (min_le_left _ _).trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hQ) (prefixIndicator_nonneg _ _)))
  unfold frontGenerator
  simp only [Hzero,sub_zero]
  apply HDi.trans
  apply (Finset.single_le_sum (fun k _=>HD k) (Finset.mem_range.mpr i.isLt)).trans
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hQ)
    (by split; exact prefixIndicator_nonneg _ _; exact le_rfl)) |>.trans'
      (le_add_of_nonneg_right (mul_nonneg hq (prefixIndicator_nonneg _ _)))

lemma actualFrontOperator_positive {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t)
    (f : FrontContinuumObs) (H : ∀ x,0≤f x) (x : State) :
    0≤actualFrontOperator hq hQ ht f x := by
  have T := ((BoundedContinuousFunction.continuous_eval_const (x:=x)).tendsto
    (actualFrontOperator hq hQ ht f)).comp (actualFrontOperator_tendsto hq hQ ht f)
  exact ge_of_tendsto' T fun N=>finiteFrontSemigroup_positive N hq hQ ht _ (fun u=>H _) _

lemma stationary_prefix_mass_positive_step {m : ℕ} {q : ℝ}
    (hq : 0<q) (hQ : q<1) (ρ : Measure State) [IsProbabilityMeasure ρ] (hr : StationaryFront q ρ)
    {u v : FiniteState m} (H : pinnedReach u v) (hu : 0<ρ (prefixAtom u)) : 0<ρ (prefixAtom v) := by
  by_cases huv : u=v
  · simpa [huv] using hu
  let c := min q (1-q)
  have hc : 0<c := lt_min hq (sub_pos.mpr hQ)
  let f := prefixIndicator v
  obtain ⟨K,hK,G⟩ := actual_front_generator_uniform_expansion m hq.le hQ.le f (prefixIndicator_prefix v)
  let t := min (1/4) (c/(2*(K+1)))
  have ht : 0<t := lt_min (by norm_num) (by positivity)
  have ht' : t≤1/4 := min_le_left _ _
  let F := actualFrontOperator hq.le hQ.le ht.le f
  have Hc : K*t≤c/2 := by
    have T : t≤c/(2*(K+1)) := min_le_right _ _
    have P : 0<2*(K+1) := by positivity
    have N := (le_div_iff₀ P).mp T
    nlinarith
  have B (x : State) (hx : x∈prefixAtom u) : c*t/2≤F x := by
    have h := G t ht.le ht' x
    change |F x-f x-t*frontGenerator m q f x|≤K*t^2 at h
    have H0 : f x=0 := by rw [show f x=prefixIndicator v x from rfl,prefixIndicator_apply,
      show restrictState m x=u from hx,if_neg huv]
    have L := pinned_transition_generator_lower hq.le hQ.le huv H hx
    have V := mul_le_mul_of_nonneg_left L ht.le
    have W := mul_le_mul_of_nonneg_right Hc ht.le
    rw [H0,sub_zero] at h
    nlinarith [(abs_le.mp h).1]
  have PP (x : State) : 0≤F x := actualFrontOperator_positive hq.le hQ.le ht.le f (prefixIndicator_nonneg v) x
  have HF : Integrable F ρ := F.integrable _
  have HF': Integrable f ρ := f.integrable _
  have lower : 0 < ∫ x,F x ∂ρ := by
    have HE := integral_mono ((integrable_const (c*t/2)).indicator (prefixAtom_measurable u)) HF (fun x=>by
      by_cases Hx : x∈prefixAtom u
      · simp only [Set.indicator_of_mem Hx]
        exact B x Hx
      · simp only [Set.indicator_of_notMem Hx]
        exact PP x)
    rw [integral_indicator (prefixAtom_measurable u),integral_const,smul_eq_mul,Measure.real_def,Measure.restrict_apply_univ] at HE
    exact (mul_pos (ENNReal.toReal_pos hu.ne' (measure_ne_top _ _)) (by positivity)).trans_le HE
  rw [hr hq.le hQ.le t ht.le f] at lower
  have J : (∫ x,f x ∂ρ)=ρ.real (prefixAtom v) := by
    have E : (f : State→ℝ) = (prefixAtom v).indicator (fun _=>(1:ℝ)) := by
      funext x
      change prefixIndicator v x=_
      rw [prefixIndicator_apply]
      by_cases H : restrictState m x=v <;> simp [H,prefixAtom]
    rw [E]
    rw [integral_indicator (prefixAtom_measurable v),integral_const,smul_eq_mul,mul_one,Measure.real_def,Measure.real_def,
      Measure.restrict_apply_univ]
  rw [J] at lower
  exact pos_iff_ne_zero.mpr (fun H=>by simp [Measure.real_def,H] at lower)

theorem actual_stationary_prefix_full_support (m : ℕ) {q : ℝ} (hq : 0<q) (hQ : q<1)
    (ρ : Measure State) [IsProbabilityMeasure ρ] (hr : StationaryFront q ρ) (v : FiniteState m) :
    0<ρ (prefixAtom v) := by
  have Ex : ∃ u : FiniteState m,0<ρ (prefixAtom u) := by
    by_contra! H
    have E : (⋃ u : FiniteState m,prefixAtom u)=(Set.univ : Set State) := by
      ext x
      simp only [prefixAtom,Set.mem_iUnion,Set.mem_setOf_eq,Set.mem_univ,iff_true]
      exact ⟨restrictState m x,rfl⟩
    have J : ∀ u : FiniteState m,ρ (prefixAtom u)=0 := fun u=>nonpos_iff_eq_zero.mp (H u)
    have Z := measure_iUnion_null J
    rw [E,measure_univ] at Z
    exact one_ne_zero Z
  obtain ⟨u,Hu⟩ := Ex
  have h := pinned_prefix_irreducible u v
  induction h with
  | refl => exact Hu
  | tail _ hv ih => exact stationary_prefix_mass_positive_step hq hQ ρ hr hv ih

#print axioms actual_stationary_prefix_full_support
end FA1FFront
