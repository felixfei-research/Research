import KlingerRayChoice

noncomputable section
open Set MeasureTheory Filter
open scoped BigOperators ENNReal NNReal
namespace PushyBethe

def abstractOpen (D : ℕ) (ω : Address→Bool) (a : Address) : Prop :=
  (∀ j∈a,j<D) ∧ ∀ i≤a.length,ω (a.take i)=true

theorem rayWord_open (D : ℕ) (ω : Address→Bool) (n : ℕ) (h : treeSurvives D ω) :
    abstractOpen D ω (rayWord D ω n) := by
  induction n generalizing ω with
  | zero =>
    refine ⟨by simp [rayWord],?_⟩
    intro i hi
    simp only [rayWord,List.take_nil]
    exact h 0
  | succ n ih =>
    have hgood:=rayChoice_good D ω h
    have hh:=ih _ hgood.2
    refine ⟨?_,?_⟩
    · intro j hj
      simp only [rayWord,List.mem_cons] at hj
      rcases hj with rfl|hj
      · exact hgood.1
      · exact hh.1 j hj
    · intro i hi
      cases i with
      | zero => exact h 0
      | succ i =>
        change ω (rayChoice D ω :: (rayWord D (childField ω (rayChoice D ω)) n).take i)=true
        exact hh.2 i (by simpa [rayWord] using hi)

theorem rayWord_mark_open (D : ℕ) (ω η : Address→Bool) (n : ℕ)
    (h : η∈thinningEvent D ω) : abstractOpen D ω (rayWord D (markField (ω,η)) n) ∧
      abstractOpen D η (rayWord D (markField (ω,η)) n) := by
  have hh := rayWord_open D (markField (ω,η)) n h
  exact ⟨⟨hh.1,fun i hi=>(Bool.and_eq_true_iff.mp (hh.2 i hi)).1⟩,
    ⟨hh.1,fun i hi=>(Bool.and_eq_true_iff.mp (hh.2 i hi)).2⟩⟩

def rayEvent (D : ℕ) (ω : Address→Bool) (a : Address) : Set (Address→Bool) :=
  thinningEvent D ω ∩ (fun η=>rayWord D (markField (ω,η)) a.length) ⁻¹' {a}

theorem rayEvent_measurable (D : ℕ) (ω : Address→Bool) (a : Address) : MeasurableSet (rayEvent D ω a) :=
  (thinningEvent_measurable _ _).inter ((measurableSet_singleton _).preimage
    ((rayWord_measurable D a.length).comp (markField_measurable.comp (measurable_const.prodMk measurable_id))))

theorem rayEvent_nil (D : ℕ) (ω : Address→Bool) : rayEvent D ω []=thinningEvent D ω := by
  ext η; simp [rayEvent,rayWord]

theorem rayEvent_empty_of_not_open (D : ℕ) (ω : Address→Bool) (a : Address)
    (h : ¬abstractOpen D ω a) : rayEvent D ω a=∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro η hh
  have he : rayWord D (markField (ω,η)) a.length=a := hh.2
  rw [←he] at h
  exact h (rayWord_mark_open D ω η a.length hh.1).1

theorem rayEvent_subset_prefix_bits (D : ℕ) (ω : Address→Bool) (a : Address) :
    rayEvent D ω a⊆{η | ∀ j : Fin (a.length+1),η (a.take j.val)=true} := by
  intro η hh j
  have he : rayWord D (markField (ω,η)) a.length=a := hh.2
  have h := (rayWord_mark_open D ω η a.length hh.1).2
  rw [he] at h
  exact h.2 j.val (by omega)

theorem rayEvent_mass_bound (D : ℕ) (ω : Address→Bool) (a : Address) (q : ℝ≥0) (hq : q≤1) :
    siteVacancyLaw Address q hq (rayEvent D ω a)≤(q:ℝ≥0∞)^a.length := by
  let f (j : Fin (a.length+1)) := a.take j.val
  have hf : Function.Injective f := by
    intro i j he
    apply Fin.ext
    have hi := congrArg List.length he
    simpa [f,List.length_take_of_le (show i.val≤a.length by omega),List.length_take_of_le (show j.val≤a.length by omega)] using hi
  have hs := measure_mono (μ:=siteVacancyLaw Address q hq) (rayEvent_subset_prefix_bits D ω a)
  have he : {η : Address→Bool | ∀ j : Fin (a.length+1),η (a.take j.val)=true} =
      (fun η j=>η (f j)) ⁻¹' Set.univ.pi (fun _=>{true}) := by ext η; simp [f]
  have hval : siteVacancyLaw Address q hq ((fun η j=>η (f j)) ⁻¹' Set.univ.pi (fun _=>{true})) =
      (q:ℝ≥0∞)^(a.length+1) := by
    rw [←Measure.map_apply (by fun_prop) (.univ_pi (fun _=>measurableSet_singleton _)),
      siteLaw_restrict_injection f hf q hq,siteVacancyLaw,Measure.infinitePi_eq_pi,Measure.pi_pi]
    simp [vacancy_bernoulli_singleton]
  rw [he,hval] at hs
  exact hs.trans (pow_le_pow_of_le_one (by simp : (0:ℝ≥0∞)≤q) (by exact_mod_cast hq) (by omega))

#print axioms rayWord_open
#print axioms rayEvent_mass_bound
end PushyBethe
