import KlingerThinningConditional

noncomputable section
open Set MeasureTheory Filter
open scoped BigOperators ENNReal NNReal Topology
namespace PushyBethe

theorem treeDepth_monotone_bits (D n : ℕ) {ω η : Address→Bool}
    (h : ∀ a,ω a=true→η a=true) : treeDepth D n ω→treeDepth D n η := by
  induction n generalizing ω η with
  | zero => exact h []
  | succ n ih =>
    rintro ⟨hroot,i,hi⟩
    exact ⟨h [] hroot,i,ih (fun a=>h (i.val::a)) hi⟩

theorem thinningPositive_survives (D : ℕ) (q : ℝ≥0) (hq : q≤1) (ω : Address→Bool)
    (h : 0<thinningMass D q hq ω) : treeSurvives D ω := by
  have hn : (thinningEvent D ω).Nonempty := by
    by_contra! hn
    simp [thinningMass,hn] at h
  obtain ⟨η,hη⟩:=hn
  intro n
  apply treeDepth_monotone_bits D n (ω:=markField (ω,η)) (η:=ω)
  · intro a ha; exact (Bool.and_eq_true_iff.mp ha).1
  · exact hη n

def thinningFailure (D : ℕ) (p q : ℝ≥0) (hp : p≤1) (hq : q≤1) : ℝ :=
  (siteVacancyLaw Address p hp {ω | thinningMass D q hq ω=0}).toReal

theorem thinningFailure_fixed (D : ℕ) (p q : ℝ≥0) (hp : p≤1) (hq : q≤1) (hq0 : 0<q) :
    thinningFailure D p q hp hq=1-(p:ℝ)+(p:ℝ)*thinningFailure D p q hp hq^D := by
  let E := {ω : Address→Bool | thinningMass D q hq ω=0}
  have hE : MeasurableSet E := (measurableSet_singleton 0).preimage (thinningMass_measurable _ _ _)
  have he : E={ω | ¬(ω []=true ∧ ∃ i : Fin D,childField ω i.val∉E)} := by
    ext ω
    change thinningMass D q hq ω=0 ↔ ¬(ω []=true ∧ ∃ i : Fin D,thinningMass D q hq (childField ω i.val)≠0)
    simp only [←pos_iff_ne_zero,←thinning_positive_rec D q hq hq0,not_lt,nonpos_iff_eq_zero]
  unfold thinningFailure
  change (siteVacancyLaw Address p hp E).toReal=_
  nth_rw 1 [he]
  exact root_failure_rec_probability D p hp E hE

theorem thinningFailure_lt_one (D : ℕ) (hD : 2≤D) (p q : ℝ≥0) (hp : p≤1) (hq : q≤1)
    (hs : 1<(D:ℝ)*(p*q:ℝ≥0)) : thinningFailure D p q hp hq<1 := by
  let μ := siteVacancyLaw Address p hp
  let ν := siteVacancyLaw Address q hq
  let E : Set ((Address→Bool)×(Address→Bool)) := markField ⁻¹' {ω | treeSurvives D ω}
  have hE := (treeSurvives_measurable D).preimage markField_measurable
  have h1 : (μ.prod ν E).toReal=1-leastVacancyRoot D (p*q:ℝ≥0) := by
    unfold μ ν E
    rw [←Measure.map_apply markField_measurable (treeSurvives_measurable D),and_field_law,treeSurvival_probability D hD]
  have hsuper : leastVacancyRoot D (p*q:ℝ≥0)<1 :=
    (vacancy_least_root_below_one_iff hD ⟨by positivity,by exact_mod_cast (mul_le_one₀ hp q.coe_nonneg hq)⟩).mpr hs
  have hpos : 0<μ.prod ν E := by
    by_contra! hn
    have he := nonpos_iff_eq_zero.mp hn
    rw [he,ENNReal.toReal_zero] at h1
    linarith
  by_contra! hn
  have hF := probabilityReal_bounds μ {ω | thinningMass D q hq ω=0}
  have he : thinningFailure D p q hp hq=1 := le_antisymm hF.2 hn
  have hμ : μ {ω | thinningMass D q hq ω=0}=1 := by
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by norm_num : (1:ℝ≥0∞)≠⊤)).mp
    rw [ENNReal.toReal_one]
    exact he
  have hae : ∀ᵐ ω ∂μ, thinningMass D q hq ω=0 := by
    rw [ae_iff]
    have hh : MeasurableSet {ω | thinningMass D q hq ω=0} :=
      (measurableSet_singleton 0).preimage (thinningMass_measurable _ _ _)
    change μ {ω | thinningMass D q hq ω=0}ᶜ=0
    rw [measure_compl hh (measure_ne_top _ _),hμ,measure_univ,tsub_self]
  have hz : μ.prod ν E=0 := by
    rw [Measure.prod_apply hE]
    exact (lintegral_eq_zero_iff (thinningMass_measurable D q hq)).mpr hae
  exact hpos.ne' hz

theorem thinningFailure_exact (D : ℕ) (hD : 2≤D) (p q : ℝ≥0) (hp : p≤1) (hq : q≤1)
    (hq0 : 0<q) (hs : 1<(D:ℝ)*(p*q:ℝ≥0)) :
    thinningFailure D p q hp hq=leastVacancyRoot D p := by
  have hp' : (p:ℝ)∈Icc 0 1 := ⟨p.coe_nonneg,by exact_mod_cast hp⟩
  have h := probabilityReal_bounds (siteVacancyLaw Address p hp) {ω | thinningMass D q hq ω=0}
  have hlt := thinningFailure_lt_one D hD p q hp hq hs
  have hsuper : 1<(D:ℝ)*p := by
    have hq' : (q:ℝ)≤1 := by exact_mod_cast hq
    push_cast at hs
    nlinarith only [hs,mul_nonneg (show 0≤(D:ℝ)*p by positivity) (sub_nonneg.mpr hq')]
  have hult := (vacancy_least_root_below_one_iff hD hp').mpr hsuper
  exact vacancy_root_unique_below_one hD (by nlinarith) ⟨h.1,hlt⟩
    ⟨(vacancy_least_root_actual hD hp').1.1.1,hult⟩
    (thinningFailure_fixed D p q hp hq hq0) (vacancy_least_root_actual hD hp').1.2

theorem thinningPositive_ae_on_survival (D : ℕ) (hD : 2≤D) (p q : ℝ≥0) (hp : p≤1) (hq : q≤1)
    (hq0 : 0<q) (hs : 1<(D:ℝ)*(p*q:ℝ≥0)) :
    ∀ᵐ ω ∂siteVacancyLaw Address p hp, treeSurvives D ω→0<thinningMass D q hq ω := by
  let μ := siteVacancyLaw Address p hp
  let A := {ω : Address→Bool | ¬treeSurvives D ω}
  let B := {ω : Address→Bool | thinningMass D q hq ω=0}
  have hA : MeasurableSet A := (treeSurvives_measurable D).compl
  have hB : MeasurableSet B := (measurableSet_singleton 0).preimage (thinningMass_measurable _ _ _)
  have hsub : A⊆B := by intro ω h; exact nonpos_iff_eq_zero.mp (le_of_not_gt (fun hh=>h (thinningPositive_survives D q hq ω hh)))
  have he : μ A=μ B := by
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    exact (treeFailureProb_exact D hD p hp).trans (thinningFailure_exact D hD p q hp hq hq0 hs).symm
  rw [ae_iff]
  have hz : μ (B\A)=0 := by rw [measure_diff hsub hA.nullMeasurableSet (measure_ne_top _ _),he,tsub_self]
  have hs' : {ω : Address→Bool | ¬(treeSurvives D ω→0<thinningMass D q hq ω)}=B\A := by
    ext ω
    simp [A,B,nonpos_iff_eq_zero,and_comm]
  rwa [hs']

#print axioms thinningFailure_exact
#print axioms thinningPositive_ae_on_survival
end PushyBethe
