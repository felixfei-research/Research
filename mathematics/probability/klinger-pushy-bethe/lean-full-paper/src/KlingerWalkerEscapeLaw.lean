import KlingerWalkerRange
noncomputable section
open Set MeasureTheory Classical Filter
open scoped BigOperators ENNReal NNReal Topology
namespace PushyBethe
variable {b k : ℕ}

def actualWalkerLaw (b : ℕ) (p : ℝ≥0) (hp:p≤1) : Measure (SiteField×WalkerField b) :=
  (siteVacancyLaw (Address ⊕ ℕ) p hp).prod (walkerLaw b)

def actualEscape (hb : 0<b) (r : LocalRoute b k) (c : WalkConvention) :
    Set (SiteField×WalkerField b) :=
  {ω | walkEscapes b (actualWalkable hb r.toPolicy ω.1) c [] ω.2}

theorem actualEscape_measurable (hb : 0<b) (r : LocalRoute b k) (c : WalkConvention) :
    MeasurableSet (actualEscape hb r c) := by
  have he : actualEscape hb r c=⋂ L : ℕ,⋃ T : ℕ,⋂ n : ℕ,if T≤n then
      ⋃ x : Address,if L≤x.length then {ω | actualWalker hb r c n ω=x} else ∅ else univ := by
    ext ω
    simp only [actualEscape,walkEscapes,mem_setOf_eq,mem_iInter,mem_iUnion,eventually_atTop]
    constructor
    · intro h L
      obtain ⟨T,hT⟩:=h L
      refine ⟨T,fun n=>?_⟩
      split_ifs with hn
      · rw [mem_iUnion]; refine ⟨actualWalker hb r c n ω,?_⟩
        rw [if_pos (show L≤(actualWalker hb r c n ω).length from hT n hn)]; rfl
      · trivial
    · intro h L
      obtain ⟨T,hT⟩:=h L
      refine ⟨T,fun n hn=>?_⟩
      specialize hT n
      rw [if_pos hn] at hT
      rw [mem_iUnion] at hT
      obtain ⟨x,hx⟩:=hT
      split_ifs at hx with hL
      · change actualWalker hb r c n ω=x at hx
        change L≤(actualWalker hb r c n ω).length
        rwa [hx]
      · exact False.elim hx
  rw [he]
  exact MeasurableSet.iInter fun L=>MeasurableSet.iUnion fun T=>MeasurableSet.iInter fun n=>by
    split_ifs
    · exact MeasurableSet.iUnion fun x=>by split_ifs; exact actualWalker_measurable hb r c n x; exact MeasurableSet.empty
    · exact MeasurableSet.univ

theorem physicalFiniteTree_measurable (hb : 0<b) (r : LocalRoute b k) :
    MeasurableSet (physicalFiniteTree hb r) := by
  rw [physicalFiniteTree_stream]
  exact (MeasurableSet.iUnion fun n=>queueHit_measurable _ _ _).preimage (exposureStream_measurable _)

theorem physicalConductanceGood_all_ae (hb : 2≤b) (r : LocalRoute b k) (p : ℝ≥0) (hp:p≤1) :
    ∀ᵐ ω ∂siteVacancyLaw (Address ⊕ ℕ) p hp,ω∈physicalConductanceGood (by omega) r := by
  by_cases hs:1<((b^(k+1):ℕ):ℝ)*p
  · exact conductanceGood_actual_ae hb r p hp hs
  · let D:=b^(k+1)
    have hD:2≤D := hb.trans (Nat.le_pow (by omega))
    have hp':(p:ℝ)∈Icc 0 1 := ⟨p.coe_nonneg,by exact_mod_cast hp⟩
    have hu:leastVacancyRoot D p=1 := le_antisymm (vacancy_least_root_actual hD hp').1.1.2
      (le_of_not_gt (fun h=>hs ((vacancy_least_root_below_one_iff hD hp').mp h)))
    have hm:=actual_finite_tree_probability hb r p hp
    change _=(leastVacancyRoot D p)^(VacancyMachine.initialCount b k) at hm
    rw [hu,one_pow] at hm
    have he:siteVacancyLaw (Address ⊕ ℕ) p hp (physicalFiniteTree (by omega) r)=1 := by
      have h:=ENNReal.ofReal_toReal (measure_ne_top (siteVacancyLaw (Address ⊕ ℕ) p hp) (physicalFiniteTree (by omega) r))
      rw [hm,ENNReal.ofReal_one] at h
      exact h.symm
    have hae : ∀ᵐ ω ∂siteVacancyLaw (Address ⊕ ℕ) p hp,ω∈physicalFiniteTree (by omega) r :=
      (ae_iff_measure_eq (physicalFiniteTree_measurable (by omega) r).nullMeasurableSet).mpr (by simpa using he)
    filter_upwards [hae] with ω hω
    exact Or.inl hω

theorem actual_escape_measure (hb : 2≤b) (r : LocalRoute b k) (c : WalkConvention) (p : ℝ≥0) (hp:p≤1) :
    actualWalkerLaw b p hp (actualEscape (by omega) r c)=
      siteVacancyLaw (Address ⊕ ℕ) p hp (physicalFiniteTree (by omega) r)ᶜ := by
  let hb0:0<b:=by omega
  let μ:=siteVacancyLaw (Address ⊕ ℕ) p hp
  let ν:=walkerLaw b
  let E:=actualEscape hb0 r c
  let F:=physicalFiniteTree hb0 r
  have hE:=actualEscape_measurable hb0 r c
  have hF:=physicalFiniteTree_measurable hb0 r
  change (μ.prod ν) E=μ Fᶜ
  rw [Measure.prod_apply hE]
  have he : (fun ω=>ν (Prod.mk ω ⁻¹' E))=ᶠ[ae μ] (fun ω=>ν (Prod.mk ω ⁻¹' (Fᶜ ×ˢ (univ:Set (WalkerField b))))) := by
    filter_upwards [physicalConductanceGood_all_ae hb r p hp] with ω hω
    let W:=actualWalkable hb0 r.toPolicy ω
    have hW:=actualWalkable_rootedTree hb0 r ω
    by_cases hf:W.Finite
    · have he : Prod.mk ω ⁻¹' E=∅ := by
        ext w; exact ⟨fun hw=>finiteTree_not_escape b W hf c [] hW.1 w hw,False.elim⟩
      have he' : Prod.mk ω ⁻¹' (Fᶜ ×ˢ (univ:Set (WalkerField b)))=∅ := by ext w; simp [F,physicalFiniteTree,show (actualWalkable hb0 r.toPolicy ω).Finite from hf]
      rw [he,he']
    · have hc:UniformConductance b W:=hω.elim (fun h=>False.elim (hf h)) id
      have he : ∀ᵐ w ∂ν,w∈Prod.mk ω ⁻¹' E := conductiveTree_escapes b W hW c [] hW.1 hc
      have hh:ν (Prod.mk ω ⁻¹' E)=ν univ :=
        (ae_iff_measure_eq (hE.preimage (measurable_const.prodMk measurable_id)).nullMeasurableSet).mp he
      have he' : Prod.mk ω ⁻¹' (Fᶜ ×ˢ (univ:Set (WalkerField b)))=univ := by ext w; simp [F,physicalFiniteTree,show ¬(actualWalkable hb0 r.toPolicy ω).Finite from hf]
      rw [hh,he']
  rw [lintegral_congr_ae he,←Measure.prod_apply (hF.compl.prod MeasurableSet.univ),Measure.prod_prod,measure_univ,mul_one]

#print axioms actual_escape_measure
end PushyBethe
