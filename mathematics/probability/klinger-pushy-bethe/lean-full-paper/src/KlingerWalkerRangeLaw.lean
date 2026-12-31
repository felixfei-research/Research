import KlingerWalkerFiniteLaw
noncomputable section
open Set MeasureTheory Classical Filter
open scoped BigOperators ENNReal NNReal Topology
namespace PushyBethe
variable {b k : ℕ}

theorem actual_finite_range_measure (hb : 2≤b) (r : LocalRoute b k) (c : WalkConvention)
    (p : ℝ≥0) (hp:p≤1) (m : ℕ) :
    actualWalkerLaw b p hp (actualFiniteRangeSize (by omega) r c m)=
      siteVacancyLaw (Address ⊕ ℕ) p hp (physicalSearchStop (by omega) r.toPolicy m) := by
  let hb0:0<b:=by omega
  let μ:=siteVacancyLaw (Address ⊕ ℕ) p hp
  let ν:=walkerLaw b
  let E:=actualFiniteRangeSize hb0 r c m
  let F:=physicalSearchStop hb0 r.toPolicy m
  have hE:=actualFiniteRangeSize_measurable hb0 r c m
  have hF:=physicalSearchStop_measurable hb0 r m
  change (μ.prod ν) E=μ F
  rw [Measure.prod_apply hE]
  have he : (fun ω=>ν (Prod.mk ω ⁻¹' E))=ᶠ[ae μ] (fun ω=>ν (Prod.mk ω ⁻¹' (F ×ˢ (univ:Set (WalkerField b))))) := by
    filter_upwards [physicalConductanceGood_all_ae hb r p hp] with ω hω
    let W:=actualWalkable hb0 r.toPolicy ω
    have hW:=actualWalkable_rootedTree hb0 r ω
    have hsection : MeasurableSet (Prod.mk ω ⁻¹' E) := hE.preimage (measurable_const.prodMk measurable_id)
    have hIFF : ω∈F ↔ ∃ S : Finset Address,S.card=m+1 ∧ W=↑S := stop_iff_finite_card hb0 r ω m
    by_cases hf:W.Finite
    · have hae := finiteTree_range_exact b W hW hf c [] hW.1
      by_cases hs:ω∈F
      · have he' : Prod.mk ω ⁻¹' (F ×ˢ (univ:Set (WalkerField b)))=univ := by ext w; simp [hs]
        have hh : ∀ᵐ w ∂ν,w∈Prod.mk ω ⁻¹' E := by
          filter_upwards [hae] with w hw
          obtain ⟨S,hS,heS⟩:=hIFF.mp hs
          exact ⟨S,hS,hw.trans heS⟩
        rw [he']; exact (ae_iff_measure_eq hsection.nullMeasurableSet).mp hh
      · have he' : Prod.mk ω ⁻¹' (F ×ˢ (univ:Set (WalkerField b)))=∅ := by ext w; simp [hs]
        have hh : ∀ᵐ w ∂ν,w∉Prod.mk ω ⁻¹' E := by
          filter_upwards [hae] with w hw hn
          obtain ⟨S,hS,heS⟩:=hn
          exact hs (hIFF.mpr ⟨S,hS,hw.symm.trans heS⟩)
        rw [he',measure_empty]
        simpa only [not_not,Set.setOf_mem_eq] using ae_iff.mp hh
    · have hc:UniformConductance b W:=hω.elim (fun h=>False.elim (hf h)) id
      have hs:ω∉F := by intro h; obtain ⟨S,_,he⟩:=hIFF.mp h; exact hf (he ▸ Finset.finite_toSet S)
      have he' : Prod.mk ω ⁻¹' (F ×ˢ (univ:Set (WalkerField b)))=∅ := by ext w; simp [hs]
      have hh : ∀ᵐ w ∂ν,w∉Prod.mk ω ⁻¹' E := by
        filter_upwards [conductiveTree_escapes b W hW c [] hW.1 hc] with w hw hn
        obtain ⟨S,_,heS⟩:=hn
        change walkRange b W c [] w=↑S at heS
        exact escape_range_infinite b W c [] w hw (heS.symm ▸ Finset.finite_toSet S)
      rw [he',measure_empty]
      simpa only [not_not,Set.setOf_mem_eq] using ae_iff.mp hh
  rw [lintegral_congr_ae he,←Measure.prod_apply (hF.prod MeasurableSet.univ),Measure.prod_prod,measure_univ,mul_one]

theorem actual_finite_range_probability (hb : 2≤b) (r : LocalRoute b k) (c : WalkConvention)
    (p : ℝ≥0) (hp:p≤1) (m : ℕ) :
    (actualWalkerLaw b p hp (actualFiniteRangeSize (by omega) r c m)).toReal =
      rangeMass (b^(k+1)) (VacancyMachine.initialCount b k) m p := by
  rw [actual_finite_range_measure hb r c p hp m]
  exact physical_search_stop_probability (by omega) r.toPolicy p hp m

theorem actual_escape_probability (hb : 2≤b) (r : LocalRoute b k) (c : WalkConvention)
    (p : ℝ≥0) (hp:p≤1) :
    (actualWalkerLaw b p hp (actualEscape (by omega) r c)).toReal =
      1-(leastVacancyRoot (b^(k+1)) p)^(VacancyMachine.initialCount b k) := by
  rw [actual_escape_measure hb r c p hp,measure_compl (physicalFiniteTree_measurable (by omega) r) (measure_ne_top _ _),
      ENNReal.toReal_sub_of_le (measure_mono (subset_univ _)) (measure_ne_top _ _),measure_univ,ENNReal.toReal_one,
      actual_finite_tree_probability hb r p hp]

#print axioms actual_finite_range_measure
#print axioms actual_finite_range_probability
#print axioms actual_escape_probability
end PushyBethe
