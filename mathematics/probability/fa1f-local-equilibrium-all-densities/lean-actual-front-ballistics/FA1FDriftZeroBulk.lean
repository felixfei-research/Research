import FA1FFrontExtremalWeights
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace FA1FFront

lemma flowEntropy_eq_zero_imp_eq {a b : ℝ} (ha : 0<a) (hb : 0<b)
    (H : flowEntropy a b=0) : a=b := by
  unfold flowEntropy at H
  rcases mul_eq_zero.mp H with hh|hh
  · exact sub_eq_zero.mp hh
  · have H' := (Real.log_eq_zero.mp hh).resolve_left (div_ne_zero ha.ne' hb.ne')
    rcases H' with H'|H'
    · exact (div_eq_one_iff_eq hb.ne').mp H'
    · linarith [div_pos ha hb]

lemma dissipation_zero_site {m : ℕ} {q : ℝ}
    (hq : 0<q) (hQ : q<1) (ρ : Measure State) [IsProbabilityMeasure ρ] (hρ : StationaryFront q ρ)
    (H : actualBulkEntropy m q ρ=0) (i : Fin m) :
    trueInteriorDissipation i.castSucc q ρ=0 := by
  rw [actualBulkEntropy_as_sum] at H
  have H' := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j hj => siteDissipation_nonneg (Finset.mem_range.mp hj) hq hQ ρ hρ)).mp H i.val
    (Finset.mem_range.mpr i.isLt)
  unfold siteDissipation at H'
  exact (trueInteriorDissipation_exact i.castSucc i.isLt hq hQ ρ hρ).symm ▸ H' |>.symm.symm

lemma site_balance_of_zero {m : ℕ} {q : ℝ}
    (hq : 0<q) (hQ : q<1) (ρ : Measure State) [IsProbabilityMeasure ρ] (hρ : StationaryFront q ρ)
    (i : Fin (m+1)) (u : FiniteState m) (H : trueInteriorDissipation i q ρ=0)
    (hleg : insideLegal i u=true) :
    prefixLaw ρ (setBit i false u)/prefixReference q (setBit i false u) =
      prefixLaw ρ (setBit i true u)/prefixReference q (setBit i true u) := by
  unfold trueInteriorDissipation at H
  have H' := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => by
    split
    · exact flowEntropy_nonneg (mul_pos hq (prefixLaw_pos _ hq hQ ρ hρ _))
          (mul_pos (sub_pos.mpr hQ) (prefixLaw_pos _ hq hQ ρ hρ _))
    · exact le_rfl)).mp H u (Finset.mem_univ _)
  simp only [hleg,↓reduceIte] at H'
  have E := flowEntropy_eq_zero_imp_eq
    (mul_pos hq (prefixLaw_pos _ hq hQ ρ hρ (setBit i false u)))
    (mul_pos (sub_pos.mpr hQ) (prefixLaw_pos _ hq hQ ρ hρ (setBit i true u))) H'
  rw [law_reference_setBit,law_reference_setBit]
  simp only [proposalWeight,if_true,Bool.false_eq_true,if_false]
  field_simp [(prefixReference_pos hq hQ u).ne',hq.ne',(sub_pos.mpr hQ).ne']
  nlinarith only [E]

lemma setBit_remove {m : ℕ} (i : Fin (m+1)) (u : FiniteState (m+1)) :
    setBit i (u i) (Fin.removeNth i u)=u :=
  @Fin.insertNth_self_removeNth m (fun _=>Bool) i u

lemma agreement_remove {m : ℕ} (i : Fin (m+1)) (u v : FiniteState (m+1))
    (h : ∀ j, j≠i→u j=v j) : Fin.removeNth i u=Fin.removeNth i v :=
  funext (fun k=>h _ (Fin.succAbove_ne i k))

lemma ratio_eq_of_zero_physical_flip {m : ℕ} {q : ℝ}
    (hq : 0<q) (hQ : q<1) (ρ : Measure State) [IsProbabilityMeasure ρ] (hρ : StationaryFront q ρ)
    (i : Fin (m+1)) (u v : FiniteState (m+1)) (H : trueInteriorDissipation i q ρ=0)
    (ha : ∀ j, j≠i→u j=v j) (hleg : legal (extendState (m+1) u) i.val=true) :
    prefixLaw ρ u/prefixReference q u = prefixLaw ρ v/prefixReference q v := by
  let w := Fin.removeNth i u
  have Hw : w=Fin.removeNth i v := agreement_remove i u v ha
  have Eu : setBit i (u i) w=u := setBit_remove i u
  have Ev : setBit i (v i) w=v := by rw [Hw,setBit_remove]
  have HL : insideLegal i w=true := by
    cases Hs : u i
    · rw [Hs] at Eu
      unfold insideLegal
      rwa [Eu]
    · rw [Hs] at Eu
      rw [← Eu,insideLegal_true] at hleg
      exact hleg
  have E := site_balance_of_zero hq hQ ρ hρ i w H HL
  rw [← Eu,← Ev]
  cases A : u i <;> cases B : v i
  · rfl
  · exact E
  · exact E.symm
  · rfl

lemma zero_bulk_pinned_prefix_ratios {m : ℕ} {q : ℝ}
    (hq : 0<q) (hQ : q<1) (ρ : Measure State) [IsProbabilityMeasure ρ] (hρ : StationaryFront q ρ)
    (H : actualBulkEntropy m q ρ=0)
    (u v : FiniteState m) (hm : pinnedReach u v) :
    prefixLaw ρ u/prefixReference q u=prefixLaw ρ v/prefixReference q v := by
  obtain ⟨i,hi,ha⟩ := hm
  have HF (r : Bool) :
      prefixLaw ρ (Fin.snoc u r)/prefixReference q (Fin.snoc u r) =
        prefixLaw ρ (Fin.snoc v r)/prefixReference q (Fin.snoc v r) := by
    apply ratio_eq_of_zero_physical_flip hq hQ ρ hρ i.castSucc _ _
      (dissipation_zero_site hq hQ ρ hρ H i)
    · intro j
      refine Fin.lastCases ?_ (fun k=> ?_) j
      · intro _; simp
      · intro hj
        rw [Fin.snoc_castSucc,Fin.snoc_castSucc]
        apply ha
        intro Hk
        apply hj
        exact congrArg Fin.castSucc Hk
    · apply pinnedEnabled_full hi
      funext j
      change extendState (m+1) (Fin.snoc u r) j.val=u j
      have HJ : j.val<m+1 := j.isLt.trans (Nat.lt_succ_self _)
      unfold extendState
      rw [dif_pos HJ]
      exact @Fin.snoc_castSucc m (fun _=>Bool) r u j
  have HR (r : Bool) :
      prefixLaw ρ (Fin.snoc u r)/prefixReference q u =
        prefixLaw ρ (Fin.snoc v r)/prefixReference q v := by
    have HE := HF r
    rw [prefixReference_snoc,prefixReference_snoc] at HE
    have hP : 0<proposalWeight q r := by cases r <;> simp [proposalWeight,hq,sub_pos.mpr hQ]
    field_simp [(prefixReference_pos hq hQ u).ne',(prefixReference_pos hq hQ v).ne',hP.ne'] at HE ⊢
    nlinarith only [HE]
  rw [← prefixLaw_sum_snoc ρ u,← prefixLaw_sum_snoc ρ v,Finset.sum_div,Finset.sum_div]
  exact Finset.sum_congr rfl (fun r _=>HR r)

theorem zero_bulk_implies_product_prefix {m : ℕ} {q : ℝ}
    (hq : 0<q) (hQ : q<1) (ρ : Measure State) [IsProbabilityMeasure ρ] (hρ : StationaryFront q ρ)
    (H : actualBulkEntropy m q ρ=0) (u : FiniteState m) :
    prefixLaw ρ u=prefixReference q u := by
  let C := prefixLaw ρ u/prefixReference q u
  have E (v : FiniteState m) : prefixLaw ρ v=C*prefixReference q v := by
    have E0 := pinned_prefix_irreducible v u
    have H0 : prefixLaw ρ v/prefixReference q v=C := by
      let R (p : FiniteState m) := prefixLaw ρ p/prefixReference q p
      change R v=R u
      induction E0 with
      | refl => rfl
      | tail _ h ih => exact ih.trans (zero_bulk_pinned_prefix_ratios hq hQ ρ hρ H _ _ h)
    exact (div_eq_iff (prefixReference_pos hq hQ v).ne').mp H0
  have H1 := prefixLaw_sum_all m ρ
  simp_rw [E,← Finset.mul_sum] at H1
  have H2 : (∑ v : FiniteState m, prefixReference q v)=1 := blockProductNorm_eq q
  rw [H2,mul_one] at H1
  rw [E,H1,one_mul]

def invariantDrift (q : ℝ) (ρ : Measure State) : ℝ := ∫ x,frontDrift q x ∂ρ

lemma zero_bulk_one_implies_drift_q_sq {q : ℝ}
    (hq : 0<q) (hQ : q<1) (ρ : Measure State) [IsProbabilityMeasure ρ] (hρ : StationaryFront q ρ)
    (H : actualBulkEntropy 1 q ρ=0) : invariantDrift q ρ=q^2 := by
  have E := (actual_shift_drift 0 q ρ).symm
  change invariantDrift q ρ = _ at E
  rw [E,FA1F.normalized_front_mass _ _ _ _ (actualR_normalized 0 ρ)]
  have Hm : (∑ u : FiniteState 0, FA1F.mass (actualT 0 ρ) u)=q := by
    have EZ (u : FiniteState 0) : FA1F.mass (actualT 0 ρ) u=q := by
      unfold FA1F.mass actualT
      rw [prefixLaw_cons_mass,zero_bulk_implies_product_prefix hq hQ ρ hρ H,
        prefixReference_cons_true]
      simp [prefixReference]
    simp_rw [EZ]
    simp
  rw [Hm]
  ring

#print axioms zero_bulk_one_implies_drift_q_sq
end FA1FFront
