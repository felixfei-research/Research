import FA1FFrontEntropyBalance
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace FA1FFront

def setBit {m : ℕ} (i : Fin (m+1)) (b : Bool) (u : FiniteState m) : FiniteState (m+1) :=
  @Fin.insertNth m (fun _ => Bool) i b u

lemma setBit_apply_same {m : ℕ} (i : Fin (m+1)) (b : Bool) (u : FiniteState m) :
    setBit i b u i=b := @Fin.insertNth_apply_same m (fun _ => Bool) i b u

lemma setBit_apply_succAbove {m : ℕ} (i : Fin (m+1)) (b : Bool) (u : FiniteState m) (j : Fin m) :
    setBit i b u (i.succAbove j)=u j := @Fin.insertNth_apply_succAbove m (fun _ => Bool) i b u j

lemma setBit_apply_other {m : ℕ} (i : Fin (m+1)) (u : FiniteState m) {j : Fin (m+1)}
    (h : j≠i) : setBit i false u j = setBit i true u j := by
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq h
  simp only [setBit_apply_succAbove]

def insideLegal {m : ℕ} (i : Fin (m+1)) (u : FiniteState m) : Bool :=
  legal (extendState (m+1) (setBit i false u)) i.val

lemma insideLegal_true {m : ℕ} (i : Fin (m+1)) (u : FiniteState m) :
    legal (extendState (m+1) (setBit i true u)) i.val = insideLegal i u := by
  have hh (j : ℕ) (hj : j≠i.val) :
      extendState (m+1) (setBit i true u) j = extendState (m+1) (setBit i false u) j := by
    by_cases H : j < m+1
    · simpa [extendState,H] using (setBit_apply_other i u (j:=⟨j,H⟩)
        (fun E => hj (congrArg Fin.val E))).symm
    · simp [extendState,H]
  cases h0 : i.val with
  | zero => simp [insideLegal,h0,legal]
  | succ n =>
      have Hn : n+1-1 ≠ i.val := by omega
      have Hs : n+1+1 ≠ i.val := by omega
      unfold insideLegal
      simp only [legal,h0]
      rw [hh _ Hn,hh _ Hs]

lemma update_setBit {m : ℕ} (i : Fin (m+1)) (u : FiniteState m) (s b : Bool) :
    Function.update (setBit i s u) i b = setBit i b u := by
  funext j
  refine Fin.succAboveCases i ?_ (fun k => ?_) j
  · simp [setBit_apply_same]
  · rw [Function.update_of_ne (Fin.succAbove_ne i k),setBit_apply_succAbove,setBit_apply_succAbove]

lemma actual_interior_prefix {m : ℕ} (i : Fin (m+1)) (hi : i.val<m) (q : ℝ)
    (ρ : Measure State) :
    prefixObservable (m+1) (localEntropy (m+1) i.val q ρ) := by
  intro x y H
  have hlegal : legal x i.val = legal y i.val := by
    unfold legal
    rw [H _ (by omega : i.val-1<m+1),H _ (by omega : i.val+1<m+1)]
  have hfa := prefixLogLikelihood_prefix (m+1) q ρ
  have hℓ (s : Bool) :
      prefixLogLikelihood (m+1) q ρ (legalRefresh x i.val s) =
        prefixLogLikelihood (m+1) q ρ (legalRefresh y i.val s) := by
    apply hfa
    intro j hj
    simp only [legalRefresh,hlegal,H j hj]
  unfold localEntropy
  rw [hlegal,hℓ true,hℓ false,hfa x y H]

lemma restrict_refresh_inside {m : ℕ} (i : Fin (m+1)) (u : FiniteState m) (s b : Bool)
    (h : legal (extendState (m+1) (setBit i s u)) i.val = true) :
    restrictState (m+1) (legalRefresh (extendState (m+1) (setBit i s u)) i.val b) =
      setBit i b u := by
  rw [← update_setBit i u s b]
  funext j
  by_cases H : j=i
  · subst j; simp [restrictState,legalRefresh,h]
  · have hn : j.val≠i.val := fun E => H (Fin.ext E)
    simp [restrictState,legalRefresh,h,H,hn,extendState,j.isLt]

lemma law_reference_setBit {m : ℕ} (i : Fin (m+1)) (u : FiniteState m) (s : Bool) (q : ℝ) :
    prefixReference q (setBit i s u)=proposalWeight q s * prefixReference q u := by
  unfold prefixReference
  rw [Fin.prod_univ_succAbove _ i]
  simp only [setBit_apply_same,setBit_apply_succAbove]

def trueInteriorDissipation {m : ℕ} (i : Fin (m+1)) (q : ℝ) (ρ : Measure State) : ℝ :=
  ∑ u : FiniteState m,
    if insideLegal i u then
      let a := q*prefixLaw ρ (setBit i false u)
      let b := (1-q)*prefixLaw ρ (setBit i true u)
      (a-b)*Real.log (a/b)
    else 0

lemma sum_setBit {m : ℕ} (i : Fin (m+1)) (f : FiniteState (m+1) → ℝ) :
    (∑ v, f v) = ∑ s : Bool, ∑ u : FiniteState m, f (setBit i s u) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.insertNthEquiv (fun _ => Bool) i)
    (fun p => f (setBit i p.1 p.2)) f (fun _ => rfl)).symm

theorem trueInteriorDissipation_exact {m : ℕ} (i : Fin (m+1)) (hi : i.val<m)
    {q : ℝ} (hq : 0<q) (hQ : q<1)
    (ρ : Measure State) [IsProbabilityMeasure ρ] (hρ : StationaryFront q ρ) :
    -(∫ x, localEntropy (m+1) i.val q ρ x ∂ρ)=trueInteriorDissipation i q ρ := by
  let f := fun v : FiniteState (m+1) => localEntropy (m+1) i.val q ρ (extendState (m+1) v)
  have E (x : State) : localEntropy (m+1) i.val q ρ x = f (restrictState (m+1) x) :=
    (actual_interior_prefix i hi q ρ _ _ (fun _ hj => extend_restrict_eq x hj)).symm
  simp_rw [E]
  rw [prefix_integral_exact,sum_setBit i,Fintype.sum_bool,← Finset.sum_add_distrib,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro u _
  dsimp only [f,trueInteriorDissipation]
  unfold localEntropy
  rw [insideLegal_true]
  by_cases H : insideLegal i u = true
  · have Hf : legal (extendState (m+1) (setBit i false u)) i.val = true := H
    have Ht : legal (extendState (m+1) (setBit i true u)) i.val = true := (insideLegal_true i u).trans H
    simp only [H,Hf,↓reduceIte,prefixLogLikelihood,restrict_refresh_inside i u true true Ht,
      restrict_refresh_inside i u true false Ht,restrict_refresh_inside i u false true Hf,
      restrict_refresh_inside i u false false Hf,restrict_extend,law_reference_setBit]
    have hμ := prefixReference_pos hq hQ u
    have hp := sub_pos.mpr hQ
    have ht := prefixLaw_pos (m+1) hq hQ ρ hρ (setBit i true u)
    have hf := prefixLaw_pos (m+1) hq hQ ρ hρ (setBit i false u)
    simp only [proposalWeight,if_true,Bool.false_eq_true,if_false]
    rw [Real.log_div ht.ne' (mul_ne_zero hq.ne' hμ.ne'),
      Real.log_div hf.ne' (mul_ne_zero hp.ne' hμ.ne'),
      Real.log_div (mul_ne_zero hq.ne' hf.ne') (mul_ne_zero hp.ne' ht.ne'),
      Real.log_mul hq.ne' hμ.ne',Real.log_mul hp.ne' hμ.ne',Real.log_mul hp.ne' ht.ne',
      Real.log_mul hq.ne' hf.ne']
    ring
  · simp [H,show ¬ legal (extendState (m+1) (setBit i false u)) i.val = true from H]

#print axioms trueInteriorDissipation_exact
end FA1FFront
