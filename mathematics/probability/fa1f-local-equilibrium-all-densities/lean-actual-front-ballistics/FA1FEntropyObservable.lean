import FA1FRemotePredictableEntropy
open Filter MeasureTheory
open scoped Topology BigOperators
noncomputable section
namespace FA1FFront

lemma entropyPair_div_scale {q a b M : ℝ} (hq : 0<q) (hQ : q<1)
    (ha : 0<a) (hb : 0<b) (hm : 0<M) :
    M*entropyPair q (a/M) (b/M)=entropyPair q a b := by
  rw [entropyPair_exact hq hQ (div_pos ha hm) (div_pos hb hm),entropyPair_exact hq hQ ha hb]
  rw [← add_div,show a/M/((a+b)/M)=a/(a+b) by field_simp,
    show b/M/((a+b)/M)=b/(a+b) by field_simp]
  rw [← mul_assoc, mul_div_cancel₀ _ hm.ne']

lemma exact_entropyIncrement_pair {U : Type*} [Fintype U] {q : ℝ} (hq : 0<q) (hQ : q<1)
    (R : U → Bool → ℝ) (hR : ∀ u s, 0<R u s) :
    FA1F.entropyIncrement R (proposalWeight q) =
      ∑ u, entropyPair q (R u true) (R u false) := by
  unfold FA1F.entropyIncrement
  apply Finset.sum_congr rfl
  intro u _
  unfold FA1F.KL FA1F.cond FA1F.mass
  simp only [Fintype.sum_bool,proposalWeight,if_true,Bool.false_eq_true,if_false]
  exact (entropyPair_exact hq hQ (hR u true) (hR u false)).symm

lemma append_snoc_right {j l : ℕ} (a : FiniteState j) (u : FiniteState l) (s : Bool) :
    Fin.append (m:=j) (n:=l+1) a (Fin.snoc u s) = Fin.snoc (Fin.append a u) s := by
  funext i
  refine Fin.lastCases ?_ (fun h => ?_) i
  · change _ = (@Fin.snoc (j+l) (fun _=>Bool) (Fin.append a u) s) (Fin.last (j+l))
    rw [Fin.snoc_last]
    change Fin.append (m:=j) (n:=l+1) a (Fin.snoc u s) (Fin.last (j+l)) = s
    rw [show Fin.last (j+l) = Fin.natAdd j (Fin.last l) from rfl,
      Fin.append_right,Fin.snoc_last]
  · rw [Fin.snoc_castSucc]
    refine Fin.addCases (m:=j) (n:=l) (fun x => ?_) (fun y => ?_) h
    · rw [show (Fin.castAdd l x).castSucc = Fin.castAdd (l+1) x from rfl,
        Fin.append_left,Fin.append_left]
    · rw [show (Fin.natAdd j y).castSucc = Fin.natAdd j y.castSucc from rfl,
        Fin.append_right,Fin.append_right,Fin.snoc_castSucc]

/-- The actual full-prefix entropy increment in (1) is the mean of these
conditional block last-bit entropy observables, for every split j,l. -/
theorem actual_entropyIncrement_remote_exact (j l : ℕ) {q : ℝ}
    (hq : 0<q) (hQ : q<1) (ρ : Measure State) [IsProbabilityMeasure ρ] (hρ : StationaryFront q ρ) :
    FA1F.entropyIncrement (actualR (j+l) ρ) (proposalWeight q) =
      ∑ a : FiniteState j, prefixLaw ρ a * lastBitEntropy (l:=l) q
        (remoteConditional ρ a) := by
  rw [exact_entropyIncrement_pair hq hQ (actualR (j+l) ρ) (fun _ _=>prefixLaw_pos _ hq hQ ρ hρ _),
    sum_appendChart (j:=j) (l:=l)]
  unfold lastBitEntropy
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro u _
  unfold remoteConditional actualR
  rw [append_snoc_right,append_snoc_right,entropyPair_div_scale hq hQ
    (prefixLaw_pos _ hq hQ ρ hρ _) (prefixLaw_pos _ hq hQ ρ hρ _) (prefixLaw_pos _ hq hQ ρ hρ _)]

#print axioms actual_entropyIncrement_remote_exact

lemma cons_snoc_commute {m : ℕ} (b r : Bool) (u : FiniteState m) :
    @Fin.cons (m+1) (fun _=>Bool) b (@Fin.snoc m (fun _=>Bool) u r) =
    @Fin.snoc (m+1) (fun _=>Bool) (@Fin.cons m (fun _=>Bool) b u) r := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · refine Fin.lastCases ?_ (fun k => ?_) j
    · simp
    · rw [Fin.cons_succ,Fin.snoc_castSucc,
        show k.castSucc.succ=k.succ.castSucc from rfl,Fin.snoc_castSucc,Fin.cons_succ]

def firstVacancyWeight {m : ℕ} (v : FiniteState (m+1)) : ℝ := if v 0 then 1 else 0

def weightedActualEntropy (m : ℕ) (q : ℝ) (ρ : Measure State) : ℝ :=
  ∑ v : FiniteState (m+1), firstVacancyWeight v *
    entropyPair q (prefixLaw ρ (Fin.snoc v true)) (prefixLaw ρ (Fin.snoc v false))

theorem actualT_entropy_eq_weighted (m : ℕ) {q : ℝ} (hq : 0<q) (hQ : q<1)
    (ρ : Measure State) [IsProbabilityMeasure ρ] (hρ : StationaryFront q ρ) :
    FA1F.entropyIncrement (actualT m ρ) (proposalWeight q) = weightedActualEntropy m q ρ := by
  rw [exact_entropyIncrement_pair hq hQ (actualT m ρ) (fun _ _=>prefixLaw_pos _ hq hQ ρ hρ _)]
  unfold weightedActualEntropy firstVacancyWeight
  rw [sum_headChart,Fintype.sum_bool]
  simp only [Fin.cons_zero,if_true,Bool.false_eq_true,if_false,one_mul,zero_mul,Finset.sum_const_zero,add_zero]
  unfold actualT
  simp_rw [cons_snoc_commute]


#print axioms actualT_entropy_eq_weighted

def firstPrefixWeight {j : ℕ} (a : FiniteState j) : ℝ :=
  if extendState j a 0 then 1 else 0

lemma firstPrefixWeight_append {j l : ℕ} (hj : 0<j) (a : FiniteState j) (u : FiniteState l) :
    firstPrefixWeight (Fin.append a u)=firstPrefixWeight a := by
  unfold firstPrefixWeight extendState
  have H : 0<j+l := by omega
  rw [dif_pos H,dif_pos hj]
  have E : (Fin.mk 0 H)=(Fin.castAdd l (⟨0,hj⟩ : Fin j)) := rfl
  rw [E,Fin.append_left]

def fullWeightedEntropy (m : ℕ) (q : ℝ) (ρ : Measure State) : ℝ :=
  ∑ v : FiniteState m, firstPrefixWeight v *
    entropyPair q (prefixLaw ρ (Fin.snoc v true)) (prefixLaw ρ (Fin.snoc v false))

lemma fullWeightedEntropy_succ (m : ℕ) (q : ℝ) (ρ : Measure State) :
    fullWeightedEntropy (m+1) q ρ = weightedActualEntropy m q ρ := by
  unfold fullWeightedEntropy weightedActualEntropy
  apply Finset.sum_congr rfl
  intro v _
  unfold firstPrefixWeight firstVacancyWeight extendState
  rw [dif_pos (Nat.zero_lt_succ m)]
  rfl

theorem actual_weighted_entropyIncrement_remote_exact (j l : ℕ) (hj : 0<j) {q : ℝ}
    (hq : 0<q) (hQ : q<1) (ρ : Measure State) [IsProbabilityMeasure ρ] (hρ : StationaryFront q ρ) :
    FA1F.entropyIncrement (actualT (j+l-1) ρ) (proposalWeight q) =
      ∑ a : FiniteState j, prefixLaw ρ a * firstPrefixWeight a * lastBitEntropy (l:=l) q
        (remoteConditional ρ a) := by
  have Hj : j+l-1+1=j+l := by omega
  rw [actualT_entropy_eq_weighted _ hq hQ ρ hρ,← fullWeightedEntropy_succ,Hj]
  unfold fullWeightedEntropy
  rw [sum_appendChart (j:=j) (l:=l)]
  unfold lastBitEntropy
  simp_rw [Finset.mul_sum,firstPrefixWeight_append hj]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro u _
  unfold remoteConditional
  rw [append_snoc_right,append_snoc_right,mul_right_comm,
    entropyPair_div_scale hq hQ
    (prefixLaw_pos _ hq hQ ρ hρ _) (prefixLaw_pos _ hq hQ ρ hρ _) (prefixLaw_pos _ hq hQ ρ hρ _)]

  ring

#print axioms actual_weighted_entropyIncrement_remote_exact

def healthyAfter (j l : ℕ) (x : State) : ℝ :=
  if (fun i : Fin l=>x (j+i.val))=healthyBlock then 1 else 0

lemma healthyAfter_prefix (j l : ℕ) : prefixObservable (j+l) (healthyAfter j l) := by
  intro x y h
  have E : (fun i : Fin l=>x (j+i.val))=(fun i : Fin l=>y (j+i.val)) :=
    funext (fun i=>h _ (by have := i.isLt; omega))
  unfold healthyAfter
  rw [E]

lemma healthyAfter_expectation (j l : ℕ) (ρ : Measure State) [IsProbabilityMeasure ρ]
    (κ : FiniteState j → ℝ) :
    (∫ x,κ (restrictState j x)*healthyAfter j l x ∂ρ) =
      ∑ a : FiniteState j, prefixLaw ρ a*κ a*remoteConditional (l:=l) ρ a healthyBlock := by
  classical
  let f : FiniteState (j+l) → ℝ := fun v =>
    if rightBlock v = (healthyBlock : FiniteState l) then κ (leftPrefix v) else 0
  have E (x : State) : κ (restrictState j x)*healthyAfter j l x = f (restrictState (j+l) x) := by
    unfold f healthyAfter
    have E1 : leftPrefix (j:=j) (l:=l) (restrictState (j+l) x)=restrictState j x := rfl
    have E2 : rightBlock (j:=j) (l:=l) (restrictState (j+l) x)=
      (fun i : Fin l=>x (j+i.val)) := rfl
    rw [E1,E2]
    split <;> simp_all
  simp_rw [E]
  rw [prefix_integral_exact,sum_appendChart (j:=j) (l:=l)]
  apply Finset.sum_congr rfl
  intro a _
  have E1 (v : FiniteState l) : leftPrefix (Fin.append a v)=a := by
    funext i
    exact Fin.append_left a v i
  have E2 (v : FiniteState l) : rightBlock (j:=j) (Fin.append a v)=v := by
    funext i
    exact Fin.append_right a v i
  dsimp only [f]
  simp_rw [E1,E2,mul_ite,mul_zero]
  rw [Finset.sum_ite_eq',if_pos (Finset.mem_univ _)]
  unfold remoteConditional
  by_cases h : prefixLaw ρ a=0
  · have Hz := prefixLaw_append_le ρ a (healthyBlock : FiniteState l)
    rw [h] at Hz
    have E₀ : prefixLaw ρ (Fin.append a (healthyBlock : FiniteState l))=0 :=
      le_antisymm Hz ENNReal.toReal_nonneg
    simp [h,E₀]
  · field_simp

#print axioms healthyAfter_expectation

/-- Exact two-scale entropy replacement: first move each fixed block away,
then take its length large. Holds with any bounded weight from the true past,
including both the constant weight and the actual first vacancy bit. -/
theorem actual_remote_entropy_healthy_approximation {q : ℝ} (hq : 0<q) (hQ : q<1)
    (ρ : Measure State) [IsProbabilityMeasure ρ] (hρ : StationaryFront q ρ)
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ l : ℕ in atTop, ∀ᶠ j : ℕ in atTop,
      ∀ κ : FiniteState j → ℝ, (∀ a,|κ a|≤1) →
        |(∑ a : FiniteState j, prefixLaw ρ a*κ a*lastBitEntropy (l:=l) q
          (remoteConditional ρ a)) -
        FA1F.theta (1-q)*(∫ x,κ (restrictState j x)*healthyAfter j (l+1) x ∂ρ)| < ε := by
  filter_upwards [mixture_lastBitEntropy_uniform hq hQ (show 0<ε/2 by linarith)] with l hl
  have H := actual_remote_entropy_replacement_tendsto l hq hQ ρ hρ
  filter_upwards [H.eventually_lt_const (show 0<ε/2 by linarith)] with j hj κ hκ
  rw [healthyAfter_expectation,Finset.mul_sum,← Finset.sum_sub_distrib]
  let π := remoteConditional (j:=j) (l:=l+1) ρ
  have HW (a) : π a healthyBlock∈Set.Icc (0:ℝ) 1 := by
    refine ⟨(remoteConditional_pos hq hQ ρ hρ a _).le,?_⟩
    have Hn : ∑ u, π a u = 1 := remoteConditional_normalized hq hQ ρ hρ a
    rw [← Hn]
    exact Finset.single_le_sum (fun u _ => (remoteConditional_pos hq hQ ρ hρ a u).le) (Finset.mem_univ _)
  let e (a : FiniteState j) := |lastBitEntropy (l:=l) q (π a) -
      lastBitEntropy (l:=l) q (remoteMixture q (π a healthyBlock))|
  have He (a) : |lastBitEntropy (l:=l) q (π a) -
      FA1F.theta (1-q)*π a healthyBlock| ≤ e a + ε/2 := by
    have he := abs_sub_le (lastBitEntropy (l:=l) q (π a))
      (lastBitEntropy (l:=l) q (remoteMixture q (π a healthyBlock)))
      (FA1F.theta (1-q)*π a healthyBlock)
    exact he.trans (add_le_add le_rfl (hl _ (HW a)).le)
  have HT : (∑ a : FiniteState j, prefixLaw ρ a*e a) < ε/2 := hj
  have HH (a : FiniteState j) :
      |prefixLaw ρ a*κ a*lastBitEntropy (l:=l) q (π a) -
       FA1F.theta (1-q)*(prefixLaw ρ a*κ a*π a healthyBlock)| ≤
          prefixLaw ρ a*(e a+ε/2) := by
    rw [show prefixLaw ρ a*κ a*lastBitEntropy (l:=l) q (π a) -
       FA1F.theta (1-q)*(prefixLaw ρ a*κ a*π a healthyBlock) =
       prefixLaw ρ a*κ a*(lastBitEntropy (l:=l) q (π a) -
         FA1F.theta (1-q)*π a healthyBlock) by ring,abs_mul,abs_mul,
       abs_of_nonneg (show 0≤prefixLaw ρ a from ENNReal.toReal_nonneg),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    exact (mul_le_of_le_one_left (abs_nonneg _) (hκ a)).trans (He a)
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
  refine (Finset.sum_le_sum (fun a _=>HH a)).trans_lt ?_
  simp_rw [mul_add,Finset.sum_add_distrib,← Finset.sum_mul _ _ (ε/2)]
  rw [prefixLaw_sum_all,one_mul]
  linarith only [HT]

#print axioms actual_remote_entropy_healthy_approximation
end FA1FFront
