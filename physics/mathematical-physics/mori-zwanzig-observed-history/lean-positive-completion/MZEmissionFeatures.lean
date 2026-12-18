import MZSampleWords
import MZStoredLabel

open scoped BigOperators
open MZCompletion Set
namespace MZSample

variable {n d : ℕ}
abbrev Labels (d : ℕ) := Fin (d+1)

noncomputable def independentWord {n d : ℕ} (Q : Fin (n+1) → Labels d → ℝ)
    (u : Word n d) : ℝ := ∏ i,Q i (u i)

theorem independentWord_total {n d : ℕ} (Q : Fin (n+1) → Labels d → ℝ)
    (hs : ∀ i,∑ a,Q i a=1) : ∑ u,independentWord Q u=1 := by
  classical
  unfold independentWord
  simpa [hs] using (Finset.sum_prod_piFinset (Finset.univ : Finset (Labels d)) Q)

theorem independentWord_one {n d : ℕ} (Q : Fin (n+1) → Labels d → ℝ) (hs : ∀ i,∑ a,Q i a=1)
    (i : Fin (n+1)) (f : Labels d → ℝ) :
    (∑ u : Word n d,independentWord Q u*f (u i)) = emissionMean Q f i := by
  classical
  let D (j : Fin (n+1)) (a : Labels d) := if j=i then f a else 1
  have hD (u : Word n d) : ∏ j,D j (u j)=f (u i) := by
    simp [D,Finset.prod_ite_eq']
  have hprod (u : Word n d) : independentWord Q u*f (u i) = ∏ j,Q j (u j)*D j (u j) := by
    rw [Finset.prod_mul_distrib,hD]
    rfl
  simp_rw [hprod]
  have hex := Finset.sum_prod_piFinset (Finset.univ : Finset (Labels d))
    (fun j a => Q j a*D j a)
  have hg (j : Fin (n+1)) : (∑ a,Q j a*D j a) = if j=i then emissionMean Q f i else 1 := by
    by_cases h : j=i
    · subst j; simp [D,emissionMean]
    · simp [D,h,hs]
  simpa [hg,Finset.prod_ite_eq'] using hex

theorem independentWord_two {n d : ℕ} (Q : Fin (n+1) → Labels d → ℝ) (hs : ∀ i,∑ a,Q i a=1)
    (i j : Fin (n+1)) (hne : i≠j) (f g : Labels d → ℝ) :
    (∑ u : Word n d,independentWord Q u*(f (u i)*g (u j))) =
      emissionMean Q f i*emissionMean Q g j := by
  classical
  let D (k : Fin (n+1)) (a : Labels d) :=
    (if k=i then f a else 1)*(if k=j then g a else 1)
  have hD (u : Word n d) : ∏ k,D k (u k)=f (u i)*g (u j) := by
    simp only [D,Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,if_true]
  have hprod (u : Word n d) : independentWord Q u*(f (u i)*g (u j)) =
      ∏ k,Q k (u k)*D k (u k) := by
    rw [Finset.prod_mul_distrib,hD]
    rfl
  simp_rw [hprod]
  have hex := Finset.sum_prod_piFinset (Finset.univ : Finset (Labels d))
    (fun k a => Q k a*D k a)
  have hg (k : Fin (n+1)) : (∑ a,Q k a*D k a) =
      (if k=i then emissionMean Q f i else 1)*(if k=j then emissionMean Q g j else 1) := by
    by_cases hi : k=i
    · subst k; simp [D,hne,emissionMean]
    · by_cases hj : k=j
      · subst k; simp [D,Ne.symm hne,emissionMean]
      · simp [D,hi,hj,hs]
  simp only [hg,Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,if_true] at hex
  simpa only [Finset.prod_mul_distrib] using hex

noncomputable def softFeature {n d : ℕ} (π : Labels d → ℝ)
    (Q : Fin (n+1) → Labels d → ℝ) : Coord n d → ℝ
  | .inl (i,a) => emissionMean Q (mark π a) i
  | .inr (k,a,b) =>
      ∑ i : Fin (n-k.val),
        emissionMean Q (mark π a) (lowPos k i)*emissionMean Q (mark π b) (highPos k i)

theorem softFeature_verifies {n d : ℕ} (π : Labels d → ℝ)
    (Q : Fin (n+1) → Labels d → ℝ) (hs : ∀ i,∑ a,Q i a=1) :
    (∑ u : Word n d,independentWord Q u • feature π u) = softFeature π Q := by
  funext z
  rcases z with ⟨i,a⟩ | ⟨k,a,b⟩
  · simpa only [feature,softFeature,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using
      independentWord_one Q hs i (mark π a)
  · simp only [Finset.sum_apply, Pi.smul_apply,smul_eq_mul,feature,softFeature,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    exact independentWord_two Q hs (lowPos k i) (highPos k i)
      (fun h => by have := congrArg Fin.val h; simp [lowPos,highPos] at this; omega)
      (mark π a) (mark π b)

noncomputable def softWordLaw {W : Type*} [Fintype W] {n d : ℕ}
    (p : W → ℝ) (Q : W → Fin (n+1) → Labels d → ℝ) (u : Word n d) : ℝ :=
  ∑ w,p w*independentWord (Q w) u

theorem softWordLaw_total {W : Type*} [Fintype W] {n d : ℕ} (p : W → ℝ)
    (Q : W → Fin (n+1) → Labels d → ℝ) (hQ : ∀ w i,∑ a,Q w i a=1) (hp : ∑ w,p w=1) :
    ∑ u,softWordLaw p Q u=1 := by
  unfold softWordLaw
  rw [Finset.sum_comm]
  simp only [←Finset.mul_sum,independentWord_total _ (hQ _),mul_one,hp]

theorem softWordLaw_features {W : Type*} [Fintype W] {n d : ℕ} (p : W → ℝ)
    (Q : W → Fin (n+1) → Labels d → ℝ) (π : Labels d → ℝ) (hQ : ∀ w i,∑ a,Q w i a=1) :
    target (softWordLaw p Q) π = ∑ w,p w • softFeature π (Q w) := by
  simp only [target,softWordLaw,Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  rw [←softFeature_verifies π (Q w) (hQ w),Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [smul_smul]

/-- Compress the observed list only, with features computed by products
of conditional phase means. No enumeration of corrected words in this construction. -/
theorem compressed_samples {n d B : ℕ} (hB : 0<B) (π : Labels d → ℝ)
    (Q : Fin B → Fin (n+1) → Labels d → ℝ) :
    ∃ (W : Type) (inst : Fintype W) (src : W → Fin B) (p : W → ℝ),
      letI : Fintype W := inst
      Fintype.card W ≤ 1+(n+1)*d+n*d^2 ∧
      (∀ w,0<p w) ∧ (∑ w,p w=1) ∧
      (∑ w,p w • softFeature π (Q (src w))) =
        ∑ b : Fin B,(1/(B:ℝ)) • softFeature π (Q b) := by
  classical
  let A := Set.range (fun b => softFeature π (Q b))
  let s := ∑ b : Fin B,(1/(B:ℝ)) • softFeature π (Q b)
  have hb : (B:ℝ)≠0 := by exact_mod_cast hB.ne'
  have hs : s ∈ convexHull ℝ A := by
    apply (convex_convexHull ℝ A).sum_mem
    · intro x _; positivity
    · simp [hb,nsmul_eq_mul]
    · intro x _; exact subset_convexHull ℝ A (mem_range_self x)
  obtain ⟨W,hW,v,p,hr,hi,hp,hpsum,he⟩ := eq_pos_convex_span_of_mem_convexHull hs
  letI : Fintype W := hW
  have hv (w : W) : ∃ b,softFeature π (Q b)=v w := hr (mem_range_self w)
  choose src hsrc using hv
  refine ⟨W,hW,src,p,?_,hp,hpsum,?_⟩
  · have hh := hi.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    rw [Module.finrank_fintype_fun_eq_card] at hh
    refine hh.trans_eq ?_
    simp only [Coord,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    ring
  · simpa only [hsrc] using he

theorem softWordLaw_marginal {W : Type*} [Fintype W] {n d : ℕ} (p : W → ℝ)
    (Q : W → Fin (n+1) → Labels d → ℝ) (hQ : ∀ w i,∑ a,Q w i a=1) (i : Fin (n+1)) (a : Labels d) :
    massAt id (softWordLaw p Q) i a = ∑ w,p w*Q w i a := by
  simp only [massAt,id_eq,softWordLaw,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  simp only [mul_assoc,←Finset.mul_sum]
  have hh := independentWord_one (Q w) (hQ w) i (fun b => indicator b a)
  simpa only [indicator,emissionMean, mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true] using
    congrArg (fun x => p w*x) hh

theorem softWordLaw_within {W : Type*} [Fintype W] {n d : ℕ} (p : W → ℝ)
    (Q : W → Fin (n+1) → Labels d → ℝ) (hQ : ∀ w i,∑ a,Q w i a=1)
    (f g : Labels d → ℝ) (k : Fin n) :
    within id (softWordLaw p Q) f g k =
      ∑ w,p w * ∑ i : Fin (n-k.val),
        emissionMean (Q w) f (lowPos k i) * emissionMean (Q w) g (highPos k i) := by
  simp only [within,softWordLaw,id_eq,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  simp only [mul_assoc,←Finset.mul_sum]
  congr 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact independentWord_two (Q w) (hQ w) (lowPos k i) (highPos k i)
    (fun h => by have := congrArg Fin.val h; simp [lowPos,highPos] at this; omega) f g

theorem softWordLaw_appExact {n d B : ℕ} (hB : 0<B) (π : Labels d → ℝ)
    (hπ : ∑ a,π a=1) (hπ0 : ∀ a,0≤π a) (samples : Fin B → Word n d) :
    let p : Fin B → ℝ := fun _ => 1/(B:ℝ)
    let Q := corrected π samples
    (∑ w,p w=1) ∧ (∀ i a,massAt id (softWordLaw p Q) i a=π a) := by
  dsimp only
  have hBn : (B:ℝ)≠0 := by exact_mod_cast hB.ne'
  refine ⟨by simp [nsmul_eq_mul,hBn],?_⟩
  intro i a
  rw [softWordLaw_marginal _ _ (corrected_row hB π hπ samples)]
  have hm := corrected_obs_marginal hB π hπ hπ0 samples i a
  simpa [div_eq_mul_inv,Finset.mul_sum,mul_comm] using hm

theorem sample_word_confidence {n d B : ℕ} (hB : 0<B) (q : Word n d → ℝ)
    (hq : ∀ u,0≤q u) (hs : ∑ u,q u=1) (δ : ℝ) (hδ : 0<δ) (hδ₁ : δ≤1) :
    iidProb B q (fun samples => ∃ z : ObservedCoordinate n d,
      confidenceRadius B ((n+1)*(d+1)+n*(d+1)^2) δ <
        |empirical B (observeWord z) samples-∑ u,q u*observeWord z u|) ≤ δ := by
  have inst : Nonempty (ObservedCoordinate n d) := ⟨.inl (0,0)⟩
  letI := inst
  have hc : Fintype.card (ObservedCoordinate n d) = (n+1)*(d+1)+n*(d+1)^2 := by
    simp only [ObservedCoordinate,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    ring
  simpa only [hc] using finite_iid_confidence B hB q hq hs observeWord observeWord_nonneg
    observeWord_le_one δ hδ hδ₁

end MZSample
