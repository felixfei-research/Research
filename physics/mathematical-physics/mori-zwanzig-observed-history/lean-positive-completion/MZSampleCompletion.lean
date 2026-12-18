import MZEmissionError

open scoped BigOperators Matrix
open MZCompletion
namespace MZSample

noncomputable def tapered {n d : ℕ} (q : Word n d → ℝ) (π f g : Labels d → ℝ) (k : ℕ) :=
  if k<n+1 then (1-(k:ℝ)/(n+1:ℝ))*finiteInputLag q π f g k else 0

noncomputable def idealReadout {n d : ℕ} (q : Word n d → ℝ) (π f g : Labels d → ℝ)
    (h t : ℝ) : ℝ := ∑' k,poissonWeight (t/h) k * tapered q π f g k

theorem ideal_difference {n d : ℕ} (q₀ q : Word n d → ℝ) (π f g : Labels d → ℝ)
    {h t E : ℝ} (hh : 0<h) (ht : 0≤t) (hE : 0≤E)
    (he : ∀ k, |finiteInputLag q₀ π f g k - finiteInputLag q π f g k|≤E) :
    |idealReadout q₀ π f g h t - idealReadout q π f g h t| ≤ E := by
  let w := poissonWeight (t/h)
  have hw (k : ℕ) : 0≤w k := by unfold w poissonWeight; positivity
  have hmass : HasSum w 1 := poisson_mass _
  have hsum (r : Word n d → ℝ) : Summable (fun k => w k * tapered r π f g k) := by
    apply summable_of_ne_finset_zero (s := Finset.range (n+1))
    intro k hk
    exact mul_eq_zero_of_right _ (if_neg (fun h => hk (Finset.mem_range.mpr h)))
  have hdk (k : ℕ) : |w k*tapered q₀ π f g k - w k*tapered q π f g k| ≤ w k*E := by
    by_cases hk : k<n+1
    · have hc : (k:ℝ) ≤ n+1 := by exact_mod_cast (show k≤n+1 by omega)
      have ht0 : 0≤1-(k:ℝ)/(n+1:ℝ) := by
        apply sub_nonneg.mpr
        apply (div_le_one (by positivity)).mpr
        exact hc
      have ht1 : 1-(k:ℝ)/(n+1:ℝ)≤1 := sub_le_self _ (by positivity)
      simp only [tapered,if_pos hk,←mul_sub,abs_mul,abs_of_nonneg (hw k),abs_of_nonneg ht0]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (he k) ht0).trans
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right ht1 hE)) (hw k)
    · simpa [tapered,hk] using mul_nonneg (hw k) hE
  have hd := (hsum q₀).sub (hsum q)
  rw [idealReadout,idealReadout,←(hsum q₀).tsum_sub (hsum q)]
  have hm := hmass.mul_right E
  have H := hd.tsum_le_tsum (fun k => (abs_le.mp (hdk k)).2) hm.summable
  have H' := hm.summable.neg.tsum_le_tsum (fun k => (abs_le.mp (hdk k)).1) hd
  rw [hm.tsum_eq,one_mul] at H
  rw [tsum_neg,hm.tsum_eq,one_mul] at H'
  exact abs_le.mpr ⟨H',H⟩

theorem finite_sample_completion {B n d : ℕ} (hB : 0<B) (π : Labels d → ℝ)
    (hπ : ∑ a,π a=1) (hπ0 : ∀ a,0<π a) (q : Word n d → ℝ) (hq0 : ∀ u,0≤q u)
    (hs : ∑ u,q u=1) (hq : ∀ i a,massAt id q i a=π a)
    (δ : ℝ) (hδ : 0<δ) (hδ₁ : δ≤1)
    (pmin : ℝ) (hp : 0<pmin) (hpmin : ∀ a,pmin≤π a) (h : ℝ) (hh : 0<h) :
    let e := confidenceRadius B ((n+1)*(d+1)+n*(d+1)^2) δ
    let Good := fun samples : Fin B → Word n d =>
      ∀ z, |empirical B (observeWord z) samples-expected q z|≤e
    iidProb B q (fun s => ¬Good s) ≤ δ ∧
    ∀ s, Good s →
      ∃ (W : Type) (iw : Fintype W) (dw : DecidableEq W) (src : W → Fin B) (p : W → ℝ),
        letI : Fintype W := iw
        letI : DecidableEq W := dw
        let Q := fun w => corrected π s (src w)
        let S := storedTick (phaseQ Q) (tick (n+1) p)
        let μ := storedMass (phaseQ Q) (phi (n+1) p)
        Fintype.card (Active (phaseQ Q)) ≤ (d+1)*(1+(n+1)*d+n*d^2)*(n+1) ∧
        (∀ t x y, 0<t → 0<transition S h t x y) ∧
        (∀ t x, ∑ y,transition S h t x y=1) ∧
        (∀ t v, (∑ x,μ x*(transition S h t *ᵥ v) x) = ∑ x,μ x*v x) ∧
        (∀ a, (∑ x,if x.val.2=a then μ x else 0)=π a) ∧
        ∀ t f g, 0≤t → Centered π f → Centered π g →
          (∑ a,π a*f a^2)≤1 → (∑ a,π a*g a^2)≤1 →
          |storedCorr p Q (transition S h t) f g-idealReadout q π f g h t| ≤
            (d+1:ℝ)*(d+2)*e/pmin := by
  classical
  dsimp only
  refine ⟨?_,?_⟩
  · simpa only [not_forall,not_le,expected] using sample_word_confidence hB q hq0 hs δ hδ hδ₁
  intro s hgood
  obtain ⟨W,iw,src,p,hW,hpW,hsW,hQ0,hQ,hm,hcor⟩ :=
    compressed_corrected_lag hB π hπ (fun a => (hπ0 a).le) s
  letI : Fintype W := iw
  letI : DecidableEq W := Classical.decEq W
  let Q := fun w => corrected π s (src w)
  let S := storedTick (phaseQ Q) (tick (n+1) p)
  let μ := storedMass (phaseQ Q) (phi (n+1) p)
  refine ⟨W,iw,inferInstance,src,p,?_,?_,?_,?_,?_,?_⟩
  · have hc := Fintype.card_le_of_injective
      (show Active (phaseQ Q) → Hidden W (n+1) × Labels d from Subtype.val) Subtype.val_injective
    simp only [Fintype.card_prod,Fintype.card_fin] at hc
    calc
      _ ≤ Fintype.card W * (n+1) * (d+1) := hc
      _ ≤ (1+(n+1)*d+n*d^2)*(n+1)*(d+1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hW)
      _ = _ := by ring
  · intro t x y ht
    exact transition_positive_generic S hh ht x y
      (fun k => storedTick_pow_nonneg (Q := phaseQ Q) (fun j => hQ0 j.1 j.2)
        (fun j => hQ j.1 j.2) p (fun w => (hpW w).le) k x y)
      (storedTick_pow_pos (Q := phaseQ Q) (fun j => hQ0 j.1 j.2)
        (fun j => hQ j.1 j.2) p hpW hsW x y)
  · intro t x
    exact transition_row_generic S h t
      (storedTick_row (Q := phaseQ Q) (fun j => hQ0 j.1 j.2) (fun j => hQ j.1 j.2)
        _ (tick_row_one _ hsW)) x
  · intro t v
    exact transition_stationary_generic S h t μ v
      (storedTick_mass (Q := phaseQ Q) (fun j => hQ0 j.1 j.2) (fun j => hQ j.1 j.2)
        _ _ (tick_expectation _ p hsW))
  · intro a
    have hz := storedCorr_zero p Q hQ0 hQ π (fun b => indicator b a) (fun _ => 1) hm
    unfold storedCorr matrixPair at hz
    simpa [pow_zero,Matrix.one_apply,indicator,ite_mul,mul_ite] using hz
  · intro t f g ht hf hg hf₂ hg₂
    let q₀ := softWordLaw (equalWeight B) (corrected π s)
    have hc := (storedCorr_poisson p Q hQ0 hQ π f g hg hm h t).tsum_eq
    have hk (k : ℕ) : finiteInputLag (softWordLaw p Q) π f g k = finiteInputLag q₀ π f g k :=
      hcor f g hf hg k
    simp_rw [hk] at hc
    have hread : idealReadout q₀ π f g h t = storedCorr p Q (transition S h t) f g := hc
    rw [←hread]
    have he : 0≤confidenceRadius B ((n+1)*(d+1)+n*(d+1)^2) δ := Real.sqrt_nonneg _
    apply ideal_difference q₀ q π f g hh ht (by positivity)
    exact lag_error hB π f g hπ (fun a => (hπ0 a).le) q hq s he hgood pmin hp hpmin hf₂ hg₂

#print axioms finite_sample_completion
end MZSample
