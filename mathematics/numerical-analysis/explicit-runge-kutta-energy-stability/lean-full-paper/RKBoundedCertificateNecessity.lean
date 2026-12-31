import RKBoundedGramWitness
open Set Metric MeasureTheory Filter
open scoped Matrix BigOperators InnerProductSpace ContDiff Topology
namespace RKUniform
open RKCertificateDual
noncomputable section
variable {n : ℕ}
theorem bounded_smooth_witness_no_certificate (A : Tableau n) (hred : ReducedKeys A)
    (ρ : ℝ) (hρ : 0 < ρ) :
    (¬ ((∀ i, 0 ≤ A.b i) ∧ ∃ γ : Edges A → ℝ, (∀ e, 0 ≤ γ e) ∧ (certificate A ρ γ).PosSemidef)) →
      ∃ f : ℝ × EuclideanSpace ℝ (Option (Fin n)) → EuclideanSpace ℝ (Option (Fin n)),
      ∃ u : EuclideanSpace ℝ (Option (Fin n)), ‖u‖=1 ∧ (∃ M : ℝ, ∀ x, ‖f x‖≤M) ∧ ContDiff ℝ ∞ f ∧
      (∀ s x, ⟪x,f (s,x)⟫_ℝ ≤ 0) ∧
      (∀ s x y, ‖f (s,x)-f (s,y)‖ ≤ ρ*‖x-y‖) ∧
      ‖u‖ < ‖step A 0 1 u (fun s x => f (s,x))‖ := by
  classical
  intro hn
  by_contra! hs
  apply hn
  show (∀ i, 0 ≤ A.b i) ∧ ∃ γ : Edges A → ℝ, (∀ e, 0 ≤ γ e) ∧ (certificate A ρ γ).PosSemidef
  
  obtain ⟨G₀,hG₀,hStrict⟩ := strict_gram_exists_for_reduced A hred ρ hρ
  have hNo (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosSemidef)
      (hStr : ∀ e, 0 < frobenius (q A ρ e) G) (r : Fin n → ℝ) (hr : ∀ i, r i≤0) :
      2*(∑ i,A.b i*r i) - frobenius (uniformM A) G ≤ 0 := by
    by_contra! hp
    obtain ⟨f,u,hu,hfb,hfs,hSem,hL,hGrowth⟩ :=
      fixed_step_counterexample_of_strict_gram_bounded A ρ hρ 0 1 zero_lt_one G hG hStr r hr (by simpa using hp)
    exact (not_lt_of_ge (hs f u hu hfb hfs hSem (by simpa using hL))) hGrowth
  have hb (i : Fin n) : 0 ≤ A.b i := by
    by_contra! hbi
    let s : ℝ := (|frobenius (uniformM A) G₀|+1)/A.b i
    have hn : s ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by positivity) hbi.le
    let r (j : Fin n) := if j=i then s else 0
    have hr (j) : r j≤0 := by dsimp [r]; split_ifs <;> simp [hn]
    have he : (∑ j,A.b j*r j) = A.b i*s := by simp [r,mul_ite]
    have hmul : A.b i*s=|frobenius (uniformM A) G₀|+1 := by
      dsimp [s]; field_simp [ne_of_lt hbi]
    have hh := hNo G₀ hG₀ hStrict r hr
    rw [he,hmul] at hh
    linarith [le_abs_self (frobenius (uniformM A) G₀),abs_nonneg (frobenius (uniformM A) G₀)]
  refine ⟨hb,certificate_from_nonnegative_gram A ρ G₀ hG₀ hStrict ?_⟩
  intro G hG hq
  by_contra! hneg
  have hlin : Continuous (fun δ : ℝ => frobenius (uniformM A) G +
    δ*frobenius (uniformM A) G₀) := by fun_prop
  have h0 : frobenius (uniformM A) G + 0*frobenius (uniformM A) G₀ < 0 := by simpa
  have ht : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0),
    frobenius (uniformM A) G+δ*frobenius (uniformM A) G₀<0 :=
    mem_nhdsWithin_of_mem_nhds (hlin.continuousAt.eventually (Iio_mem_nhds h0))
  have hb' : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0), 0<δ ∧
    frobenius (uniformM A) G+δ*frobenius (uniformM A) G₀<0 := by
    filter_upwards [self_mem_nhdsWithin,ht] with δ hd ht; exact ⟨hd,ht⟩
  obtain ⟨δ,hδ,hneg'⟩ := hb'.exists
  let G' := G + δ • G₀
  have hfrob (M : Matrix (Fin n) (Fin n) ℝ) :
      frobenius M G' = frobenius M G + δ*frobenius M G₀ := by
    unfold RKCertificateDual.frobenius G'
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,mul_add,Finset.sum_add_distrib]
    congr 1
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  have hG' : G'.PosSemidef := hG.add (hG₀.smul hδ.le)
  have hStr (e) : 0 < frobenius (q A ρ e) G' := by
    rw [hfrob]
    exact add_pos_of_nonneg_of_pos (hq e) (mul_pos hδ (hStrict e))
  have hcontr := hNo G' hG' hStr (fun _ => 0) (fun _ => le_rfl)
  simp [hfrob] at hcontr
  linarith
end
end RKUniform
#print axioms RKUniform.bounded_smooth_witness_no_certificate
