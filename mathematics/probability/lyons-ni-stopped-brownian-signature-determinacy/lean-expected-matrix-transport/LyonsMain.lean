import LyonsTaylor
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology InnerProductSpace Matrix.Norms.Operator
noncomputable section
namespace LyonsTransport

theorem wordCoeff_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d k : ℕ}
    (q : Ω → List (Fin d) → ℝ) (hq : ∀ w, Integrable (fun ω => q ω w) μ)
    (hs : ∀ᵐ ω ∂μ, SignatureShuffle.GroupLike (q ω))
    (B : Fin d → Mat k) (a b : Fin (k+1)) (n : ℕ) :
    (fun ω => (∑ w : Fin n → Fin d,
      wordMatrix B (List.ofFn w) a b • wordLp q hq hs (List.ofFn w)) ω)
      =ᵐ[μ] fun ω => matrixCoeff B a b (q ω) n := by
  classical
  unfold matrixCoeff
  induction (Finset.univ : Finset (Fin n → Fin d)) using Finset.induction_on with
  | empty =>
    simpa using (Lp.coeFn_zero (E:=ℂ) (p:=(2:ℝ≥0∞)) (μ:=μ))
  | @insert w s hw ih =>
    simp only [Finset.sum_insert hw]
    let C := wordMatrix B (List.ofFn w) a b
    let L := wordLp q hq hs (List.ofFn w)
    filter_upwards [Lp.coeFn_add (C • L) (∑ v ∈ s, wordMatrix B (List.ofFn v) a b •
       wordLp q hq hs (List.ofFn v)), Lp.coeFn_smul C L,
       (word_memLp q hq hs (List.ofFn w)).coeFn_toLp, ih] with ω ha hb hc hd
    change ((C • L) + _) ω = _
    change L ω = _ at hc
    rw [ha,Pi.add_apply,hb,Pi.smul_apply,hc, hd]
    rfl

/-- Equality of actual finite matrix signature develops, entry by entry, on the
common strip of the reference development. The only analytic hypothesis about the
competitor is membership in the same entire signature space, sample by sample. -/
theorem arbitrary_competitor_matrix_transform {Ω Θ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Θ] {μ : Measure Ω} {ν : Measure Θ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {d k : ℕ} (B : Fin d → Mat k) (a b : Fin (k+1))
    (q : Ω → List (Fin d) → ℝ) (t : Θ → List (Fin d) → ℝ)
    (hq : ∀ w, Integrable (fun ω => q ω w) μ)
    (ht : ∀ w, Integrable (fun ω => t ω w) ν)
    (hqs : ∀ᵐ ω ∂μ, SignatureShuffle.GroupLike (q ω))
    (hts : ∀ᵐ ω ∂ν, SignatureShuffle.GroupLike (t ω))
    (hqe : ∀ᵐ ω ∂μ, entireWords (q ω)) (hte : ∀ᵐ ω ∂ν, entireWords (t ω))
    (hm : ∀ w, (∫ ω, q ω w ∂μ) = ∫ ω, t ω w ∂ν)
    (D : Set ℂ) (ho : IsOpen D) (hc : IsPreconnected D) (h0 : (0:ℂ) ∈ D)
    (F : ℂ → L2 Ω μ) (hF : AnalyticOnNhd ℂ F D)
    (hrep : ∀ z ∈ D, (fun ω => F z ω) =ᵐ[μ] fun ω => matrixDev B a b (q ω) z) :
    ∀ z ∈ D, (∫ ω, matrixDev B a b (q ω) z ∂μ) = ∫ ω, matrixDev B a b (t ω) z ∂ν := by
  classical
  let u := wordLp q hq hqs
  let v := wordLp t ht hts
  let U (w : List (Fin d)) : closedPair u v :=
    ⟨(u w,v w), Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self w))⟩
  let p (n : ℕ) : closedPair u v :=
    ∑ w : Fin n → Fin d, wordMatrix B (List.ofFn w) a b • U (List.ofFn w)
  have hp₁ (n : ℕ) : (p n).val.1 =
      ∑ w : Fin n → Fin d, wordMatrix B (List.ofFn w) a b • u (List.ofFn w) := by
    simp [p,U]
    exact map_sum (LinearMap.fst ℂ _ _) _ _
  have hp₂ (n : ℕ) : (p n).val.2 =
      ∑ w : Fin n → Fin d, wordMatrix B (List.ofFn w) a b • v (List.ofFn w) := by
    simp [p,U]
    exact map_sum (LinearMap.snd ℂ _ _) _ _
  have hg a b : ⟪u a,u b⟫_ℂ = ⟪v a,v b⟫_ℂ := by
    rw [word_gram,word_gram]
    simp_rw [hm]
  obtain ⟨r,hr,hp,hsum⟩ := source_taylor_coefficients F D ho h0 (hF 0 h0)
    (fun ω n => matrixCoeff B a b (q ω) n)
    (hqe.mono fun ω hw r => matrix_coeff_summable B a b (q ω) hw r)
    (fun n => (p n).val.1)
    (fun n => by
      change (fun ω => (p n).val.1 ω) =ᵐ[μ] _
      rw [hp₁]; exact wordCoeff_ae q hq hqs B a b n) hrep
  refine paired_transform u v hg [] (wordLp_empty q hq hqs) (wordLp_empty t ht hts)
    D ho hc h0 F hF _ _ hrep
    (hte.mono fun ω he z _ => entire_matrixDev B a b (t ω) he z) r hr p ?_ hsum ?_
  · have hn (n : ℕ) : ‖(p n).val.1‖ = ‖p n‖ := (pairFst u v hg).norm_map _
    simpa only [hn] using hp
  · have hh : ∀ᵐ ω ∂ν, ∀ n, (p n).val.2 ω = matrixCoeff B a b (t ω) n := by
      exact ae_all_iff.mpr fun n => by rw [hp₂]; exact wordCoeff_ae t ht hts B a b n
    filter_upwards [hh] with ω hw z _
    simp_rw [hw, matrixDev]

#print axioms arbitrary_competitor_matrix_transform
