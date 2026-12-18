import ZwartRBMJoin
open ProbabilityTheory MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace ZwartEmpty
variable {Mark Ω Ξ D : Type*} [Inhabited Mark] [MeasurableSpace Mark]
  [MeasurableSpace Ω] [MeasurableSpace Ξ] [PseudoMetricSpace D] [MeasurableSpace D] [BorelSpace D]

noncomputable def scaledQueue (r : ℕ) (Q : ℝ→ℝ) (t : ℝ) : ℝ := Q (t*(r:ℝ)^2)/(r:ℝ)
noncomputable def scaledWork (e : ℝ) (r : ℕ) (W : ℝ→ℝ) (t : ℝ) : ℝ := W (t*(r:ℝ)^2)/(e*(r:ℝ))

theorem scaled_close_of_no_SSCFailure {e δ : ℝ} (he : 0<e) {T : ℝ≥0}
    {r : ℕ} (hr : 0<r) (W Q : ℝ→ℝ) (h : ¬DiffusiveFailure e (e*δ) T r W Q) :
    ∀ t∈Icc 0 (T:ℝ),|scaledQueue r Q t-scaledWork e r W t|≤δ := by
  intro t ht
  let u := t*(r:ℝ)^2
  have hr' : 0<(r:ℝ) := by exact_mod_cast hr
  have hU : u∈Icc 0 ((T:ℝ)*(r:ℝ)^2) := ⟨mul_nonneg ht.1 (sq_nonneg _),
    mul_le_mul_of_nonneg_right ht.2 (sq_nonneg _)⟩
  have H : |W u-e*Q u|≤e*δ*r := by
    by_contra! hh
    exact h ⟨u,hU,hh⟩
  unfold scaledQueue scaledWork
  change |Q u/(r:ℝ)-W u/(e*r)|≤δ
  rw [show Q u/(r:ℝ)-W u/(e*r)=-(W u-e*Q u)/(e*r) by field_simp [he.ne',hr'.ne']; ring,
    abs_div,abs_neg,abs_of_pos (mul_pos he hr')]
  exact (div_le_iff₀ (mul_pos he hr')).2 (H.trans_eq (by ring))

theorem queue_Brownian_join_after_SSC
    (rate : ℕ→ℝ≥0) (T : ℝ≥0) (hT : 0<T) (κ : Measure Mark) [IsProbabilityMeasure κ]
    (W Q : ℕ→MarkedPath Mark→ℝ→ℝ) (code : (ℝ→ℝ)→D)
    (m moment2 β : ℝ) (hm : 0<m) (h2 : 0<moment2)
    (driver : Ξ→ℝ→ℝ) (brown : Measure Ξ)
    (hB : ∀ ξ t,0≤t→
      BddBelow ((fun s=>(-β)*s+Real.sqrt (moment2/m)*driver ξ s) '' Icc 0 t))
    (hIdentityTimeChange : ∀ (f g : ℝ→ℝ) (δ : ℝ),
      (∀ t∈Icc 0 (T:ℝ),|f t-g t|≤δ)→dist (code f) (code g)≤δ)
    (hq : ∀ r,Measurable (fun p=>code (scaledQueue r (Q r p))))
    (hw : ∀ r,Measurable (fun p=>code (scaledWork (moment2/(2*m)) r (W r p))))
    (hMeas : ∀ η>0,∀ r,MeasurableSet {p | DiffusiveFailure (moment2/(2*m)) η T r (W r p) (Q r p)})
    (hSSC : ∀ η>0,Tendsto (fun r : ℕ=>physicalMarkedLaw (T*(r:ℝ≥0)^2) (rate r) κ
      {p | DiffusiveFailure (moment2/(2*m)) η T r (W r p) (Q r p)}) atTop (𝓝 0))
    (hWorkloadFCLT : ∀ (f : D→ℝ) (L : ℝ≥0) (M : ℝ),
      LipschitzWith L f→0≤M→(∀ p,|f p|≤M)→
      Tendsto (fun r : ℕ=>∫ p,f (code (scaledWork (moment2/(2*m)) r (W r p)))
         ∂physicalMarkedLaw (T*(r:ℝ≥0)^2) (rate r) κ) atTop
        (𝓝 (∫ ξ,f (code (fun t=>if 0≤t then
          reflectedWork (fun s=>(-β)*s+Real.sqrt (moment2/m)*driver ξ s) t/(moment2/(2*m)) else 0)) ∂brown))) :
    ∀ (f : D→ℝ) (L : ℝ≥0) (M : ℝ),LipschitzWith L f→0≤M→(∀ p,|f p|≤M)→
      Tendsto (fun r : ℕ=>∫ p,f (code (scaledQueue r (Q r p)))
        ∂physicalMarkedLaw (T*(r:ℝ≥0)^2) (rate r) κ) atTop
       (𝓝 (∫ ξ,f (code (fun t=>if 0≤t then
          reflectedWork (fun s=>(-β/(moment2/(2*m)))*s+Real.sqrt (2/(moment2/(2*m)))*driver ξ s) t else 0)) ∂brown)) := by
  intro f L M hf hM hfB
  let e := moment2/(2*m)
  have he : 0<e := by unfold e; positivity
  let laws := fun r : ℕ=>physicalMarkedLaw (T*(r:ℝ≥0)^2) (rate r) κ
  have hProb : ∀ᶠ r in atTop,IsProbabilityMeasure (laws r) :=
    (eventually_gt_atTop (0:ℕ)).mono fun r hr=>
    markedLaw_probability _ _ (conditionalMarks_probability (show 0<((T*(r:ℝ≥0)^2):ℝ) by positivity) κ)
  have hClose (δ : ℝ) (hδ : 0<δ) :
      ∃ E : ℕ→Set (MarkedPath Mark),(∀ r,MeasurableSet (E r)) ∧
        Tendsto (fun n=>laws n (E n)) atTop (𝓝 0) ∧
        (∀ᶠ n in atTop,∀ p∉E n,dist (code (scaledQueue n (Q n p))) (code (scaledWork e n (W n p)))≤δ) := by
    have hη : 0<e*δ := by positivity
    refine ⟨fun r=>{p | DiffusiveFailure e (e*δ) T r (W r p) (Q r p)},hMeas (e*δ) hη,
      hSSC (e*δ) hη,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℕ)] with r hr
    intro p hp
    exact hIdentityTimeChange _ _ δ (scaled_close_of_no_SSCFailure he hr (W r p) (Q r p) hp)
  have hL := bounded_Lipschitz_join laws hProb
    (fun r p=>code (scaledQueue r (Q r p))) (fun r p=>code (scaledWork e r (W r p)))
    hq hw f hf hM hfB hClose (hWorkloadFCLT f L M hf hM hfB)
  convert hL using 2
  congr 1
  funext ξ
  congr 2
  funext t
  split_ifs with ht
  · exact (actual_RBM_scale_constants hm h2 β).2 (driver ξ) t ht (hB ξ t ht)
  · rfl

end ZwartEmpty
