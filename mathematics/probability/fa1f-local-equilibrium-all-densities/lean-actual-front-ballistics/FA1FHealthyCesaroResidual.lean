import FA1FHealthyMarkerPair
open Filter MeasureTheory
open scoped Topology BigOperators
noncomputable section
namespace FA1FFront

def markerLocalCesaro (M l : ℕ) (q : ℝ) : FrontContinuumObs :=
  ((M:ℝ)⁻¹) • ∑ i ∈ Finset.range M, markerLocalObs i l q

lemma markerLocalCesaro_apply (M l : ℕ) (q : ℝ) (x : State) :
    markerLocalCesaro M l q x = (∑ i ∈ Finset.range M,markerLocal (i+1) l q x)/M := by
  unfold markerLocalCesaro
  simp only [BoundedContinuousFunction.smul_apply,smul_eq_mul,div_eq_mul_inv]
  rw [BoundedContinuousFunction.sum_apply]
  exact mul_comm _ _

private lemma badJ_card_le (M i J L : ℕ) :
    ((Finset.range M).filter (fun j => j<J ∨ j∈Finset.Icc (i-L) (i+L))).card ≤ J+(2*L+1) := by
  classical
  have H : (Finset.range M).filter (fun j => j<J ∨ j∈Finset.Icc (i-L) (i+L)) ⊆
      Finset.range J ∪ Finset.Icc (i-L) (i+L) := by
    intro j hj
    obtain h|h := (Finset.mem_filter.mp hj).2
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_range.mpr h))
    · exact Finset.mem_union.mpr (Or.inr h)
  refine (Finset.card_le_card H).trans ((Finset.card_union_le _ _).trans ?_)
  rw [Finset.card_range,Nat.card_Icc]
  omega

lemma markerLocalCorr_row_bound (l : ℕ) {q : ℝ}
    (hq : 0<q) (hQ : q<1) (ρ : Measure State) [IsProbabilityMeasure ρ] (hρ : StationaryFront q ρ)
    {ε : ℝ} (hε : 0<ε) :
    ∃ J : ℕ, ∀ M i : ℕ,
      (∑ j ∈ Finset.range M, |markerLocalCorr i j l q ρ|) ≤
        (M:ℝ)*ε+(l:ℝ)^2*(J+(2*(l+2)+1):ℕ) := by
  classical
  obtain ⟨J,HJ⟩ := actual_healthy_local_correlations_decay l hq hQ ρ hρ hε
  refine ⟨J,fun M i=>?_⟩
  let L := l+2
  let D (j : ℕ) : Prop := j<J ∨ j∈Finset.Icc (i-L) (i+L)
  have H (j : ℕ) : |markerLocalCorr i j l q ρ|≤ε+(l:ℝ)^2*(if D j then 1 else 0) := by
    by_cases H : D j
    · simpa only [if_pos H,mul_one] using
        (markerLocalCorr_abs_le i j l hq.le hQ.le ρ).trans (le_add_of_nonneg_left hε.le)
    · have hj : J≤j := le_of_not_gt (fun x=>H (Or.inl x))
      have hm : ¬j∈Finset.Icc (i-L) (i+L) := fun x=>H (Or.inr x)
      rw [Finset.mem_Icc] at hm
      have Hcases : i+l+2 ≤ j ∨ j+l+2 ≤ i := by dsimp [L] at hm; omega
      simpa [H] using (HJ i j hj Hcases).le
  calc
    _ ≤ ∑ j ∈ Finset.range M, (ε+(l:ℝ)^2*(if D j then 1 else 0)) :=
      Finset.sum_le_sum (fun j _=>H j)
    _ = (M:ℝ)*ε+(l:ℝ)^2*((Finset.range M).filter D).card := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
        Finset.sum_boole]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (by simpa only [D,L] using (show (↑((Finset.range M).filter (fun j => j<J ∨ j∈Finset.Icc (i-L) (i+L))).card:ℝ) ≤ ↑(J+(2*L+1):ℕ) by exact_mod_cast badJ_card_le M i J L)) (sq_nonneg _))

lemma markerLocalCesaro_square_exact (M l : ℕ) (q : ℝ) (ρ : Measure State) [IsProbabilityMeasure ρ] :
    (∫ x,(markerLocalCesaro M l q x)^2 ∂ρ) =
      ((M:ℝ)⁻¹)^2 * ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, markerLocalCorr i j l q ρ := by
  have E (x : State) : (markerLocalCesaro M l q x)^2 =
      ((M:ℝ)⁻¹)^2 * ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
        markerLocal (i+1) l q x*markerLocal (j+1) l q x := by
    rw [markerLocalCesaro_apply,pow_two,div_eq_mul_inv]
    simp_rw [← Finset.mul_sum,← Finset.sum_mul]
    ring
  simp_rw [E,integral_const_mul]
  congr 1
  have H (i : ℕ) : (∫ x,∑ j ∈ Finset.range M,
      markerLocal (i+1) l q x*markerLocal (j+1) l q x ∂ρ) =
        ∑ j ∈ Finset.range M, markerLocalCorr i j l q ρ := by
    exact integral_finset_sum _ (fun j _=>((markerLocalObs i l q)*(markerLocalObs j l q)).integrable ρ)
  have Hint (i : ℕ) : Integrable (fun x => ∑ j ∈ Finset.range M,
      markerLocal (i+1) l q x*markerLocal (j+1) l q x) ρ :=
    integrable_finset_sum _ (fun j _=>((markerLocalObs i l q)*(markerLocalObs j l q)).integrable ρ)
  rw [integral_finset_sum _ (fun i _=>Hint i)]
  simp_rw [H]

theorem markerLocalCesaro_square_tendsto (l : ℕ) {q : ℝ} (hq : 0<q) (hQ : q<1)
    (ρ : Measure State) [IsProbabilityMeasure ρ] (hρ : StationaryFront q ρ) :
    Tendsto (fun M => ∫ x,(markerLocalCesaro M l q x)^2 ∂ρ) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha=>Eventually.of_forall (fun _=>ha.trans_le
    (integral_nonneg (fun _=>sq_nonneg _))),fun ε hε=>?_⟩
  obtain ⟨J,HJ⟩ := markerLocalCorr_row_bound l hq hQ ρ hρ (show 0<ε/2 by linarith)
  let C : ℝ := (l:ℝ)^2*(J+(2*(l+2)+1):ℕ)
  have HT : Tendsto (fun M : ℕ => C*(M:ℝ)⁻¹) atTop (𝓝 0) :=
    by simpa using tendsto_inverse_atTop_nhds_zero_nat.const_mul C
  filter_upwards [HT.eventually_lt_const (show 0<ε/2 by linarith),eventually_ge_atTop (1:ℕ)] with M hM hM0
  have hn : (M:ℝ)≠0 := by exact_mod_cast (show M≠0 by omega)
  rw [markerLocalCesaro_square_exact]
  have H : (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, markerLocalCorr i j l q ρ) ≤
      (M:ℝ)*((M:ℝ)*(ε/2)+C) := by
    calc
      _ ≤ ∑ i ∈ Finset.range M, ((M:ℝ)*(ε/2)+C) := by
        apply Finset.sum_le_sum
        intro i _
        exact (Finset.sum_le_sum (fun j _=>le_abs_self (markerLocalCorr i j l q ρ))).trans (HJ M i)
      _ = _ := by simp [mul_add]
  refine (mul_le_mul_of_nonneg_left H (sq_nonneg _)).trans_lt ?_
  rw [show ((M:ℝ)⁻¹)^2*((M:ℝ)*((M:ℝ)*(ε/2)+C))=ε/2+C*(M:ℝ)⁻¹ by field_simp]
  linarith only [hM]

#print axioms markerLocalCesaro_square_tendsto

lemma markerLocalCesaro_abs_tendsto (l : ℕ) {q : ℝ} (hq : 0<q) (hQ : q<1)
    (ρ : Measure State) [IsProbabilityMeasure ρ] (hρ : StationaryFront q ρ) :
    Tendsto (fun M => obsL1 ρ (markerLocalCesaro M l q)) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha=>Eventually.of_forall (fun _=>ha.trans_le
    (integral_nonneg (fun _=>abs_nonneg _))),fun ε hε=>?_⟩
  have H := markerLocalCesaro_square_tendsto l hq hQ ρ hρ
  filter_upwards [H.eventually_lt_const (by positivity : 0<ε^2)] with M hM
  let f := markerLocalCesaro M l q
  have Hx (x : State) : |f x|≤ε/2+(f x)^2/(2*ε) := by
    have E : |f x| * (2*ε) ≤ (ε/2+(f x)^2/(2*ε))*(2*ε) := by
      rw [add_mul,div_mul_cancel₀ _ (by positivity : (2*ε:ℝ)≠0)]
      by_cases hf : 0≤f x
      · rw [abs_of_nonneg hf]; nlinarith [sq_nonneg (f x-ε)]
      · rw [abs_of_neg (lt_of_not_ge hf)]; nlinarith [sq_nonneg (f x+ε)]
    exact le_of_mul_le_mul_right E (by positivity)
  have Hf : Integrable (fun x=>(f x)^2/(2*ε)) ρ := by
    simp_rw [pow_two,div_eq_mul_inv,mul_comm _ ((2*ε)⁻¹)]
    exact ((f*f).integrable ρ).const_mul _
  have HA := integral_mono ((obsAbs f).integrable ρ) ((integrable_const (ε/2)).add Hf) Hx
  change obsL1 ρ f ≤ ∫ x,ε/2+(f x)^2/(2*ε) ∂ρ at HA
  rw [integral_add (integrable_const _) Hf,integral_const,integral_div,
    measureReal_univ_eq_one,one_smul] at HA
  have HL : (∫ x,(f x)^2 ∂ρ)/(2*ε)<ε/2 := by
    apply (div_lt_iff₀ (show 0<2*ε by positivity)).mpr
    nlinarith only [hM]
  exact HA.trans_lt (by linarith only [HL])

lemma refreshTerm_healthy_marker_sum (M l i : ℕ) (q : ℝ) (x : State) :
    refreshTerm q (healthyMarkerObs M l) x i =
      (∑ j ∈ Finset.range M, refreshTerm q (healthyAfter (j+1) l) x i)/M := by
  unfold refreshTerm
  split
  · change q*((healthyMarkerSum M l (legalRefresh x i true))/M-healthyMarkerSum M l x/M) +
      (1-q)*(healthyMarkerSum M l (legalRefresh x i false)/M-healthyMarkerSum M l x/M) = _
    unfold healthyMarkerSum
    simp only [‹legal x i=true›,↓reduceIte,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib]
    ring
  · simp [‹¬legal x i=true›]

theorem actual_healthy_marker_generator_split (M l : ℕ) (q : ℝ) (x : State) :
    frontGenerator (M+l) q (healthyMarkerObs M l) x =
      markerLocalCesaro M l q x + frontShiftPart q (healthyMarkerObs M l) x := by
  unfold frontGenerator frontShiftPart
  rw [add_assoc]
  congr 1
  change (∑ i ∈ Finset.range (M+l), refreshTerm q (healthyMarkerObs M l) x i)=_
  simp_rw [refreshTerm_healthy_marker_sum,div_eq_mul_inv,← Finset.sum_mul]
  rw [Finset.sum_comm]
  have E (j : ℕ) (h : j∈Finset.range M) :
      (∑ i ∈ Finset.range (M+l), refreshTerm q (healthyAfter (j+1) l) x i)=markerLocal (j+1) l q x :=
    markerLocal_exact _ _ _ (by have := Finset.mem_range.mp h; omega) q x
  rw [Finset.sum_congr rfl E,markerLocalCesaro_apply,div_eq_mul_inv]

/-- The exact Cesàro healthy markers from the original extremal-law proof
are approximate stationary weights: the actual generator L¹ norm vanishes. -/
theorem actual_healthy_marker_generator_residual (l : ℕ) {q : ℝ} (hq : 0<q) (hQ : q<1)
    (ρ : Measure State) [IsProbabilityMeasure ρ] (hρ : StationaryFront q ρ) :
    Tendsto (fun M => ∫ x,|frontGenerator (M+l) q (healthyMarkerObs M l) x| ∂ρ) atTop (𝓝 0) := by
  have HT := markerLocalCesaro_abs_tendsto l hq hQ ρ hρ
  have HT' : Tendsto (fun M : ℕ=>1/(M:ℝ)) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inverse_atTop_nhds_zero_nat
  have Htot : Tendsto (fun M=>obsL1 ρ (markerLocalCesaro M l q)+1/(M:ℝ)) atTop (𝓝 0) := by
    simpa using HT.add HT'
  apply squeeze_zero' (Eventually.of_forall (fun M=>integral_nonneg (fun x=>abs_nonneg _))) _ Htot
  filter_upwards [eventually_ge_atTop (1:ℕ)] with M hM
  let f := BoundedContinuousFunction.mkOfCompact ⟨frontGenerator (M+l) q (healthyMarkerObs M l),
    continuous_of_prefixObservable (frontGenerator_prefix (M+l) q _ (healthyMarkerCesaro_prefix M l))⟩
  have H := integral_mono ((obsAbs f).integrable ρ)
    (((obsAbs (markerLocalCesaro M l q)).integrable ρ).add (integrable_const (1/(M:ℝ)))) (fun x=>by
      change |frontGenerator (M+l) q (healthyMarkerObs M l) x| ≤ |markerLocalCesaro M l q x|+1/(M:ℝ)
      rw [actual_healthy_marker_generator_split]
      exact (abs_add_le _ _).trans (add_le_add le_rfl
        (actual_healthy_cesaro_shift_bound hq.le hQ.le M l (by omega) x)))
  change _ ≤ ∫ x,(obsAbs (markerLocalCesaro M l q)) x+1/(M:ℝ) ∂ρ at H
  rw [integral_add ((obsAbs (markerLocalCesaro M l q)).integrable ρ) (integrable_const _),
    integral_const,measureReal_univ_eq_one,one_smul] at H
  exact H

#print axioms actual_healthy_marker_generator_residual
end FA1FFront
