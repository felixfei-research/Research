import AABPoissonRepairReplay
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl SimpleGraph
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
namespace AABFluid
open Classical

theorem exp_raw_gap_tilt {r s : ℝ} (hr : 0<r) (hs : s<r) (x : ℝ) :
    (exponentialPDF r x).toReal • Real.exp (s*x) =
      (exponentialPDF (r-s) x).toReal • (r/(r-s)) := by
  have hp := sub_pos.mpr hs
  by_cases hx : 0 ≤ x
  · rw [exponentialPDF_of_nonneg hx,exponentialPDF_of_nonneg hx,
      ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity),smul_eq_mul,smul_eq_mul]
    have E : Real.exp (-(r*x)) * Real.exp (s*x) = Real.exp (-((r-s)*x)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [mul_assoc,E]
    field_simp [hp.ne']
    <;> ring
  · simp [exponentialPDF_of_neg (lt_of_not_ge hx)]

theorem exp_raw_gap_mgf {r s : ℝ} (hr : 0<r) (hs : s<r) :
    Integrable (fun x : ℝ => Real.exp (s*x)) (expMeasure r) ∧
      (∫ x,Real.exp (s*x) ∂expMeasure r) = r/(r-s) := by
  have hp := sub_pos.mpr hs
  letI := isProbabilityMeasure_expMeasure hp
  have hf (a : ℝ) : ∀ᵐ x ∂(volume : Measure ℝ), exponentialPDF a x < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have H : Integrable (fun _ : ℝ => r/(r-s)) (expMeasure (r-s)) := integrable_const _
  rw [expMeasure_eq_weighted_volume,integrable_withDensity_iff_integrable_smul'
    (exponentialPDF_meas _) (hf _)] at H
  refine ⟨?_,?_⟩
  · rw [expMeasure_eq_weighted_volume,integrable_withDensity_iff_integrable_smul'
      (exponentialPDF_meas _) (hf _)]
    exact H.congr (ae_of_all _ fun x => (exp_raw_gap_tilt hr hs x).symm)
  · calc
      _ = ∫ x,(exponentialPDF r x).toReal • Real.exp (s*x) := by
        rw [expMeasure_eq_weighted_volume,
          integral_withDensity_eq_integral_toReal_smul (exponentialPDF_meas _) (hf _)]
      _ = ∫ x,(exponentialPDF (r-s) x).toReal • (r/(r-s)) :=
        integral_congr_ae (ae_of_all _ fun x => exp_raw_gap_tilt hr hs x)
      _ = ∫ _ : ℝ,r/(r-s) ∂expMeasure (r-s) := by
        rw [expMeasure_eq_weighted_volume,
          integral_withDensity_eq_integral_toReal_smul (exponentialPDF_meas _) (hf _)]
      _ = _ := by simp

theorem finite_iid_exponential_gap_sum_mgf (m : ℕ) {r s : ℝ} (hr : 0<r) (hs : s<r) :
    (∫ x : Fin m→ℝ, Real.exp (s*(∑ i,x i)) ∂Measure.pi (fun _ => expMeasure r)) =
      (r/(r-s))^m := by
  letI := isProbabilityMeasure_expMeasure hr
  let g := fun t : ℝ => Real.exp (s*t)
  have hg : Measurable g := Real.measurable_exp.comp (measurable_const.mul measurable_id)
  have E (x : Fin m→ℝ) : Real.exp (s*(∑ i,x i)) = ∏ i,g (x i) := by
    rw [Finset.mul_sum,Real.exp_sum]
  simp_rw [E]
  have hi : iIndepFun (fun i (p : Fin m→ℝ) => g (p i)) (Measure.pi (fun _ => expMeasure r)) :=
    iIndepFun_pi (μ:=fun _ : Fin m => expMeasure r) (fun _ => hg.aemeasurable)
  rw [hi.integral_fun_prod_eq_prod_integral
    (fun i => (hg.comp (measurable_pi_apply i)).aestronglyMeasurable)]
  have H (i : Fin m) : (∫ x : Fin m→ℝ,g (x i) ∂Measure.pi (fun _ => expMeasure r)) =
      r/(r-s) := by
    rw [← integral_map (measurable_pi_apply i).aemeasurable hg.aestronglyMeasurable,
      (measurePreserving_eval (fun _ : Fin m => expMeasure r) i).map_eq]
    exact (exp_raw_gap_mgf hr hs).2
  simp_rw [H]
  simp [div_pow]

theorem geometric_wait_mgf_series {r q s : ℝ} (hr : 0<r) (hq : 0<q) (hq1 : q≤1)
    (hs : s<r*q) :
    ∑' k : ℕ, q*(1-q)^k*(r/(r-s))^(k+1) = (r*q)/(r*q-s) := by
  have hs' : s<r := hs.trans_le (by nlinarith [mul_le_mul_of_nonneg_left hq1 hr.le])
  have hD : 0<r-s := sub_pos.mpr hs'
  let a := r/(r-s)
  have ha : 0<a := div_pos hr hD
  have hq0 : 0≤1-q := sub_nonneg.mpr hq1
  have hG : (1-q)*a<1 := by
    unfold a
    rw [← mul_div_assoc,div_lt_iff₀ hD]
    linarith [hs]
  have hgn : ‖(1-q)*a‖ < 1 := by simpa [Real.norm_of_nonneg (mul_nonneg hq0 ha.le)] using hG
  have HE (k : ℕ) : q*(1-q)^k*a^(k+1) = (q*a)*((1-q)*a)^k := by
    rw [pow_succ,mul_pow]
    ring
  change (∑' k : ℕ, q*(1-q)^k*a^(k+1)) = _
  simp_rw [HE]
  rw [tsum_mul_left,tsum_geometric_of_norm_lt_one hgn]
  unfold a
  have hd : 1 - (1-q)*(r/(r-s)) ≠ 0 := sub_ne_zero.mpr hG.ne'
  field_simp [hD.ne',(sub_pos.mpr hs).ne',hd]
  <;> ring

local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤

theorem repair_first_eligible_mark_geometric {n : ℕ} (G : SimpleGraph (Fin n))
    (ρ : Measure (CheapPhysicalOffer n)) [IsProbabilityMeasure ρ] (k : ℕ)
    (B : Set (CheapPhysicalOffer n)) (hB : MeasurableSet B) :
    (Measure.infinitePi fun _ : ℕ => ρ) {p | repairFirstEligibleAt G k p ∧ p k∈B} =
      (ρ {z | ¬repairOfferEligible G z})^k * ρ ({z | repairOfferEligible G z} ∩ B) := by
  let E : Set (CheapPhysicalOffer n) := {z | repairOfferEligible G z}
  have hE : MeasurableSet E :=
    (MeasurableSpace.measurableSet_top (s:={e : CompleteEdge n | ¬G.Reachable e.val.1 e.val.2})).preimage
      (measurable_fst.comp measurable_snd)
  let A (j : ℕ) : Set (CheapPhysicalOffer n) := if j=k then E ∩ B else Eᶜ
  have hA (j : ℕ) : MeasurableSet (A j) := by unfold A; split; exact hE.inter hB; exact hE.compl
  have HE : {p : ℕ→CheapPhysicalOffer n | repairFirstEligibleAt G k p ∧ p k∈B} =
      ((Finset.range (k+1) : Finset ℕ) : Set ℕ).pi A := by
    ext p
    change (((p k∈E) ∧ ∀ j<k,p j∉E) ∧ p k∈B) ↔
      ∀ j ∈ Finset.range (k+1),p j∈A j
    constructor
    · rintro ⟨⟨hp,hs⟩,hb⟩ j hj
      by_cases h : j=k
      · subst j
        exact (by simpa [A] using ⟨hp,hb⟩ : p k∈A k)
      · have hj' : j<k := by have := Finset.mem_range.mp hj; omega
        simpa [A,h] using hs j hj'
    · intro h
      have hk := h k (Finset.mem_range.mpr (by omega))
      have hk' : p k∈E ∩ B := by simpa [A] using hk
      refine ⟨⟨hk'.1,?_⟩,hk'.2⟩
      intro j hj
      have H := h j (Finset.mem_range.mpr (by omega))
      simpa [A,hj.ne] using H
  rw [HE,Measure.infinitePi_pi _ (fun j _ => hA j),Finset.prod_range_succ]
  change (∏ j ∈ Finset.range k,ρ (A j)) * ρ (A k) = (ρ Eᶜ)^k * ρ (E ∩ B)
  have HP : (∏ j ∈ Finset.range k,ρ (A j)) = (ρ Eᶜ)^k := by
    calc
      _ = ∏ _ ∈ Finset.range k,ρ Eᶜ := by
        refine Finset.prod_congr rfl (fun j hj => ?_)
        simp [A,(Finset.mem_range.mp hj).ne]
      _ = _ := by simp
  rw [HP]
  simp [A]

def finiteGapSum (k : ℕ) (x : Fin k→ℝ) : ℝ := ∑ i,x i

theorem finiteGapSum_measurable (k : ℕ) : Measurable (finiteGapSum k) :=
  Finset.measurable_sum _ fun i _ => measurable_pi_apply i

def rawGapTapeLaw (r : ℝ) (hr : 0<r) : Measure (ℕ→ℝ) := by
  letI := isProbabilityMeasure_expMeasure hr
  exact Measure.infinitePi (fun _ : ℕ => expMeasure r)

theorem raw_gap_prefix_measure {r : ℝ} (hr : 0<r) (k : ℕ) :
    (rawGapTapeLaw r hr).map (arrivalPrefix (X:=ℝ) k) =
      Measure.pi (fun _ : Fin k => expMeasure r) := by
  letI := isProbabilityMeasure_expMeasure hr
  let R := Finset.range k
  let E : ↥R ≃ Fin k :=
    { toFun := fun i => ⟨i.val,Finset.mem_range.mp i.property⟩
      invFun := fun i => ⟨i.val,Finset.mem_range.mpr i.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let H := MeasurableEquiv.piCongrLeft (fun _ : Fin k => ℝ) E
  have hH : (Measure.pi (fun _ : R => expMeasure r)).map H =
      Measure.pi (fun _ : Fin k => expMeasure r) :=
    (measurePreserving_piCongrLeft (fun _ : Fin k => expMeasure r) E).map_eq
  unfold rawGapTapeLaw
  rw [← hH,← Measure.infinitePi_map_restrict (fun _ : ℕ => expMeasure r),
    Measure.map_map H.measurable (measurable_pi_lambda _ fun i : R => measurable_pi_apply i.val)]
  rfl

/-- Exact non-normalized law on the event that the first eligible raw index
is k: the literal elapsed sum of the processed gaps, with its accepted mark. -/
theorem repair_first_eligible_elapsed_mark_slice {n : ℕ} (G : SimpleGraph (Fin n))
    (ρ : Measure (CheapPhysicalOffer n)) [IsProbabilityMeasure ρ] (k : ℕ)
    {r : ℝ} (hr : 0<r) (B : Set (CheapPhysicalOffer n)) (hB : MeasurableSet B)
    (A : Set ℝ) (hA : MeasurableSet A) :
    ((rawGapTapeLaw r hr).prod
      (Measure.infinitePi fun _ : ℕ => ρ))
      {p | finiteGapSum (k+1) (arrivalPrefix (k+1) p.1) ∈ A ∧
        repairFirstEligibleAt G k p.2 ∧ p.2 k∈B} =
      ((Measure.pi fun _ : Fin (k+1) => expMeasure r).map (finiteGapSum (k+1))) A *
      ((ρ {z | ¬repairOfferEligible G z})^k * ρ ({z | repairOfferEligible G z} ∩ B)) := by
  letI := isProbabilityMeasure_expMeasure hr
  change (((rawGapTapeLaw r hr).prod
      (Measure.infinitePi fun _ : ℕ => ρ))
      ((((finiteGapSum (k+1)) ∘ arrivalPrefix (k+1)) ⁻¹' A) ×ˢ
        {p | repairFirstEligibleAt G k p ∧ p k∈B})) = _
  rw [Measure.prod_prod,repair_first_eligible_mark_geometric G ρ k B hB]
  rw [Measure.map_apply (finiteGapSum_measurable _) hA,
    ← raw_gap_prefix_measure hr (k+1),
    Measure.map_apply (arrivalPrefix_measurable _) ((finiteGapSum_measurable _) hA)]
  rfl

#print axioms repair_first_eligible_elapsed_mark_slice
#print axioms repair_first_eligible_mark_geometric
#print axioms finite_iid_exponential_gap_sum_mgf
#print axioms geometric_wait_mgf_series
end AABFluid
