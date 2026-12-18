import FA1FExtremalDriftSign
open Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace FA1FFront

def FrontWeakLimit (U : Ultrafilter ℕ) (μ : ℕ→Measure State) (ν : Measure State) : Prop :=
  ∀ f : FrontContinuumObs, Tendsto (fun n=>∫ x,f x ∂μ n) (U:Filter ℕ) (𝓝 (∫ x,f x ∂ν))

theorem actual_front_weak_ultralimit (U : Ultrafilter ℕ) (μ : ℕ→Measure State)
    (hμ : ∀ n,IsProbabilityMeasure (μ n)) :
    ∃ ν, IsProbabilityMeasure ν ∧ FrontWeakLimit U μ ν := by
  obtain ⟨ν,hp,H⟩ := GibbsFit.Binary.general_exists_actual_weak_ultralimit U μ hμ
  exact ⟨ν,hp,front_weak_cylinder_test U μ ν H⟩

def FrontClosedClass (K : Measure State→Prop) : Prop :=
  ∀ (U : Ultrafilter ℕ), (U:Filter ℕ)≤atTop → ∀ (μ : ℕ→Measure State) (ν : Measure State),
    FrontWeakLimit U μ ν → (∀ᶠ n in (U:Filter ℕ), K (μ n)) → K ν

lemma stationary_front_closed (q : ℝ) : FrontClosedClass (StationaryFront q) := by
  intro U hU μ ν H hμ hq hQ t ht f
  exact tendsto_nhds_unique (H (actualFrontOperator hq hQ ht f))
    ((H f).congr' (hμ.mono (fun n h=> (h hq hQ t ht f).symm)))

def FrontObsMean (f : FrontContinuumObs) (ρ : Measure State) : ℝ := ∫ x,f x ∂ρ

lemma frontObsMean_bounded (f : FrontContinuumObs) (ρ : Measure State) [IsProbabilityMeasure ρ] :
    |FrontObsMean f ρ|≤‖f‖ := by
  have H := norm_integral_le_of_norm_le_const (μ:=ρ) (f:=⇑f) (C:=‖f‖)
    (Eventually.of_forall (fun x=>f.norm_coe_le_norm x))
  simpa only [FrontObsMean,Real.norm_eq_abs,measureReal_univ_eq_one,mul_one] using H

lemma frontClosedClass_mean_eq (K : Measure State→Prop) (hK : FrontClosedClass K)
    (f : FrontContinuumObs) (c : ℝ) : FrontClosedClass (fun μ=>K μ ∧ FrontObsMean f μ=c) := by
  intro U hU μ ν H hμ
  exact ⟨hK U hU μ ν H (hμ.mono (fun _ hn=>hn.1)),
    tendsto_nhds_unique (H f) (tendsto_const_nhds.congr' (hμ.mono (fun _ hn=>hn.2.symm)))⟩

def FrontAdmissible (K : Measure State→Prop) : Set (Measure State) :=
  {μ | IsProbabilityMeasure μ ∧ K μ}

def frontSup (K : Measure State→Prop) (f : FrontContinuumObs) : ℝ :=
  sSup (FrontObsMean f '' FrontAdmissible K)

lemma frontSup_bound (K : Measure State→Prop) (f : FrontContinuumObs)
    (μ : Measure State) (hμ : μ∈FrontAdmissible K) :
    FrontObsMean f μ≤frontSup K f := by
  apply le_csSup
  · refine ⟨‖f‖,?_⟩
    rintro _ ⟨ν,hν,rfl⟩
    letI := hν.1
    exact (abs_le.mp (frontObsMean_bounded f ν)).2
  · exact ⟨μ,hμ,rfl⟩

theorem frontSup_attained (K : Measure State→Prop) (f : FrontContinuumObs)
    (hK : FrontClosedClass K) (hKne : (FrontAdmissible K).Nonempty) :
    ∃ μ∈FrontAdmissible K, FrontObsMean f μ=frontSup K f := by
  let s := FrontObsMean f '' FrontAdmissible K
  have S : s.Nonempty := hKne.image _
  have H (n : ℕ) : ∃ μ∈FrontAdmissible K, frontSup K f-(n+1:ℝ)⁻¹ < FrontObsMean f μ := by
    have E : frontSup K f-(n+1:ℝ)⁻¹<sSup s := by
      change sSup s-((n:ℝ)+1)⁻¹ < sSup s
      exact sub_lt_self _ (by positivity)
    obtain ⟨_,⟨μ,hμ,rfl⟩,h⟩ := exists_lt_of_lt_csSup S E
    exact ⟨μ,hμ,h⟩
  choose μ Hμ HL using H
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U:Filter ℕ)≤atTop := Ultrafilter.of_le _
  obtain ⟨ν,Hν,T⟩ := actual_front_weak_ultralimit U μ (fun n=>(Hμ n).1)
  have hνK := hK U hU μ ν T (Eventually.of_forall (fun n=>(Hμ n).2))
  have Hlow : Tendsto (fun n : ℕ=>frontSup K f-(n+1:ℝ)⁻¹) (U:Filter ℕ) (𝓝 (frontSup K f)) := by
    have Hn := (tendsto_inverse_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).mono_left hU
    have HT : Tendsto (fun _ : ℕ=>frontSup K f) (U:Filter ℕ) (𝓝 (frontSup K f)) := tendsto_const_nhds
    have Ht := HT.sub Hn
    simpa only [Function.comp_apply,Nat.cast_add,Nat.cast_one,sub_zero] using Ht
  exact ⟨ν,⟨Hν,hνK⟩,le_antisymm (frontSup_bound K f ν ⟨Hν,hνK⟩)
    (le_of_tendsto_of_tendsto' Hlow (T f) (fun n=>(HL n).le))⟩

lemma frontObsMean_midpoint (f : FrontContinuumObs) (μ ν : Measure State)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    FrontObsMean f ((1/2:ℝ≥0∞) • μ+(1/2:ℝ≥0∞) • ν) =
      (FrontObsMean f μ+FrontObsMean f ν)/2 := by
  letI : IsFiniteMeasure ((1/2:ℝ≥0∞) • μ) := Measure.smul_finite μ (by norm_num)
  letI : IsFiniteMeasure ((1/2:ℝ≥0∞) • ν) := Measure.smul_finite ν (by norm_num)
  unfold FrontObsMean
  rw [integral_add_measure (f.integrable _) (f.integrable _),integral_smul_measure,integral_smul_measure]
  norm_num [ENNReal.toReal_div,smul_eq_mul]
  ring

#print axioms frontSup_attained
end FA1FFront
