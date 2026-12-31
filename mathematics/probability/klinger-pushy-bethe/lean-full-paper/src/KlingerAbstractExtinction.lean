import KlingerAbstractRecursion

noncomputable section
open Set MeasureTheory Filter
open scoped BigOperators ENNReal NNReal Topology
namespace PushyBethe

def treeFailureProb (D : ℕ) (p : ℝ≥0) (hp : p≤1) : ℝ :=
  (siteVacancyLaw Address p hp {ω | ¬treeSurvives D ω}).toReal

theorem depthFailure_tendsto (D : ℕ) (p : ℝ≥0) (hp : p≤1) :
    Tendsto (fun n=>depthFailure D n p hp) atTop (𝓝 (treeFailureProb D p hp)) := by
  have hmono : Monotone (fun n : ℕ=>{ω : Address→Bool | ¬treeDepth D n ω}) :=
    fun i j hij ω h=>fun hh=>h (treeDepth_anti D hij ω hh)
  have ht := tendsto_measure_iUnion_atTop (μ:=siteVacancyLaw Address p hp) hmono
  have he : (⋃ n,{ω : Address→Bool | ¬treeDepth D n ω})={ω | ¬treeSurvives D ω} := by
    ext ω; simp [treeSurvives]
  rw [he] at ht
  exact (ENNReal.continuousAt_toReal (measure_ne_top (siteVacancyLaw Address p hp) _)).tendsto.comp ht

theorem probabilityReal_bounds {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (A : Set α) : (μ A).toReal∈Icc 0 1 := ⟨ENNReal.toReal_nonneg,
      by simpa using ENNReal.toReal_mono (by norm_num : (1:ℝ≥0∞)≠⊤) (show μ A≤1 from prob_le_one)⟩

theorem treeFailureProb_exact (D : ℕ) (hD : 2≤D) (p : ℝ≥0) (hp : p≤1) :
    treeFailureProb D p hp=leastVacancyRoot D p := by
  let u := leastVacancyRoot D p
  have hp' : (p:ℝ)∈Icc 0 1 := ⟨p.coe_nonneg,by exact_mod_cast hp⟩
  have hu := (vacancy_least_root_actual hD hp').1
  have hbound (n : ℕ) : depthFailure D n p hp≤u := by
    induction n with
    | zero =>
      rw [depthFailure_zero]
      have h := mul_nonneg hp'.1 (pow_nonneg hu.1.1 D)
      linarith [hu.2]
    | succ n ih =>
      rw [depthFailure_succ,show u=1-(p:ℝ)+(p:ℝ)*u^D from hu.2]
      exact add_le_add_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg ih D) hp'.1) _
  have hlim := depthFailure_tendsto D p hp
  have hle := le_of_tendsto hlim (Eventually.of_forall hbound)
  have he : treeFailureProb D p hp=1-(p:ℝ)+(p:ℝ)*(treeFailureProb D p hp)^D := by
    apply tendsto_nhds_unique (hlim.comp (tendsto_add_atTop_nat 1))
    simpa only [Function.comp_def,depthFailure_succ] using
      (tendsto_const_nhds.add (tendsto_const_nhds.mul (hlim.pow D)))
  have hroot : treeFailureProb D p hp∈vacancyRootSet D p := ⟨probabilityReal_bounds _ _,he⟩
  exact le_antisymm hle ((vacancy_least_root_actual hD hp').2 hroot)

theorem treeSurvival_probability (D : ℕ) (hD : 2≤D) (p : ℝ≥0) (hp : p≤1) :
    (siteVacancyLaw Address p hp {ω | treeSurvives D ω}).toReal=1-leastVacancyRoot D p := by
  have he : {ω : Address→Bool | treeSurvives D ω}ᶜ={ω | ¬treeSurvives D ω} := rfl
  have h := measure_add_measure_compl (μ:=siteVacancyLaw Address p hp) (treeSurvives_measurable D)
  rw [he,measure_univ] at h
  have ht := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),ENNReal.toReal_one] at ht
  change _+treeFailureProb D p hp=1 at ht
  rw [treeFailureProb_exact D hD p hp] at ht
  linarith

#print axioms treeFailureProb_exact
#print axioms treeSurvival_probability
end PushyBethe
