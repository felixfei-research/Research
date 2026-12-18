import GWAnnealedStep
import Mathlib.Topology.ContinuousMap.Bounded.Basic

open scoped BigOperators ENNReal NNReal
open MeasureTheory Filter Topology
noncomputable section
namespace GWCover

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]

def clipped (F : Ω→ℝ≥0) (hF : Continuous F) (R : ℝ≥0) : BoundedContinuousFunction Ω ℝ≥0 :=
  BoundedContinuousFunction.mkOfBound ⟨fun x=>min (F x) R, hF.min continuous_const⟩ R
    (by
      intro x y
      rw [NNReal.dist_eq]
      change |((min (F x) R:ℝ≥0):ℝ)-((min (F y) R:ℝ≥0):ℝ)|≤(R:ℝ)
      have hx : ((min (F x) R:ℝ≥0):ℝ)≤(R:ℝ) := by exact_mod_cast min_le_right (F x) R
      have hy : ((min (F y) R:ℝ≥0):ℝ)≤(R:ℝ) := by exact_mod_cast min_le_right (F y) R
      have h0 := (min (F x) R).coe_nonneg
      have h1 := (min (F y) R).coe_nonneg
      exact abs_le.mpr ⟨by linarith,by linarith⟩)

theorem lintegral_monotone_clip_iSup (F : Ω→ℝ≥0) (hF : Continuous F) (μ : Measure Ω) :
    (∫⁻ x, (F x:ℝ≥0∞) ∂μ)= ⨆ n : ℕ,∫⁻ x,((min (F x) (n:ℝ≥0):ℝ≥0):ℝ≥0∞) ∂μ := by
  have he (x : Ω) : (F x:ℝ≥0∞)=⨆ n : ℕ,((min (F x) (n:ℝ≥0):ℝ≥0):ℝ≥0∞) := by
    apply le_antisymm
    · obtain ⟨n,hn⟩ := exists_nat_ge (F x)
      have hh : ((min (F x) (n:ℝ≥0):ℝ≥0):ℝ≥0∞) ≤ ⨆ n : ℕ,((min (F x) (n:ℝ≥0):ℝ≥0):ℝ≥0∞) :=
        le_iSup (fun n : ℕ=>((min (F x) (n:ℝ≥0):ℝ≥0):ℝ≥0∞)) n
      simpa [min_eq_left (show F x≤(n:ℝ≥0) from hn)] using hh
    · exact iSup_le fun n=>by exact_mod_cast (min_le_left (F x) n)
  rw [show (∫⁻ x, (F x:ℝ≥0∞) ∂μ) = ∫⁻ x, (⨆ n : ℕ,((min (F x) (n:ℝ≥0):ℝ≥0):ℝ≥0∞)) ∂μ from lintegral_congr he]
  exact lintegral_iSup (fun i=>(hF.min continuous_const).measurable.coe_nnreal_ennreal)
    (fun i j h x=>ENNReal.coe_le_coe.mpr (min_le_min_left (F x) (Nat.cast_le.mpr h)))

theorem weak_nonneg_bound_limit (μ : ℕ→ProbabilityMeasure Ω) (ν : ProbabilityMeasure Ω)
    (hμ : Tendsto μ atTop (𝓝 ν)) (F : Ω→ℝ≥0) (hF : Continuous F) (C : ℝ≥0∞)
    (hC : ∀ n,(∫⁻ x,(F x:ℝ≥0∞) ∂(μ n:Measure Ω))≤C) :
    (∫⁻ x,(F x:ℝ≥0∞) ∂(ν:Measure Ω))≤C := by
  rw [lintegral_monotone_clip_iSup F hF]
  apply iSup_le
  intro k
  have hconv := (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hμ)
    (clipped F hF (k:ℝ≥0))
  have hLe (n : ℕ) : (∫⁻ x,(clipped F hF (k:ℝ≥0) x:ℝ≥0∞) ∂(μ n:Measure Ω))≤C := by
    apply le_trans _ (hC n)
    apply lintegral_mono
    intro x
    change ((min (F x) (k:ℝ≥0):ℝ≥0):ℝ≥0∞)≤(F x:ℝ≥0∞)
    exact_mod_cast min_le_left (F x) (k:ℝ≥0)
  exact le_of_tendsto_of_tendsto' hconv tendsto_const_nhds hLe

theorem weak_nonneg_second_moment (μ : ℕ→ProbabilityMeasure Ω) (ν : ProbabilityMeasure Ω)
    (hμ : Tendsto μ atTop (𝓝 ν)) (F : Ω→ℝ≥0) (hF : Continuous F)
    (C : ℝ≥0∞) (hCt : C<⊤)
    (hC : ∀ n,(∫⁻ x,(F x:ℝ≥0∞)^2 ∂(μ n:Measure Ω))≤C) :
    (∫⁻ x,(F x:ℝ≥0∞) ∂(ν:Measure Ω))<⊤ ∧
    Tendsto (fun n=>(∫⁻ x,(F x:ℝ≥0∞) ∂(μ n:Measure Ω)).toReal)
      atTop (𝓝 ((∫⁻ x,(F x:ℝ≥0∞) ∂(ν:Measure Ω)).toReal)) := by
  have hLimit : (∫⁻ x,(F x:ℝ≥0∞)^2 ∂(ν:Measure Ω))≤C := by
    have hh := weak_nonneg_bound_limit μ ν hμ (fun x=>F x^2) (hF.pow 2) C
    simpa using hh (by simpa using hC)
  have hBasic (ρ : ProbabilityMeasure Ω)
      (hρ : (∫⁻ x,(F x:ℝ≥0∞)^2 ∂(ρ:Measure Ω))≤C)
      (R : ℝ≥0) (hR : 0<R) :
      (∫⁻ x,(F x:ℝ≥0∞) ∂(ρ:Measure Ω))<⊤ ∧
      (∫⁻ x,(clipped F hF R x:ℝ≥0∞) ∂(ρ:Measure Ω))≤
         (∫⁻ x,(F x:ℝ≥0∞) ∂(ρ:Measure Ω)) ∧
      (∫⁻ x,(F x:ℝ≥0∞) ∂(ρ:Measure Ω))≤
         (∫⁻ x,(clipped F hF R x:ℝ≥0∞) ∂(ρ:Measure Ω))+C/R := by
    have hpt (x : Ω) : (F x:ℝ≥0∞) ≤ (clipped F hF R x:ℝ≥0∞)+(F x:ℝ≥0∞)^2/R := by
      change (F x:ℝ≥0∞) ≤ ((min (F x) R:ℝ≥0):ℝ≥0∞)+(F x:ℝ≥0∞)^2/R
      by_cases h : F x≤R
      · rw [min_eq_left h]
        exact le_self_add
      · have h' : R≤F x := le_of_not_ge h
        have hM : F x * R ≤ F x ^ 2 := by
          rw [pow_two]
          exact mul_le_mul_left' h' _
        have hh : (F x : ℝ≥0) ≤ (F x)^2/R := (le_div_iff₀ hR).mpr hM
        have hho : (F x:ℝ≥0∞)≤(F x:ℝ≥0∞)^2/R := by
          rw [←ENNReal.coe_pow,←ENNReal.coe_div hR.ne']
          exact ENNReal.coe_le_coe.mpr hh
        exact hho.trans le_add_self
    have hclip : (∫⁻ x,(clipped F hF R x:ℝ≥0∞) ∂(ρ:Measure Ω))≤R := by
      rw [←show (∫⁻ _ : Ω,(R:ℝ≥0∞) ∂(ρ:Measure Ω))=R by simp]
      exact lintegral_mono fun x=> by change ((min (F x) R:ℝ≥0):ℝ≥0∞)≤R; exact_mod_cast min_le_right (F x) R
    have hB : (∫⁻ x,(F x:ℝ≥0∞) ∂(ρ:Measure Ω))≤
         (∫⁻ x,(clipped F hF R x:ℝ≥0∞) ∂(ρ:Measure Ω))+C/R := by
      calc
        _ ≤ ∫⁻ x, (clipped F hF R x:ℝ≥0∞)+(F x:ℝ≥0∞)^2/R ∂(ρ:Measure Ω) :=
          lintegral_mono hpt
        _ = (∫⁻ x,(clipped F hF R x:ℝ≥0∞) ∂(ρ:Measure Ω))+
          (∫⁻ x,(F x:ℝ≥0∞)^2 ∂(ρ:Measure Ω))/R := by
          rw [lintegral_add_left ((clipped F hF R).continuous.measurable.coe_nnreal_ennreal)]
          simp_rw [div_eq_mul_inv]
          have hmeas : AEMeasurable (fun x=>(F x:ℝ≥0∞)^2) (ρ:Measure Ω) := by
            simpa only [ENNReal.coe_pow] using (hF.pow 2).measurable.coe_nnreal_ennreal.aemeasurable
          rw [lintegral_mul_const'' _ hmeas]
        _ ≤ _ := by gcongr
    refine ⟨hB.trans_lt (ENNReal.add_lt_top.mpr
      ⟨hclip.trans_lt ENNReal.coe_lt_top,ENNReal.div_lt_top hCt.ne (by exact_mod_cast hR.ne')⟩),?_,hB⟩
    exact lintegral_mono fun x=>by change ((min (F x) R:ℝ≥0):ℝ≥0∞)≤(F x:ℝ≥0∞); exact_mod_cast min_le_left (F x) R
  refine ⟨(hBasic ν hLimit 1 (by norm_num)).1,?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  let R : ℝ≥0 := Real.toNNReal (max 1 (4*C.toReal/ε))
  have hRc : (R:ℝ)=max 1 (4*C.toReal/ε) := Real.coe_toNNReal _ (by positivity)
  have hR : 0<R := by
    have h : 0<(R:ℝ) := by rw [hRc]; exact zero_lt_one.trans_le (le_max_left _ _)
    exact_mod_cast h
  have hRe : C.toReal/(R:ℝ)≤ε/4 := by
    apply (div_le_iff₀ (show 0<(R:ℝ) by exact_mod_cast hR)).mpr
    have hh : 4*C.toReal/ε≤(R:ℝ) := by rw [hRc]; exact le_max_right _ _
    have hh' := (div_le_iff₀ hε).mp hh
    nlinarith
  let S := fun ρ : ProbabilityMeasure Ω=>(∫⁻ x,(F x:ℝ≥0∞) ∂(ρ:Measure Ω)).toReal
  let L := fun ρ : ProbabilityMeasure Ω=>(∫⁻ x,(clipped F hF R x:ℝ≥0∞) ∂(ρ:Measure Ω)).toReal
  have he (ρ : ProbabilityMeasure Ω) (hρ : (∫⁻ x,(F x:ℝ≥0∞)^2 ∂(ρ:Measure Ω))≤C) : |S ρ-L ρ|≤ε/4 := by
    obtain ⟨ht,hle,hup⟩ := hBasic ρ hρ R hR
    have hc : (∫⁻ x,(clipped F hF R x:ℝ≥0∞) ∂(ρ:Measure Ω))<⊤ := hle.trans_lt ht
    have hdiv : C/R<⊤ := ENNReal.div_lt_top hCt.ne (by exact_mod_cast hR.ne')
    have h1 := ENNReal.toReal_mono ht.ne hle
    have h2 := ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨hc,hdiv⟩).ne hup
    rw [ENNReal.toReal_add hc.ne hdiv.ne,ENNReal.toReal_div,ENNReal.coe_toReal] at h2
    change L ρ≤S ρ at h1
    change S ρ≤ L ρ+C.toReal/(R:ℝ) at h2
    rw [abs_of_nonneg (sub_nonneg.mpr h1)]
    linarith
  have hCV := (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hμ)
    (clipped F hF R)
  have hLt : Tendsto (fun n=>L (μ n)) atTop (𝓝 (L ν)) :=
    (ENNReal.tendsto_toReal ((hBasic ν hLimit R hR).2.1.trans_lt (hBasic ν hLimit R hR).1).ne).comp hCV
  obtain ⟨m,hm⟩ := (Metric.tendsto_atTop.mp hLt) (ε/4) (by positivity)
  refine ⟨m,?_⟩
  intro n hn
  have hmid := hm n hn
  change dist (S (μ n)) (S ν)<ε
  rw [Real.dist_eq] at hmid ⊢
  calc
    _ = |(S (μ n)-L (μ n))+(L (μ n)-L ν)+(L ν-S ν)| := by ring_nf
    _ ≤ (|S (μ n)-L (μ n)|+|L (μ n)-L ν|)+|L ν-S ν| :=
      (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
    _ < ε := by
      rw [abs_sub_comm (L ν)]
      have hℓ := he (μ n) (hC n)
      have hr := he ν hLimit
      linarith

#print axioms weak_nonneg_second_moment
end GWCover
