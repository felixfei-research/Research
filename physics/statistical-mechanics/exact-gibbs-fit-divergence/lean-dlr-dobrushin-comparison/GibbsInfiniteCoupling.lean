import GibbsGenericCompact
open scoped BigOperators ENNReal
open Set Filter MeasureTheory Function
namespace GibbsFit.Binary
abbrev SpinPair := Configuration × Configuration
local notation "Cp" => CompactlySupportedContinuousMap SpinPair ℝ
local notation "Cc" => CompactlySupportedContinuousMap Configuration ℝ

noncomputable def weightedDisagreementTerm (j : ℤ) (z : SpinPair) : ℝ :=
  if z.1 j≠z.2 j then (1/2:ℝ)^Encodable.encode j else 0
theorem weightedDisagreementTerm_norm (j : ℤ) (z : SpinPair) :
    ‖weightedDisagreementTerm j z‖ ≤ (1/2:ℝ)^Encodable.encode j := by
  unfold weightedDisagreementTerm
  split <;> simp [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤(1/2:ℝ)^Encodable.encode j)]
theorem weightedDisagreementTerm_cont (j : ℤ) : Continuous (weightedDisagreementTerm j) := by
  have hc : Continuous (fun z : SpinPair => (z.1 j,z.2 j)) :=
    ((continuous_apply j).comp continuous_fst).prodMk ((continuous_apply j).comp continuous_snd)
  exact (continuous_of_discreteTopology : Continuous (fun y : Bool×Bool =>
    if y.1≠y.2 then (1/2:ℝ)^Encodable.encode j else 0)).comp hc
noncomputable def weightedDisagreement : Cp := by
  let H (x : SpinPair) := ∑' j : ℤ, weightedDisagreementTerm j x
  have hc : Continuous H :=
    (tendstoUniformly_tsum summable_geometric_two_encode weightedDisagreementTerm_norm).continuous
      (Eventually.of_forall (fun S => continuous_finset_sum _ (fun j _=>weightedDisagreementTerm_cont j)))
  exact ⟨⟨H,hc⟩,HasCompactSupport.of_compactSpace _⟩

def InfiniteCoupling (μ ν : Measure Configuration) (γ : Measure SpinPair) : Prop :=
  γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν

theorem weak_limit_transport_continuous_config (F : Ultrafilter ℕ)
    (T : SpinPair → Configuration) (hT : Continuous T)
    (γ : ℕ → Measure SpinPair) (γ₀ : Measure SpinPair) [IsProbabilityMeasure γ₀]
    (η : Measure Configuration) [IsProbabilityMeasure η] (he : ∀ n, (γ n).map T = η)
    (ht : ∀ f : Cp, Tendsto (fun n => ∫ x,f x ∂γ n) (F:Filter ℕ) (nhds (∫ x,f x ∂γ₀))) :
    γ₀.map T = η := by
  let A : FiniteMeasure Configuration := ⟨γ₀.map T,inferInstance⟩
  let B : FiniteMeasure Configuration := ⟨η,inferInstance⟩
  have hEq : A=B := by
    apply FiniteMeasure.ext_of_forall_integral_eq
    intro f
    let g : Cp := ⟨⟨f ∘ T,f.continuous.comp hT⟩,HasCompactSupport.of_compactSpace _⟩
    have h (m : Measure SpinPair) : ∫ x,f x ∂m.map T = ∫ x,g x ∂m :=
      integral_map hT.measurable.aemeasurable f.continuous.aestronglyMeasurable
    have hConst (n : ℕ) : (∫ x,g x ∂γ n) = ∫ x,f x ∂η := by rw [← h,he]
    have hTest := (ht g).congr hConst
    have hh := tendsto_nhds_unique hTest tendsto_const_nhds
    change (∫ x,f x ∂γ₀.map T) = ∫ x,f x ∂η
    rwa [h]
  exact congrArg FiniteMeasure.toMeasure hEq

theorem exists_minimal_infinite_coupling (μ ν : Measure Configuration)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∃ (γ : Measure SpinPair) (hγ : IsProbabilityMeasure γ), InfiniteCoupling μ ν γ ∧
      ∀ κ : Measure SpinPair, IsProbabilityMeasure κ → InfiniteCoupling μ ν κ →
        (∫ x,weightedDisagreement x ∂γ) ≤ ∫ x,weightedDisagreement x ∂κ := by
  let Q := {t : ℝ | ∃ γ : Measure SpinPair, IsProbabilityMeasure γ ∧ InfiniteCoupling μ ν γ ∧
    t = ∫ x, weightedDisagreement x ∂γ}
  have hprod : InfiniteCoupling μ ν (μ.prod ν) := ⟨by simp [Measure.map_fst_prod],by simp [Measure.map_snd_prod]⟩
  have hQ : Q.Nonempty := ⟨_, μ.prod ν, inferInstance,hprod,rfl⟩
  have h0 : BddBelow Q := ⟨0,by
    rintro _ ⟨γ,hγ,hc,rfl⟩
    apply integral_nonneg
    intro x
    exact tsum_nonneg (fun j => by unfold weightedDisagreementTerm; split <;> positivity)⟩
  obtain ⟨r,_,hlim,hr⟩ := exists_seq_tendsto_sInf hQ h0
  have hr' (n : ℕ) : ∃ γ : Measure SpinPair, IsProbabilityMeasure γ ∧ InfiniteCoupling μ ν γ ∧
    r n = ∫ x,weightedDisagreement x ∂γ := hr n
  choose γ hγ hc hval using hr'
  let F : Ultrafilter ℕ := Ultrafilter.of atTop
  have hF : (F:Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨κ,hκ,ht⟩ := general_exists_actual_weak_ultralimit F γ hγ
  letI := hκ
  refine ⟨κ,hκ, ⟨weak_limit_transport_continuous_config F Prod.fst continuous_fst γ κ μ
      (fun n=> (hc n).1) ht,
    weak_limit_transport_continuous_config F Prod.snd continuous_snd γ κ ν (fun n=>(hc n).2) ht⟩,?_⟩
  have hm : (∫ x,weightedDisagreement x ∂κ)=sInf Q := by
    have hTest := (ht weightedDisagreement).congr (fun n=>(hval n).symm)
    exact tendsto_nhds_unique hTest (hlim.mono_left hF)
  intro κ' hκ' hc'
  rw [hm]
  exact csInf_le h0 ⟨κ',hκ',hc',rfl⟩
#print axioms exists_minimal_infinite_coupling
end GibbsFit.Binary

