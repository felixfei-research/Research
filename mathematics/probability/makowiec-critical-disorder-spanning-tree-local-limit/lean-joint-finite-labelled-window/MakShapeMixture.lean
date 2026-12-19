import MakObservationMeas
import MakPhysicalSizeTight
import MakVariableWindow
open Set Filter Finset MeasureTheory
open scoped ENNReal Topology
namespace MakWindow
variable {Ω : Type*} [MeasurableSpace Ω]

theorem exact_shape_mixture {J : Type*} [Encodable J] [MeasurableSpace J] [MeasurableSingletonClass J]
    (μ : Measure Ω) [IsFiniteMeasure μ] (shape : ℕ→Ω→J) (shape₀ : Ω→J)
    (hshape : ∀ n,Measurable (shape n)) (hshape₀ : Measurable shape₀)
    (heq : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,shape n ω=shape₀ ω)
    (Z : ℕ→Ω→ℝ) (Z₀ : Ω→ℝ) (C : ℝ) (hC : 0≤C)
    (hB : ∀ n,∀ᵐ ω ∂μ, |Z n ω|≤C) (hB₀ : ∀ᵐ ω ∂μ, |Z₀ ω|≤C)
    (hI : ∀ n,Integrable (Z n) μ) (hI₀ : Integrable Z₀ μ)
    (hFiber : ∀ j : J,Tendsto (fun n =>
      ∫ ω,({ω | shape n ω=j} : Set Ω).indicator (Z n) ω ∂μ)
        atTop (𝓝 (∫ ω,({ω | shape₀ ω=j} : Set Ω).indicator Z₀ ω ∂μ))) :
    Tendsto (fun n => ∫ ω,Z n ω ∂μ) atTop (𝓝 (∫ ω,Z₀ ω ∂μ)) := by
  classical
  let code (s : Ω→J) : Ω→ℕ := fun ω => Encodable.encode (s ω)
  have hCode (s : Ω→J) (hs : Measurable s) : Measurable (code s) :=
    (measurable_of_countable Encodable.encode).comp hs
  have hQ : ∀ᵐ ω ∂μ,∀ᶠ n in atTop,code (shape n) ω=code shape₀ ω := by
    filter_upwards [heq] with ω hω
    exact hω.mono fun n h => congrArg Encodable.encode h
  apply remove_window_size_cutoff Z Z₀ (fun n => code (shape n)) (code shape₀)
    (fun n => hCode (shape n) (hshape n)) (hCode shape₀ hshape₀) C hB hB₀ hI hI₀
  · intro M
    have hSum (s : Ω→J) (z : Ω→ℝ) (hs : Measurable s) (hi : Integrable z μ) :
        (∫ ω,({ω | code s ω≤M} : Set Ω).indicator z ω ∂μ) =
        ∑ k∈range (M+1), ∫ ω,({ω | code s ω=k} : Set Ω).indicator z ω ∂μ := by
      have he (ω) : ({ω | code s ω≤M} : Set Ω).indicator z ω =
          ∑ k∈range (M+1), ({ω | code s ω=k} : Set Ω).indicator z ω := by
        by_cases hp : code s ω≤M
        · rw [indicator_of_mem (show ω∈{x | code s x≤M} from hp), sum_eq_single (code s ω)]
          · exact (indicator_of_mem (show ω∈{x | code s x=code s ω} from rfl) _).symm
          · intro k _ hk
            exact indicator_of_notMem (fun h => hk h.symm) _
          · exact fun h => (h (mem_range.mpr (Nat.lt_succ_of_le hp))).elim
        · rw [indicator_of_notMem (show ω∉{x | code s x≤M} from hp)]
          symm
          apply sum_eq_zero
          intro k hk
          exact indicator_of_notMem (fun (h : ω∈{x | code s x=k}) => hp (h.symm ▸ Nat.le_of_lt_succ (mem_range.mp hk))) _
      simp_rw [he]
      exact integral_finset_sum _ (fun k _ => hi.indicator ((hCode s hs) (measurableSet_singleton k)))
    simp_rw [fun n => hSum (shape n) (Z n) (hshape n) (hI n),hSum shape₀ Z₀ hshape₀ hI₀]
    apply tendsto_finset_sum
    intro k _
    by_cases hk : ∃ j : J, Encodable.encode j=k
    · obtain ⟨j,rfl⟩ := hk
      simpa [code,Encodable.encode_injective.eq_iff] using hFiber j
    · have hz (s : Ω→J) : {ω | code s ω=k} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        fun ω h => hk ⟨s ω,h⟩
      simp [hz]
  · intro δ hδ
    obtain ⟨M,hM₀,hM⟩ := eventual_equal_size_tight μ
      (fun n => code (shape n)) (code shape₀) (fun n => hCode (shape n) (hshape n))
       (hCode shape₀ hshape₀) hQ (ENNReal.ofReal (δ/(C+1))) (ENNReal.ofReal_pos.mpr (by positivity))
    have hBound (A : Set Ω) (h : μ A≤ENNReal.ofReal (δ/(C+1))) : C*μ.real A≤δ := by
      have hh := (ENNReal.toReal_mono ENNReal.ofReal_ne_top h)
      rw [ENNReal.toReal_ofReal (by positivity)] at hh
      have hh' := mul_le_mul_of_nonneg_left hh hC
      have hEq : (δ/(C+1))*(C+1)=δ := div_mul_cancel₀ _ (by positivity)
      change C*(μ A).toReal ≤ δ
      nlinarith [show 0≤δ/(C+1) by positivity]
    exact ⟨M,hBound _ hM₀,hM.mono fun n h => hBound _ h⟩
end MakWindow
