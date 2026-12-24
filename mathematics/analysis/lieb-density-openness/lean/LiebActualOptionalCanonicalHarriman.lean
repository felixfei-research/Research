import LiebActualPhysicalHarrimanPositiveContinuity
import LiebActualPhysicalRootLocality

/-! A single chosen Harriman map is continuous also at zero mass:
the positive-mass chart uses the same actual AC projection, and
the zero-mass graph has zero derivatives by physical locality. -/
set_option maxHeartbeats 3400000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {d N : ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "Z" => (Fin d→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "I" => (Fin (N+1)×Fin (d+1))

def actualCanonicalOptionalHarriman (F : ActualPhysicalRootApprox d) : Option (ActualHarrimanPhysicalInput d) :=
  if hm : 0<∫ x,(F.f x)^2 then some (actualCanonicalHarrimanInput F hm) else none

theorem actual_canonical_optional_Harriman_spec (F : ActualPhysicalRootApprox d) :
    let H := actualCanonicalOptionalHarriman F
    (∀ A,H=some A→A.f=F.f ∧ A.df=F.df ∧
      (∀ᵐ t ∂volume,(∫ y : Z,(A.f ((0:Fin (d+1)).insertNth t y))^2)=(A.a t)^2)) ∧
    (∀ᵐ x ∂volume,actualOptionalHarrimanRoot H x=F.f x) ∧
    (∫ x,((actualHarrimanPhysicalConfigOption N H).value x)^2)=(∫ x,(F.f x)^2)/((N+1:ℕ):ℝ) ∧
    (∑ i : I,∫ x,((actualHarrimanPhysicalConfigOption N H).jet i x)^2)≤
      actualHarrimanKineticConstant N*(∑ j,∫ x,(F.df j x)^2) := by
  unfold actualCanonicalOptionalHarriman
  split_ifs with hm
  · let H := actualCanonicalHarrimanInput F hm
    have hs := actual_canonical_Harriman_input_spec F hm
    have hf : H.f=F.f := hs.1
    have hdf : H.df=F.df := hs.2.1
    have hM : H.m=(∫ x,(F.f x)^2) := hs.2.2.1
    have hMarg := hs.2.2.2.1
    have hE := hs.2.2.2.2.1
    have hA : (∫ t,(H.da t)^2)≤∑ j,∫ x,(H.df j x)^2 := by
      apply hE.trans
      rw [hdf]
      exact Finset.single_le_sum (f:=fun j : Fin (d+1)=>∫ x,(F.df j x)^2) (fun j _=>integral_nonneg fun _=>sq_nonneg _) (Finset.mem_univ 0)
    refine ⟨?_,?_,?_,?_⟩
    · intro A h
      have he : H=A := Option.some.inj h
      subst A
      exact ⟨hf,hdf,hMarg⟩
    · filter_upwards [] with x
      change H.f x=F.f x
      rw [hf]
    · change (∫ x,((H.config N).value x)^2)=_
      rw [actual_harriman_physical_component_mass H hMarg,hM]
    · change (∑ i : I,∫ x,((H.config N).jet i x)^2)≤_
      rw [←hdf]
      exact actual_harriman_physical_full_kinetic H hMarg hA
  · have hz : (∫ x,(F.f x)^2)=0 := le_antisymm (le_of_not_gt hm) (integral_nonneg fun _=>sq_nonneg _)
    have hAe := (actual_physical_root_zero_mass_jet F hz).1
    refine ⟨by simp,?_,?_,?_⟩
    · filter_upwards [hAe] with x hx
      exact hx.symm
    · simp [actualHarrimanPhysicalConfigOption,actualZeroPhysicalConfig,hz]
    · simp [actualHarrimanPhysicalConfigOption,actualZeroPhysicalConfig]
      exact mul_nonneg (actual_Harriman_kinetic_constant_nonnegative N)
        (Finset.sum_nonneg fun _ _=>integral_nonneg fun _=>sq_nonneg _)

theorem actual_canonical_optional_Harriman_strong
    (F : ℕ→ActualPhysicalRootApprox d) (F0 : ActualPhysicalRootApprox d)
    (hS : Tendsto (fun n=>∫ x,((F n).f x-F0.f x)^2) atTop (𝓝 0))
    (hSd : ∀ j,Tendsto (fun n=>∫ x,((F n).df j x-F0.df j x)^2) atTop (𝓝 0)) :
    let G n := actualHarrimanPhysicalConfigOption N (actualCanonicalOptionalHarriman (F n))
    let G0 := actualHarrimanPhysicalConfigOption N (actualCanonicalOptionalHarriman F0)
    Tendsto (fun n=>∫ x,((G n).value x-G0.value x)^2) atTop (𝓝 0) ∧
      ∀ i : I,Tendsto (fun n=>∫ x,((G n).jet i x-G0.jet i x)^2) atTop (𝓝 0) := by
  let G n := actualHarrimanPhysicalConfigOption N (actualCanonicalOptionalHarriman (F n))
  let G0 := actualHarrimanPhysicalConfigOption N (actualCanonicalOptionalHarriman F0)
  have hMT := actual_real_L2_mass_strong volume (fun n=>(F n).f) F0.f (fun n=>(F n).fMem) F0.fMem hS
  by_cases hm0 : 0<∫ x,(F0.f x)^2
  · have hev := hMT.eventually (lt_mem_nhds hm0)
    let F' n := if 0<∫ x,((F n).f x)^2 then F n else F0
    have hpos (n) : 0<∫ x,((F' n).f x)^2 := by
      unfold F'
      split_ifs with hp
      · exact hp
      · exact hm0
    have hfEq : ∀ᶠ n in atTop,F' n=F n := by
      filter_upwards [hev] with n hn
      simp [F',hn]
    have hS' : Tendsto (fun n=>∫ x,((F' n).f x-F0.f x)^2) atTop (𝓝 0) := by
      apply hS.congr'
      filter_upwards [hfEq] with n hn
      rw [hn]
    have hSd' j : Tendsto (fun n=>∫ x,((F' n).df j x-F0.df j x)^2) atTop (𝓝 0) := by
      apply (hSd j).congr'
      filter_upwards [hfEq] with n hn
      rw [hn]
    let H n := actualCanonicalHarrimanInput (F' n) (hpos n)
    let H0 := actualCanonicalHarrimanInput F0 hm0
    have ha := actual_canonical_Harriman_marginal_strong F' F0 hpos hm0 hS' (hSd' 0)
    have hF : Tendsto (fun n=>∫ x,((H n).f x-H0.f x)^2) atTop (𝓝 0) := by
      apply hS'.congr'
      filter_upwards [] with n
      rw [(actual_canonical_Harriman_input_spec (F' n) (hpos n)).1,
        (actual_canonical_Harriman_input_spec F0 hm0).1]
    have hDF j : Tendsto (fun n=>∫ x,((H n).df j x-H0.df j x)^2) atTop (𝓝 0) := by
      apply (hSd' j).congr'
      filter_upwards [] with n
      rw [(actual_canonical_Harriman_input_spec (F' n) (hpos n)).2.1,
        (actual_canonical_Harriman_input_spec F0 hm0).2.1]
    have hC := actual_physical_Harriman_positive_strong (N:=N) H H0 ha.1 ha.2 hF hDF
    have hEq0 : G0=H0.config N := by
      unfold G0 actualCanonicalOptionalHarriman
      rw [dif_pos hm0]
      rfl
    have hEq : ∀ᶠ n in atTop,G n=(H n).config N := by
      filter_upwards [hev,hfEq] with n hn he
      have heq : actualCanonicalOptionalHarriman (F n)=actualCanonicalOptionalHarriman (F' n) :=
        congrArg actualCanonicalOptionalHarriman he.symm
      change actualHarrimanPhysicalConfigOption N (actualCanonicalOptionalHarriman (F n))=(H n).config N
      rw [heq,actualCanonicalOptionalHarriman,dif_pos (hpos n)]
      rfl
    refine ⟨?_,fun i=>?_⟩
    · apply hC.1.congr'
      filter_upwards [hEq] with n hn
      change (∫ x,(((H n).config N).value x-(H0.config N).value x)^2)=(∫ x,((G n).value x-G0.value x)^2)
      rw [hn,hEq0]
    · apply (hC.2 i).congr'
      filter_upwards [hEq] with n hn
      change (∫ x,(((H n).config N).jet i x-(H0.config N).jet i x)^2)=(∫ x,((G n).jet i x-G0.jet i x)^2)
      rw [hn,hEq0]
  · have hz : (∫ x,(F0.f x)^2)=0 := le_antisymm (le_of_not_gt hm0) (integral_nonneg fun _=>sq_nonneg _)
    have hzero := actual_physical_root_zero_mass_jet F0 hz
    have hG0 : G0=actualZeroPhysicalConfig N d := by
      unfold G0 actualCanonicalOptionalHarriman
      rw [dif_neg hm0]
      rfl
    have hM0 : Tendsto (fun n=>∫ x,((G n).value x)^2) atTop (𝓝 0) := by
      rw [hz] at hMT
      have h := hMT.div_const (((N+1:ℕ):ℝ))
      rw [zero_div] at h
      apply h.congr'
      filter_upwards [] with n
      exact (actual_canonical_optional_Harriman_spec (N:=N) (F n)).2.2.1.symm
    refine ⟨?_,fun i=>?_⟩
    · change Tendsto (fun n=>∫ x,((G n).value x-G0.value x)^2) atTop (𝓝 0)
      rw [hG0]
      simpa only [actualZeroPhysicalConfig,Pi.zero_apply,sub_zero] using hM0
    · have hDT j : Tendsto (fun n=>∫ x,((F n).df j x)^2) atTop (𝓝 0) := by
        apply (hSd j).congr'
        filter_upwards [] with n
        apply integral_congr_ae
        filter_upwards [hzero.2 j] with x hx
        rw [hx,Pi.zero_apply,sub_zero]
      have hDTsum : Tendsto (fun n=>actualHarrimanKineticConstant N*(∑ j,∫ x,((F n).df j x)^2)) atTop (𝓝 0) := by
        simpa using (tendsto_finset_sum Finset.univ (fun j _=>hDT j)).const_mul (actualHarrimanKineticConstant N)
      have hEach (n) : (∫ x,((G n).jet i x)^2)≤actualHarrimanKineticConstant N*(∑ j,∫ x,((F n).df j x)^2) := by
        apply (Finset.single_le_sum (f:=fun i : I=>∫ x,((G n).jet i x)^2)
          (fun i _=>integral_nonneg fun _=>sq_nonneg _) (Finset.mem_univ i)).trans
        exact (actual_canonical_optional_Harriman_spec (N:=N) (F n)).2.2.2
      have h := squeeze_zero (fun n=>integral_nonneg fun _=>sq_nonneg _) hEach hDTsum
      change Tendsto (fun n=>∫ x,((G n).jet i x-G0.jet i x)^2) atTop (𝓝 0)
      rw [hG0]
      simpa only [actualZeroPhysicalConfig,Pi.zero_apply,sub_zero] using h

#print axioms actual_canonical_optional_Harriman_spec
#print axioms actual_canonical_optional_Harriman_strong
end LiebFiniteSpinSewing
