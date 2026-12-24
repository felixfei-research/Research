import LiebActualCanonicalFillerSmoothDomainMain

/-! Exact strong Sobolev and compact-domain graph stability under continuous
real-linear maps between physical Hilbert fibres, including projections
and a real-valued filler embedded in an arbitrary complex fibre. -/
noncomputable section
open MeasureTheory Filter Set Topology ContinuousLinearMap
open scoped ENNReal ContDiff
namespace LiebFiniteSpinSewing
variable {d N : ℕ} {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]
local notation "X" => (Fin (N+1)→Fin (d+1)→ℝ)
local notation "I" => (Fin (N+1)×Fin (d+1))

theorem actual_clm_L2_strong (L : H→L[ℝ] K) (F : ℕ→X→H) (f : X→H)
    (hF : ∀ n,MemLp (F n) 2) (hf : MemLp f 2)
    (hS : Tendsto (fun n=>∫ x,‖F n x-f x‖^2) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ x,‖L (F n x)-L (f x)‖^2) atTop (𝓝 0) := by
  have hI n := (memLp_two_iff_integrable_sq_norm
      (((hF n).continuousLinearMap_comp L).sub (hf.continuousLinearMap_comp L)).aestronglyMeasurable).mp
      (((hF n).continuousLinearMap_comp L).sub (hf.continuousLinearMap_comp L))
  have hJ n := (memLp_two_iff_integrable_sq_norm ((hF n).sub hf).aestronglyMeasurable).mp ((hF n).sub hf)
  have hB n : (∫ x,‖L (F n x)-L (f x)‖^2)≤‖L‖^2*(∫ x,‖F n x-f x‖^2) := by
    rw [← integral_const_mul]
    apply integral_mono (hI n) ((hJ n).const_mul _)
    intro x
    change ‖L (F n x)-L (f x)‖^2≤‖L‖^2*‖F n x-f x‖^2
    rw [← map_sub]
    calc
      _≤(‖L‖*‖F n x-f x‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm _) _
      _=_ := by ring
  have hT : Tendsto (fun n=>‖L‖^2*(∫ x,‖F n x-f x‖^2)) atTop (𝓝 0) := by
    simpa using hS.const_mul (‖L‖^2)
  exact squeeze_zero (fun _=>integral_nonneg fun _=>sq_nonneg _) hB hT

def ActualPhysicalConfigApprox.mapCLM (F : ActualPhysicalConfigApprox N d H) (L : H→L[ℝ] K) :
    ActualPhysicalConfigApprox N d K where
  value x := L (F.value x)
  jet i x := L (F.jet i x)
  approx n x := L (F.approx n x)
  approxJet n i x := L (F.approxJet n i x)
  valueMem := F.valueMem.continuousLinearMap_comp L
  jetMem i := (F.jetMem i).continuousLinearMap_comp L
  approxContinuous n := L.continuous.comp (F.approxContinuous n)
  approxJetContinuous n i := L.continuous.comp (F.approxJetContinuous n i)
  approxCompact n := HasCompactSupport.intro (F.approxCompact n).isCompact (fun x hx=>by
    have h : F.approx n x=0 := by by_contra hn; exact hx (subset_closure hn)
    rw [h,map_zero])
  approxJetCompact n i := HasCompactSupport.intro (F.approxJetCompact n i).isCompact (fun x hx=>by
    have h : F.approxJet n i x=0 := by by_contra hn; exact hx (subset_closure hn)
    rw [h,map_zero])
  approxDerivative n i Y z t := L.hasFDerivAt.comp_hasDerivAt t (F.approxDerivative n i Y z t)
  approxStrong := actual_clm_L2_strong L F.approx F.value
    (fun n=>(F.approxContinuous n).memLp_of_hasCompactSupport (F.approxCompact n)) F.valueMem F.approxStrong
  approxJetStrong i := actual_clm_L2_strong L (fun n=>F.approxJet n i) (F.jet i)
    (fun n=>(F.approxJetContinuous n i).memLp_of_hasCompactSupport (F.approxJetCompact n i)) (F.jetMem i)
    (F.approxJetStrong i)

theorem actual_smooth_Dirichlet_map_CLM [CompleteSpace H] [CompleteSpace K]
    (Ω : Set X) (v : X→H) (w : I→X→H) (L : H→L[ℝ] K)
    (h : ActualConfigSmoothDirichletGraph Ω v w) :
    ActualConfigSmoothDirichletGraph Ω (fun x=>L (v x)) (fun i x=>L (w i x)) := by
  obtain ⟨F,rfl,rfl,hS,hA,hD⟩ := h
  refine ⟨F.mapCLM L,rfl,rfl,?_,fun n=>L.contDiff.comp (hA n),fun n i=>L.contDiff.comp (hD n i)⟩
  intro n
  obtain ⟨Kc,hKc,hSub,hSupp⟩ := hS n
  refine ⟨Kc,hKc,hSub,fun x hx=>?_⟩
  have h' := hSupp x hx
  change L (F.approx n x)=0 ∧ ∀ i,L (F.approxJet n i x)=0
  exact ⟨by rw [h'.1,map_zero],fun i=>by rw [h'.2 i,map_zero]⟩

#print axioms actual_clm_L2_strong
#print axioms ActualPhysicalConfigApprox.mapCLM
#print axioms actual_smooth_Dirichlet_map_CLM
end LiebFiniteSpinSewing
