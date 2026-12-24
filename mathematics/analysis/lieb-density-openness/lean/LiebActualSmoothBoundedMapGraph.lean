import LiebActualBoundedOperatorStrong

/-! A genuinely C¹ map with bounded derivative, vanishing at zero,
acts on actual physical Sobolev graphs. Compact-supported C¹ jets and
strong closure are established explicitly, not assumed chain rules
for an arbitrary weak wavefunction. -/
set_option maxHeartbeats 2200000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d : ℕ} {H G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
local notation "X" => (Fin (N+1)→Fin (d+1)→ℝ)
local notation "I" => (Fin (N+1)×Fin (d+1))

theorem actual_bounded_CLM_composition_strong
    (L : H→H→L[ℝ]G) (hL : Continuous L) (C : ℝ) (hC : 0≤C)
    (hb : ∀ x,‖L x‖≤C) (v w : ℕ→X→H) (v0 w0 : X→H)
    (hv : ∀ n,MemLp (v n) 2) (hw : ∀ n,MemLp (w n) 2) (hv0 : MemLp v0 2) (hw0 : MemLp w0 2)
    (hV : Tendsto (fun n=>∫ x,‖v n x-v0 x‖^2) atTop (𝓝 0))
    (hW : Tendsto (fun n=>∫ x,‖w n x-w0 x‖^2) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ x,‖L (v n x) (w n x)-L (v0 x) (w0 x)‖^2) atTop (𝓝 0) := by
  have hI n := (memLp_two_iff_integrable_sq_norm ((hv n).sub hv0).aestronglyMeasurable).mp ((hv n).sub hv0)
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms,hms,hPt⟩ := (actual_L2_error_tendstoInMeasure_without_limit_measurability volume
    (fun n=>v (ns n)) v0 (fun n=>hI (ns n)) (hV.comp hns)).exists_seq_tendsto_ae
  let ix n := ns (ms n)
  have hi : Tendsto ix atTop atTop := hns.comp hms.tendsto_atTop
  have hP : ∀ᵐ x ∂volume,Tendsto (fun n=>L (v (ix n) x)) atTop (𝓝 (L (v0 x))) := by
    filter_upwards [hPt] with x hx
    exact (hL.tendsto _).comp hx
  refine ⟨ms,?_⟩
  exact actual_bounded_CLM_L2_strong volume (fun n x=>L (v (ix n) x)) (fun x=>L (v0 x))
    (fun n=>w (ix n)) w0 C hC (fun n x=>hb _) (fun x=>hb _)
    (fun n=>hL.comp_aestronglyMeasurable (hv (ix n)).aestronglyMeasurable)
    (hL.comp_aestronglyMeasurable hv0.aestronglyMeasurable) (fun n=>hw (ix n)) hw0 (hW.comp hi) hP

theorem actual_smooth_bounded_map_Dirichlet_graph (Ω : Set X)
    (F : ActualPhysicalConfigApprox N d H) (hF : ActualConfigDirichletSupported Ω F)
    (T : H→G) (L : H→H→L[ℝ]G) (C : NNReal)
    (hT : ∀ x,HasFDerivAt T (L x) x) (hL : Continuous L) (hb : ∀ x,‖L x‖≤C)
    (h0 : T 0=0) :
    ∃ Gf : ActualPhysicalConfigApprox N d G,ActualConfigDirichletSupported Ω Gf ∧
       Gf.value=(fun x=>T (F.value x)) ∧ Gf.jet=(fun i x=>L (F.value x) (F.jet i x)) := by
  have hLip : LipschitzWith C T := lipschitzWith_of_nnnorm_fderiv_le
    (fun x=>(hT x).differentiableAt) (fun x=>by
      rw [(hT x).fderiv]
      exact hb x)
  have hCont : Continuous T := hLip.continuous
  have hValMem {v:X→H} (hv : MemLp v 2) : MemLp (fun x=>T (v x)) 2 := by
    apply hv.of_le_mul (hCont.comp_aestronglyMeasurable hv.aestronglyMeasurable) (c:=(C:ℝ))
    filter_upwards [] with x
    have h := hLip.norm_sub_le (v x) 0
    simpa [h0] using h
  have hEval : Continuous (fun p : (H→L[ℝ]G)×H=>p.1 p.2) := continuous_fst.clm_apply continuous_snd
  have hJetMem {v w:X→H} (hv : MemLp v 2) (hw : MemLp w 2) : MemLp (fun x=>L (v x) (w x)) 2 := by
    apply hw.of_le_mul (hEval.comp_aestronglyMeasurable ((hL.comp_aestronglyMeasurable hv.aestronglyMeasurable).prodMk hw.aestronglyMeasurable)) (c:=(C:ℝ))
    filter_upwards [] with x
    exact ((L (v x)).le_opNorm (w x)).trans (mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _))
  have hAm n : MemLp (F.approx n) 2 := (F.approxContinuous n).memLp_of_hasCompactSupport (F.approxCompact n)
  have hAj n i : MemLp (F.approxJet n i) 2 := (F.approxJetContinuous n i).memLp_of_hasCompactSupport (F.approxJetCompact n i)
  have hVS : Tendsto (fun n=>∫ x,‖T (F.approx n x)-T (F.value x)‖^2) atTop (𝓝 0) := by
    have hUp n : (∫ x,‖T (F.approx n x)-T (F.value x)‖^2)≤(C:ℝ)^2*(∫ x,‖F.approx n x-F.value x‖^2) := by
      rw [←integral_const_mul]
      have hm := (hValMem (hAm n)).sub (hValMem F.valueMem)
      have hm0 := (hAm n).sub F.valueMem
      apply integral_mono ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm)
        (((memLp_two_iff_integrable_sq_norm hm0.aestronglyMeasurable).mp hm0).const_mul _)
      intro x
      simpa only [mul_pow] using (sq_le_sq₀ (norm_nonneg _) (mul_nonneg C.coe_nonneg (norm_nonneg _))).mpr (hLip.norm_sub_le _ _)
    exact squeeze_zero (fun _=>integral_nonneg fun _=>sq_nonneg _) hUp
      (by simpa only [mul_zero] using F.approxStrong.const_mul ((C:ℝ)^2))
  let Q : ActualPhysicalConfigApprox N d G := {
    value := fun x=>T (F.value x)
    jet := fun i x=>L (F.value x) (F.jet i x)
    approx := fun n x=>T (F.approx n x)
    approxJet := fun n i x=>L (F.approx n x) (F.approxJet n i x)
    valueMem := hValMem F.valueMem
    jetMem := fun i=>hJetMem F.valueMem (F.jetMem i)
    approxContinuous := fun n=>hCont.comp (F.approxContinuous n)
    approxJetContinuous := fun n i=>(hL.comp (F.approxContinuous n)).clm_apply (F.approxJetContinuous n i)
    approxCompact := by
      intro n
      apply HasCompactSupport.intro (F.approxCompact n).isCompact
      intro x hx
      have hz := image_eq_zero_of_notMem_tsupport hx
      simp [hz,h0]
    approxJetCompact := by
      intro n i
      apply HasCompactSupport.intro (F.approxJetCompact n i).isCompact
      intro x hx
      have hz := image_eq_zero_of_notMem_tsupport hx
      simp [hz]
    approxDerivative := by
      intro n i Y z t
      exact (hT _).comp_hasDerivAt t (F.approxDerivative n i Y z t)
    approxStrong := hVS
    approxJetStrong := fun i=>actual_bounded_CLM_composition_strong L hL C C.coe_nonneg hb F.approx
      (fun n=>F.approxJet n i) F.value (F.jet i) hAm (fun n=>hAj n i) F.valueMem (F.jetMem i)
      F.approxStrong (F.approxJetStrong i) }
  refine ⟨Q,?_,rfl,rfl⟩
  intro n
  obtain ⟨S,hS,hSO,hz⟩ := hF n
  refine ⟨S,hS,hSO,?_⟩
  intro x hx
  exact ⟨by simp [Q,(hz x hx).1,h0],fun i=>by simp [Q,(hz x hx).2 i]⟩
#print axioms actual_bounded_CLM_composition_strong
#print axioms actual_smooth_bounded_map_Dirichlet_graph
end LiebFiniteSpinSewing
