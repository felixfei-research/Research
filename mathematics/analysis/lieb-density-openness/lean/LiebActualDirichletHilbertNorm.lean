import LiebActualDirichletHarrimanSupport

/-! The real Hilbert norm preserves the actual compact-domain
Dirichlet graph, by smooth scalar regularization and strong graph
closure. Each regularized compact approximation and jet stays
inside its original compact subset; the limit loses no support
condition. This proves the literal norm closure needed in Lemma 3. -/
set_option maxHeartbeats 3600000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {d N : ℕ}
local notation "X" => (Fin (N+1)→Fin (d+1)→ℝ)
local notation "I" => (Fin (N+1)×Fin (d+1))

theorem actual_regularized_Hilbert_norm_lipschitz (ε : ℝ) (u v : H) :
    |actualRegularizedHilbertNorm ε u-actualRegularizedHilbertNorm ε v|≤‖u-v‖ := by
  let U : WithLp 2 (H×ℝ) := WithLp.toLp 2 (u,ε)
  let V : WithLp 2 (H×ℝ) := WithLp.toLp 2 (v,ε)
  have hu : ‖U‖=Real.sqrt (‖u‖^2+ε^2) := by
    rw [WithLp.prod_norm_eq_of_L2]
    simp only [U,WithLp.toLp_fst,WithLp.toLp_snd,Real.norm_eq_abs,sq_abs]
  have hv : ‖V‖=Real.sqrt (‖v‖^2+ε^2) := by
    rw [WithLp.prod_norm_eq_of_L2]
    simp only [V,WithLp.toLp_fst,WithLp.toLp_snd,Real.norm_eq_abs,sq_abs]
  have hUV : ‖U-V‖=‖u-v‖ := by
    rw [WithLp.prod_norm_eq_of_L2]
    change Real.sqrt (‖u-v‖^2+‖ε-ε‖^2)=_
    simp [Real.sqrt_sq (norm_nonneg _)]
  have h₁ := norm_sub_norm_le U V
  have h₂ := norm_sub_norm_le V U
  rw [norm_sub_rev V U] at h₂
  rw [hu,hv,hUV] at h₁ h₂
  unfold actualRegularizedHilbertNorm
  exact abs_le.mpr ⟨by linarith only [h₂],by linarith only [h₁]⟩

theorem actual_regularized_Hilbert_direction_continuous (ε : ℝ) (hε : 0<ε) :
    Continuous (actualRegularizedHilbertDirection (H:=H) ε) := by
  have h : Continuous (fun u : H=>Real.sqrt (‖u‖^2+ε^2)) :=
    Real.continuous_sqrt.comp ((continuous_norm.pow 2).add continuous_const)
  have hInv := h.inv₀ (fun x=>(Real.sqrt_pos.mpr (by positivity : 0<‖x‖^2+ε^2)).ne')
  exact hInv.smul continuous_id

theorem actual_regularized_Hilbert_norm_memLp {Q : Type*} [MeasurableSpace Q] (μ : Measure Q)
    (u : Q→H) (hu : MemLp u 2 μ) (ε : ℝ) (hε : 0<ε) :
    MemLp (fun x=>actualRegularizedHilbertNorm ε (u x)) 2 μ := by
  have hC : Continuous (actualRegularizedHilbertNorm (H:=H) ε) :=
    (Real.continuous_sqrt.comp ((continuous_norm.pow 2).add continuous_const)).sub continuous_const
  apply hu.of_le_mul (hC.comp_aestronglyMeasurable hu.aestronglyMeasurable) (c:=1)
  filter_upwards [] with x
  have h := actual_Hilbert_norm_regularized_value ε hε.le (u x)
  rw [Real.norm_eq_abs,abs_of_nonneg h.1,one_mul]
  exact h.2.1

theorem actual_regularized_Hilbert_joint_L2 {Q : Type*} [MeasurableSpace Q] (μ : Measure Q)
    (U W : ℕ→Q→H) (u w : Q→H) (hU : ∀ n,MemLp (U n) 2 μ) (hu : MemLp u 2 μ)
    (hW : ∀ n,MemLp (W n) 2 μ) (hw : MemLp w 2 μ)
    (hS : Tendsto (fun n=>∫ x,‖U n x-u x‖^2 ∂μ) atTop (𝓝 0))
    (hSd : Tendsto (fun n=>∫ x,‖W n x-w x‖^2 ∂μ) atTop (𝓝 0)) (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun n=>∫ x,(actualRegularizedHilbertNorm ε (U n x)-actualRegularizedHilbertNorm ε (u x))^2 ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun n=>∫ x,(inner ℝ (actualRegularizedHilbertDirection ε (U n x)) (W n x)-
        inner ℝ (actualRegularizedHilbertDirection ε (u x)) (w x))^2 ∂μ) atTop (𝓝 0) := by
  constructor
  · have hM n := actual_regularized_Hilbert_norm_memLp μ (U n) (hU n) ε hε
    have hm := actual_regularized_Hilbert_norm_memLp μ u hu ε hε
    have hI n := (memLp_two_iff_integrable_sq ((hM n).sub hm).aestronglyMeasurable).mp ((hM n).sub hm)
    have hD n := (memLp_two_iff_integrable_sq_norm ((hU n).sub hu).aestronglyMeasurable).mp ((hU n).sub hu)
    apply squeeze_zero (fun _=>integral_nonneg fun _=>sq_nonneg _) _ hS
    intro n
    apply integral_mono (hI n) (hD n)
    intro x
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr (actual_regularized_Hilbert_norm_lipschitz ε (U n x) (u x))
  · let UL n := (hU n).toLp (U n)
    let uL := hu.toLp u
    have hUL : Tendsto UL atTop (𝓝 uL) := actual_toLp_strong_from_squared_integral μ U u hU hu hS
    have hWI n := (memLp_two_iff_integrable_sq_norm (hW n).aestronglyMeasurable).mp (hW n)
    have hwI := (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).mp hw
    have hDiff n := (memLp_two_iff_integrable_sq_norm ((hW n).sub hw).aestronglyMeasurable).mp ((hW n).sub hw)
    apply tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨ms,hms,hAe⟩ := (tendstoInMeasure_of_tendsto_Lp (hUL.comp hns)).exists_seq_tendsto_ae
    have hAe' : ∀ᵐ x ∂μ,Tendsto (fun n=>U (ns (ms n)) x) atTop (𝓝 (u x)) := by
      have hAll : ∀ᵐ x ∂μ,∀ n,UL n x=U n x := ae_all_iff.mpr fun n=>(hU n).coeFn_toLp
      filter_upwards [hAe,hAll,hu.coeFn_toLp] with x hx hAll' hu'
      have hu'' : uL x=u x := hu'
      change Tendsto (fun n=>UL (ns (ms n)) x) atTop (𝓝 (uL x)) at hx
      simpa only [hAll',hu''] using hx
    refine ⟨ms,?_⟩
    apply actual_inner_projection_L2_continuity μ
      (fun n x=>actualRegularizedHilbertDirection ε (U (ns (ms n)) x))
      (fun x=>actualRegularizedHilbertDirection ε (u x))
      (fun n=>W (ns (ms n))) w
      (fun n x=>actual_regularized_Hilbert_direction_bound ε hε _) (fun x=>actual_regularized_Hilbert_direction_bound ε hε _)
      (fun n=>actual_regularized_Hilbert_direction_measurable μ _ (hU (ns (ms n))).aestronglyMeasurable ε)
      (actual_regularized_Hilbert_direction_measurable μ _ hu.aestronglyMeasurable ε)
      (fun n=>(hW (ns (ms n))).aestronglyMeasurable) hw.aestronglyMeasurable
      (fun n=>hWI (ns (ms n))) hwI (fun n=>hDiff (ns (ms n))) ((hSd.comp hns).comp hms.tendsto_atTop)
    filter_upwards [hAe'] with x hx
    right
    exact (actual_regularized_Hilbert_direction_continuous ε hε).tendsto (u x) |>.comp hx

theorem actual_config_Dirichlet_regularized_norm (Ω : Set X)
    (F : ActualPhysicalConfigApprox N d H) (hF : ActualConfigDirichletSupported Ω F) (ε : ℝ) (hε : 0<ε) :
    ActualConfigDirichletGraph Ω (fun x=>actualRegularizedHilbertNorm ε (F.value x))
      (fun i x=>inner ℝ (actualRegularizedHilbertDirection ε (F.value x)) (F.jet i x)) := by
  let q := actualRegularizedHilbertNorm (H:=H) ε
  let D := actualRegularizedHilbertDirection (H:=H) ε
  have hQ : Continuous q := (Real.continuous_sqrt.comp ((continuous_norm.pow 2).add continuous_const)).sub continuous_const
  have hDir := actual_regularized_Hilbert_direction_continuous (H:=H) ε hε
  have hZero : q 0=0 := by simp [q,actualRegularizedHilbertNorm,Real.sqrt_sq hε.le]
  have hDZero : D 0=0 := by simp [D,actualRegularizedHilbertDirection]
  have hAM n : MemLp (F.approx n) 2 := (F.approxContinuous n).memLp_of_hasCompactSupport (F.approxCompact n)
  have hBM n i : MemLp (F.approxJet n i) 2 := (F.approxJetContinuous n i).memLp_of_hasCompactSupport (F.approxJetCompact n i)
  let A n x := q (F.approx n x)
  let B n i x := inner ℝ (D (F.approx n x)) (F.approxJet n i x)
  let a x := q (F.value x)
  let b i x := inner ℝ (D (F.value x)) (F.jet i x)
  have hAS := (actual_regularized_Hilbert_joint_L2 volume F.approx (fun n=>F.approxJet n (0,0))
    F.value (F.jet (0,0)) hAM F.valueMem (fun n=>hBM n (0,0)) (F.jetMem (0,0)) F.approxStrong
    (F.approxJetStrong (0,0)) ε hε).1
  have hBS i := (actual_regularized_Hilbert_joint_L2 volume F.approx (fun n=>F.approxJet n i)
    F.value (F.jet i) hAM F.valueMem (fun n=>hBM n i) (F.jetMem i) F.approxStrong
    (F.approxJetStrong i) ε hε).2
  have hSupport (n) : ∃ K : Set X,IsCompact K ∧ K⊆Ω ∧ ∀ x∉K,A n x=0 ∧ ∀ i,B n i x=0 := by
    obtain ⟨K,hK,hS,hV⟩ := hF n
    refine ⟨K,hK,hS,fun x hx=>?_⟩
    have hz := hV x hx
    exact ⟨by simp only [A,hz.1,hZero],fun i=>by simp only [B,hz.1,hDZero,inner_zero_left]⟩
  have hAC n : HasCompactSupport (A n) :=
    HasCompactSupport.comp_left (F.approxCompact n) hZero
  have hBC n i : HasCompactSupport (B n i) := by
    obtain ⟨K,hK,_,hz⟩ := hSupport n
    apply HasCompactSupport.of_support_subset_isCompact hK
    intro x hx
    by_contra h
    exact hx ((hz x h).2 i)
  let G : ActualPhysicalConfigApprox N d ℝ := {
    value := a
    jet := b
    approx := A
    approxJet := B
    valueMem := actual_regularized_Hilbert_norm_memLp volume F.value F.valueMem ε hε
    jetMem := fun i=>actual_Hilbert_unit_slot_memLp volume _ (F.jet i)
      (actual_regularized_Hilbert_direction_measurable volume F.value F.valueMem.aestronglyMeasurable ε)
      (fun x=>actual_regularized_Hilbert_direction_bound ε hε _) (F.jetMem i)
    approxContinuous := fun n=>hQ.comp (F.approxContinuous n)
    approxJetContinuous := fun n i=>(hDir.comp (F.approxContinuous n)).inner (F.approxJetContinuous n i)
    approxCompact := hAC
    approxJetCompact := hBC
    approxDerivative := fun n i Y z t=>actual_regularized_Hilbert_norm_hasDerivAt
      (fun s=>F.approx n (i.1.insertNth (i.2.insertNth s z) Y))
      (fun s=>F.approxJet n i (i.1.insertNth (i.2.insertNth s z) Y))
      (fun s=>F.approxDerivative n i Y z s) ε t hε
    approxStrong := by simpa only [Real.norm_eq_abs,sq_abs] using hAS
    approxJetStrong := fun i=>by simpa only [Real.norm_eq_abs,sq_abs] using hBS i }
  exact ⟨G,rfl,rfl,hSupport⟩

theorem actual_config_Dirichlet_Hilbert_norm (Ω : Set X) (F : ActualPhysicalConfigApprox N d H)
    (hF : ActualConfigDirichletSupported Ω F) :
    ActualConfigDirichletGraph Ω F.root F.rootJet := by
  let ε (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have hε n : 0<ε n := by unfold ε; positivity
  have hεT : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hMem := actual_configuration_norm_memLp F
  apply actual_config_Dirichlet_graph_strong_closed Ω (fun n x=>actualRegularizedHilbertNorm (ε n) (F.value x))
    (fun n i x=>inner ℝ (actualRegularizedHilbertDirection (ε n) (F.value x)) (F.jet i x))
    F.root F.rootJet (fun n=>actual_config_Dirichlet_regularized_norm Ω F hF (ε n) (hε n)) hMem.1 hMem.2
  · simpa only [ActualPhysicalConfigApprox.root,Real.norm_eq_abs,sq_abs] using
      actual_Hilbert_regularized_value_L2 volume F.value F.valueMem.aestronglyMeasurable
        ((memLp_two_iff_integrable_sq_norm F.valueMem.aestronglyMeasurable).mp F.valueMem) ε hε hεT
  · intro i
    simpa only [ActualPhysicalConfigApprox.rootJet,Real.norm_eq_abs,sq_abs] using
      actual_Hilbert_regularized_gradient_L2 volume F.value (F.jet i) F.valueMem.aestronglyMeasurable
        (F.jetMem i).aestronglyMeasurable ((memLp_two_iff_integrable_sq_norm (F.jetMem i).aestronglyMeasurable).mp (F.jetMem i)) ε hε hεT

#print axioms actual_regularized_Hilbert_norm_lipschitz
#print axioms actual_regularized_Hilbert_direction_continuous
#print axioms actual_regularized_Hilbert_norm_memLp
#print axioms actual_regularized_Hilbert_joint_L2
#print axioms actual_config_Dirichlet_regularized_norm
#print axioms actual_config_Dirichlet_Hilbert_norm
end LiebFiniteSpinSewing
