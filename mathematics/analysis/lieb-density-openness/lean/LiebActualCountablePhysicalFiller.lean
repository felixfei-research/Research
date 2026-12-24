import LiebActualCountableNormStrong

/-! The physical scalar signed countable pure filler is an actual
strong weak-graph limit of all finite-headed Harriman families.
Exact component energy summability supplies the limit, including
the inner-product gradient at zeros and signed chamber isometry. -/
set_option maxHeartbeats 3600000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d : ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "I" => (Fin (N+1)×Fin (d+1))

theorem actual_finite_head_root_matches
    (F : ℕ→ActualPhysicalConfigApprox N d ℝ) (n : ℕ) (x : X) :
    (actualFiniteConfigApprox (fun k : Fin n=>F k)).root x=actualFiniteHeadRoot (fun k=>(F k).value) n x := by
  change ‖actualFiniteConfigVector (fun k : Fin n=>(F k).value) x‖=_
  rw [EuclideanSpace.norm_eq]
  simp only [actualFiniteHeadRoot,actualFiniteConfigVector,PiLp.toLp_apply,Real.norm_eq_abs,sq_abs]
  rw [Fin.sum_univ_eq_sum_range (fun k=>(F k).value x^2) n]

theorem actual_finite_head_root_jet_matches
    (F : ℕ→ActualPhysicalConfigApprox N d ℝ) (n : ℕ) (i : I) (x : X) :
    (actualFiniteConfigApprox (fun k : Fin n=>F k)).rootJet i x=
      actualFiniteHeadRootJet (fun k=>(F k).value) (fun k=>(F k).jet i) n x := by
  let P := actualFiniteConfigApprox (fun k : Fin n=>F k)
  change inner ℝ (actualHilbertDirection (P.value x)) (P.jet i x)=_
  rw [actualHilbertDirection,real_inner_smul_left]
  change (P.root x)⁻¹*inner ℝ (actualFiniteConfigVector (fun k : Fin n=>(F k).value) x)
    (actualFiniteConfigVector (fun k : Fin n=>(F k).jet i) x)=_
  rw [actual_finite_head_root_matches F n x,PiLp.inner_apply]
  simp only [actualFiniteConfigVector,PiLp.toLp_apply,RCLike.inner_apply,actualFiniteHeadRootJet,div_eq_mul_inv]
  simp_rw [starRingEnd_apply,star_trivial]
  rw [Fin.sum_univ_eq_sum_range (fun k=>(F k).jet i x*(F k).value x) n]
  simp_rw [mul_comm ((F _).jet i x) ((F _).value x)]
  ring

theorem actual_particle_chamber_sign_measurable :
    Measurable (actualParticleChamberSign N d) := by
  unfold actualParticleChamberSign literalWallSign
  have h := Finset.measurable_prod (actualOrderedParticleWalls N)
    (fun p _=>(actualParticleWall (d:=d) p.1 p.2).continuous.measurable)
  exact h.div (continuous_abs.measurable.comp h)

theorem actual_particle_chamber_sign_bound (x : X) :
    |actualParticleChamberSign N d x|≤1 := actual_wall_sign_bound _

theorem actual_particle_chamber_sign_sq_ae :
    ∀ᵐ x : X,(actualParticleChamberSign N d x)^2=1 := by
  have h : ∀ᵐ x : X,∀ p : Fin (N+1)×Fin (N+1),p.1<p.2→actualParticleWall p.1 p.2 x≠0 := by
    apply ae_all_iff.mpr
    intro p
    by_cases hp:p.1<p.2
    · filter_upwards [actual_particle_wall_ae_nonzero (d:=d) p.1 p.2 hp.ne] with x hx _
      exact hx
    · exact ae_of_all _ (fun _ h=>False.elim (hp h))
  filter_upwards [h] with x hx
  have hp : (∏ p∈actualOrderedParticleWalls N,actualParticleWall p.1 p.2 x)≠0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    exact hx p (Finset.mem_filter.mp hp).2
  have hh := actual_wall_sign_abs_one hp
  rw [←sq_abs (actualParticleChamberSign N d x)]
  change |literalWallSign (∏ p∈actualOrderedParticleWalls N,actualParticleWall p.1 p.2 x)|^2=1
  rw [hh]
  norm_num

theorem actual_fixed_real_sign_strong
    {Q : Type*} [MeasurableSpace Q] (μ : Measure Q) (χ : Q→ℝ) (F : ℕ→Q→ℝ) (f : Q→ℝ)
    (hχ : Measurable χ) (hB : ∀ x,|χ x|≤1) (hF : ∀ n,MemLp (F n) 2 μ) (hf : MemLp f 2 μ)
    (hS : Tendsto (fun n=>∫ x,(F n x-f x)^2 ∂μ) atTop (𝓝 0)) :
    MemLp (fun x=>χ x*f x) 2 μ ∧ (∀ n,MemLp (fun x=>χ x*F n x) 2 μ) ∧
      Tendsto (fun n=>∫ x,(χ x*F n x-χ x*f x)^2 ∂μ) atTop (𝓝 0) := by
  have hm (g : Q→ℝ) (hg : MemLp g 2 μ) : MemLp (fun x=>χ x*g x) 2 μ := by
    apply hg.of_le_mul (hχ.aestronglyMeasurable.mul hg.aestronglyMeasurable) (c:=1)
    filter_upwards [] with x
    change ‖χ x*g x‖≤_
    rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)
  have hp (n) := (hm (F n) (hF n)).sub (hm f hf)
  have hI (n) := (memLp_two_iff_integrable_sq ((hF n).sub hf).aestronglyMeasurable).mp ((hF n).sub hf)
  have hIp (n) := (memLp_two_iff_integrable_sq (hp n).aestronglyMeasurable).mp (hp n)
  have hLe (n) : (∫ x,(χ x*F n x-χ x*f x)^2 ∂μ)≤∫ x,(F n x-f x)^2 ∂μ := by
    apply integral_mono (hIp n) (hI n)
    intro x
    change (χ x*F n x-χ x*f x)^2≤(F n x-f x)^2
    rw [←mul_sub,mul_pow]
    have hs : (χ x)^2≤1 := by simpa using (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr (hB x)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hs (sq_nonneg (F n x-f x))
  exact ⟨hm f hf,fun n=>hm (F n) (hF n),squeeze_zero (fun _=>integral_nonneg fun _=>sq_nonneg _) hLe hS⟩

theorem actual_countable_Harriman_signed_filler_physical
    (H : ℕ→Option (ActualHarrimanPhysicalInput d))
    (hMass : Summable (fun k=>∫ x,((actualHarrimanPhysicalConfigOption N (H k)).value x)^2))
    (hEnergy : ∀ i : I,Summable (fun k=>∫ x,((actualHarrimanPhysicalConfigOption N (H k)).jet i x)^2))
    (ε : ℕ→ℝ) (hε : ∀ n,0<ε n) (hεL : Tendsto ε atTop (𝓝 0)) :
    let F := fun k=>actualHarrimanPhysicalConfigOption N (H k)
    let V (x : X) := actualParticleChamberSign N d x*actualCountableRoot (fun k=>(F k).value) x
    let W (i : I) (x : X) := actualParticleChamberSign N d x*actualCountableRootJet (fun k=>(F k).value) (fun k=>(F k).jet i) x
    MemLp V 2 ∧ (∀ i,MemLp (W i) 2) ∧
      ActualConfigurationScalarPair volume (fun φ : ActualScalarSmoothTest X=>φ.value)
        (fun i φ x=>fderiv ℝ φ.value x (actualParticleCoordinateDirection i.1 i.2)) V W ∧
      (∫ x,(V x)^2)=∑' k,∫ x,((F k).value x)^2 ∧
      (∀ i,(∫ x,(W i x)^2)≤∑' k,∫ x,((F k).jet i x)^2) := by
  let F := fun k=>actualHarrimanPhysicalConfigOption N (H k)
  let v k := (F k).value
  let w (i : I) k := (F k).jet i
  let χ := actualParticleChamberSign N d
  have hM (k) : Measurable (v k) := by
    cases h:H k with
    | none => simp [v,F,actualHarrimanPhysicalConfigOption,actualZeroPhysicalConfig,h]; exact measurable_const
    | some A => simpa [v,F,actualHarrimanPhysicalConfigOption,h] using (actual_harriman_physical_input_measurable (N:=N) A).1
  have hDM (i k) : Measurable (w i k) := by
    cases h:H k with
    | none => simp [w,F,actualHarrimanPhysicalConfigOption,actualZeroPhysicalConfig,h]; exact measurable_const
    | some A => simpa [w,F,actualHarrimanPhysicalConfigOption,h] using (actual_harriman_physical_input_measurable (N:=N) A).2 i
  have hI (k) := (memLp_two_iff_integrable_sq (F k).valueMem.aestronglyMeasurable).mp (F k).valueMem
  have hDI (i k) := (memLp_two_iff_integrable_sq ((F k).jetMem i).aestronglyMeasurable).mp ((F k).jetMem i)
  have hNorm (i : I) := actual_countable_norm_and_jet_strong volume v (w i) hM (hDM i) hI (hDI i) hMass (hEnergy i)
  let i0 : I := (0,0)
  let R n x := χ x*actualFiniteHeadRoot v n x
  let S n i x := χ x*actualFiniteHeadRootJet v (w i) n x
  let V x := χ x*actualCountableRoot v x
  let W i x := χ x*actualCountableRootJet v (w i) x
  have hR := actual_fixed_real_sign_strong volume χ (actualFiniteHeadRoot v) (actualCountableRoot v)
    actual_particle_chamber_sign_measurable actual_particle_chamber_sign_bound (hNorm i0).2.2.1 (hNorm i0).1 (hNorm i0).2.2.2.2.1
  have hS (i) := actual_fixed_real_sign_strong volume χ (actualFiniteHeadRootJet v (w i)) (actualCountableRootJet v (w i))
    actual_particle_chamber_sign_measurable actual_particle_chamber_sign_bound (hNorm i).2.2.2.1 (hNorm i).2.1 (hNorm i).2.2.2.2.2.1
  have hFinite (n) : ActualConfigurationScalarPair volume (fun φ : ActualScalarSmoothTest X=>φ.value)
      (fun i φ x=>fderiv ℝ φ.value x (actualParticleCoordinateDirection i.1 i.2)) (R n) (S n) := by
    have h := (actual_finite_Harriman_signed_filler_physical (N:=N) (fun k : Fin n=>H k) ε hε hεL).2.2.1
    have hV (x : X) := actual_finite_head_root_matches F n x
    have hD (i : I) (x : X) := actual_finite_head_root_jet_matches F n i x
    change ActualConfigurationScalarPair volume _ _
      (fun x=>χ x*(actualFiniteConfigApprox (fun k : Fin n=>F k)).root x)
      (fun i x=>χ x*(actualFiniteConfigApprox (fun k : Fin n=>F k)).rootJet i x) at h
    simp_rw [hV,hD] at h
    exact h
  have hWeak := actual_configuration_scalar_pair_strong_limit volume
    (fun φ : ActualScalarSmoothTest X=>φ.value)
    (fun i φ x=>fderiv ℝ φ.value x (actualParticleCoordinateDirection i.1 i.2))
    (actual_smooth_test_value_L2 volume)
    (fun i φ=>actual_smooth_test_direction_L2 volume φ (actualParticleCoordinateDirection i.1 i.2))
    R S V W hR.2.1 (fun n i=>(hS i).2.1 n) hR.1 (fun i=>(hS i).1)
    hR.2.2 (fun i=>(hS i).2.2) hFinite
  refine ⟨hR.1,fun i=>(hS i).1,hWeak,?_,fun i=>?_⟩
  · have he : (fun x=>(V x)^2)=ᵐ[volume] fun x=>(actualCountableRoot v x)^2 := by
      filter_upwards [actual_particle_chamber_sign_sq_ae (N:=N) (d:=d)] with x hx
      change (χ x*actualCountableRoot v x)^2=_
      rw [mul_pow,hx,one_mul]
    change (∫ x,(V x)^2)=_
    exact (integral_congr_ae he).trans (hNorm i0).2.2.2.2.2.2.1
  · have he : (fun x=>(W i x)^2)=ᵐ[volume] fun x=>(actualCountableRootJet v (w i) x)^2 := by
      filter_upwards [actual_particle_chamber_sign_sq_ae (N:=N) (d:=d)] with x hx
      change (χ x*actualCountableRootJet v (w i) x)^2=_
      rw [mul_pow,hx,one_mul]
    change (∫ x,(W i x)^2)≤_
    exact (integral_congr_ae he).trans_le (hNorm i).2.2.2.2.2.2.2

#print axioms actual_finite_head_root_matches
#print axioms actual_finite_head_root_jet_matches
#print axioms actual_particle_chamber_sign_measurable
#print axioms actual_particle_chamber_sign_bound
#print axioms actual_particle_chamber_sign_sq_ae
#print axioms actual_fixed_real_sign_strong
#print axioms actual_countable_Harriman_signed_filler_physical
end LiebFiniteSpinSewing
