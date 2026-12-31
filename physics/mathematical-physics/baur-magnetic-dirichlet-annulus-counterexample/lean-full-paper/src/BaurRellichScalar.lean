import BaurRellichWeak
noncomputable section
open Real Set Filter MeasureTheory FermionicCompactness
open scoped Topology ENNReal NNReal BigOperators
namespace BaurAnnulus
set_option maxHeartbeats 1800000

theorem baur_rellich_component_memLp (P:ℂ→L[ℝ]ℝ) {f:ℂ→ℂ} (hf:MemLp f 2 volume):
    MemLp (baurRellichComponent P f) 2 volume :=
  (hf.continuousLinearMap_comp P).comp_measurePreserving baur_rellich_measure_preserving

theorem baur_rellich_jet_memLp (P:ℂ→L[ℝ]ℝ) {f:ℂ→ℂ} (hf:ContDiff ℝ 2 f) (hc:HasCompactSupport f) (p:PhysicalAxis 1 0):
    MemLp (baurRellichJet P f p) 2 volume :=
  ((baur_plane_D_memLp hf hc _).continuousLinearMap_comp P).comp_measurePreserving baur_rellich_measure_preserving

def baurRellichComponentLp (P:ℂ→L[ℝ]ℝ) (f:ℂ→ℂ) (hf:MemLp f 2 volume):Lp ℝ 2 (volume:Measure BaurConfig) :=
  (baur_rellich_component_memLp P hf).toLp _

theorem baur_rellich_component_bound (P:ℂ→L[ℝ]ℝ) (hP:∀ z,|P z|≤‖z‖)
    {f:ℂ→ℂ} (hf:MemLp f 2 volume):
    (∫ X:BaurConfig,(baurRellichComponent P f X)^2)≤∫ z:ℂ,‖f z‖^2 := by
  rw [baur_rellich_component_integral]
  apply integral_mono ((hf.continuousLinearMap_comp P).integrable_norm_pow (p:=2) (by norm_num) |>.congr
    (ae_of_all _ fun z=>by simp [Real.norm_eq_abs,sq_abs])) (hf.integrable_norm_pow (p:=2) (by norm_num))
  intro z
  have H:=pow_le_pow_left₀ (abs_nonneg (P (f z))) (hP (f z)) 2
  simpa [sq_abs] using H

theorem baur_rellich_jet_bound (P:ℂ→L[ℝ]ℝ) (hP:∀ z,|P z|≤‖z‖)
    {f:ℂ→ℂ} (hf:ContDiff ℝ 2 f) (hc:HasCompactSupport f) (p:PhysicalAxis 1 0):
    (∫ X:BaurConfig,(baurRellichJet P f p X)^2)≤
      (∫ z:ℂ,‖baurPlaneD f 1 z‖^2)+(∫ z:ℂ,‖baurPlaneD f Complex.I z‖^2) := by
  rw [baur_rellich_jet_integral,baur_rellich_direction_value]
  have H(v:ℂ):(∫ z:ℂ,(P (fderiv ℝ f z v))^2)≤∫ z:ℂ,‖baurPlaneD f v z‖^2 := by
    have hm:=baur_plane_D_memLp hf hc v
    apply integral_mono (((hm.continuousLinearMap_comp P).integrable_norm_pow (p:=2) (by norm_num)).congr
      (ae_of_all _ fun z=>by simp [baurPlaneD,Real.norm_eq_abs,sq_abs])) (hm.integrable_norm_pow (p:=2) (by norm_num))
    intro z
    simpa [baurPlaneD,sq_abs] using pow_le_pow_left₀ (abs_nonneg (P (fderiv ℝ f z v))) (hP _) 2
  split
  · exact (H 1).trans (le_add_of_nonneg_right (integral_nonneg fun _=>sq_nonneg _))
  · exact (H Complex.I).trans (le_add_of_nonneg_left (integral_nonneg fun _=>sq_nonneg _))

theorem baur_rellich_scalar_subsequence (P:ℂ→L[ℝ]ℝ) (hP:∀ z,|P z|≤‖z‖)
    (f:ℕ→ℂ→ℂ) (hf:∀ n,ContDiff ℝ 2 (f n)) (hc:∀ n,HasCompactSupport (f n))
    (A K R:ℝ) (hK:0≤K) (hR:0<R)
    (hMass:∀ n,∫ z:ℂ,‖f n z‖^2≤A)
    (hEnergy:∀ n,(∫ z:ℂ,‖baurPlaneD (f n) 1 z‖^2)+(∫ z:ℂ,‖baurPlaneD (f n) Complex.I z‖^2)≤K)
    (hSupport:∀ n z,R≤‖z‖→f n z=0):
    ∃ ψ:Lp ℝ 2 (volume:Measure BaurConfig),∃ φ:ℕ→ℕ,StrictMono φ ∧
      Tendsto (fun n=>baurRellichComponentLp P (f (φ n)) ((hf _).continuous.memLp_of_hasCompactSupport (hc _))) atTop (𝓝 ψ) := by
  let U:=fun n=>baurRellichComponent P (f n)
  let G:=fun n p=>baurRellichJet P (f n) p
  have hU(n:ℕ):MemLp (U n) 2 volume:=baur_rellich_component_memLp P ((hf n).continuous.memLp_of_hasCompactSupport (hc n))
  have hUm(n:ℕ):Measurable (U n):=(P.continuous.comp ((hf n).continuous.comp baurRellichCLE.continuous)).measurable
  have hUi(n:ℕ):Integrable (fun X:BaurConfig=>U n X^2) volume:=by
    simpa [Real.norm_eq_abs,sq_abs] using (hU n).integrable_norm_pow (p:=2) (by norm_num)
  have hGi(n:ℕ)(p:PhysicalAxis 1 0):Measurable (G n p) ∧ Integrable (fun X:BaurConfig=>G n p X^2) volume ∧
      FermionicReservoir.IsWeakDirectionalDerivative (μ:=volume) (FermionicReservoir.latticeCoordinateDirection p.1 p.2) (U n) (G n p) := by
    have H:=((hf n).continuous_fderiv (by norm_num : (1:WithTop ℕ∞)≤2)).clm_apply (continuous_const (y:=baurRellichCLE (FermionicReservoir.latticeCoordinateDirection p.1 p.2)))
    refine ⟨(P.continuous.comp (H.comp baurRellichCLE.continuous)).measurable,?_,baur_rellich_weak P (hf n) (hc n) p⟩
    simpa [G,Real.norm_eq_abs,sq_abs] using (baur_rellich_jet_memLp P (hf n) (hc n) p).integrable_norm_pow (p:=2) (by norm_num)
  have hA(n:ℕ):(∫ X:BaurConfig,U n X^2)≤A:=(baur_rellich_component_bound P hP ((hf n).continuous.memLp_of_hasCompactSupport (hc n))).trans (hMass n)
  have hE(n:ℕ):(∑ p:PhysicalAxis 1 0,∫ X:BaurConfig,G n p X^2)≤2*K:=by
    have H:=Finset.sum_le_card_nsmul Finset.univ (fun p:PhysicalAxis 1 0=>∫ X:BaurConfig,G n p X^2) K
      (fun p _=>(baur_rellich_jet_bound P hP (hf n) (hc n) p).trans (hEnergy n))
    simpa [PhysicalAxis,nsmul_eq_mul] using H
  have hT:∀ η:ℝ,0<η→∃ S:ℝ,0<S ∧ ∀ n,(∫ X in (configurationCube 1 0 (-S) S)ᶜ,U n X^2)≤η:=by
    intro η hη
    refine ⟨R,hR,fun n=>?_⟩
    have H:(∫ X in (configurationCube 1 0 (-R) R)ᶜ,U n X^2)=0:=by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro X hX
      have hZ:R≤‖baurRellichCLE X‖:=le_of_not_gt (fun h=>hX (baur_rellich_cube_support R X h))
      simp [U,baurRellichComponent,hSupport n _ hZ]
    rw [H];exact hη.le
  obtain ⟨ψ,φ,hφ,hlim⟩:=strongL2_subsequence_of_physical_weak_kinetic_and_cube_tightness U hUm hUi G hGi A (2*K)
    (by positivity) hA hE hT
  refine ⟨ψ,φ,hφ,?_⟩
  exact hlim

#print axioms baur_rellich_component_bound
#print axioms baur_rellich_jet_bound
#print axioms baur_rellich_scalar_subsequence
end BaurAnnulus
