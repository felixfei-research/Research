import LiebActualPhysicalLatticeFillerMain

/-! The same concrete physical localized roots vary jointly
strongly in all coordinate jets when the positive radius varies.
Signed cutoff derivatives use true bounded multiplier DCT. -/
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
theorem actual_signed_multiplier_L2_continuity
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (B : ℕ→X→ℝ) (b : X→ℝ) (V : ℕ→X→ℝ) (v : X→ℝ) (K : ℝ) (hK : 0≤K)
    (hB : ∀ n x,‖B n x‖≤K) (hb : ∀ x,‖b x‖≤K)
    (hBM : ∀ n,AEStronglyMeasurable (B n) μ) (hbm : AEStronglyMeasurable b μ)
    (hVM : ∀ n,AEStronglyMeasurable (V n) μ) (hvm : AEStronglyMeasurable v μ)
    (hvI : Integrable (fun x=>‖v x‖^2) μ)
    (hDiff : ∀ n,Integrable (fun x=>‖V n x-v x‖^2) μ)
    (hStrong : Tendsto (fun n=>∫ x,‖V n x-v x‖^2 ∂μ) atTop (𝓝 0))
    (hLim : ∀ᵐ x ∂μ,Tendsto (fun n=>B n x) atTop (𝓝 (b x))) :
    Tendsto (fun n=>∫ x,‖B n x*V n x-b x*v x‖^2 ∂μ) atTop (𝓝 0) := by
  let A (n : ℕ) (x : X) := B n x*(V n x-v x)
  let D (n : ℕ) (x : X) := (B n x-b x)*v x
  have hA (n x) : ‖A n x‖^2≤K^2*‖V n x-v x‖^2 := by
    unfold A
    rw [norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (norm_nonneg _) hK).mpr (hB n x)) (sq_nonneg _)
  have hD (n x) : ‖D n x‖^2≤(2*K)^2*‖v x‖^2 := by
    have h : ‖B n x-b x‖≤2*K := (norm_sub_le (B n x) (b x)).trans (by linarith only [hB n x,hb x])
    unfold D
    rw [norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h) (sq_nonneg _)
  have hAm (n) : AEStronglyMeasurable (A n) μ := (hBM n).mul ((hVM n).sub hvm)
  have hDm (n) : AEStronglyMeasurable (D n) μ := ((hBM n).sub hbm).mul hvm
  have hAI (n) : Integrable (fun x=>‖A n x‖^2) μ := by
    apply ((hDiff n).const_mul (K^2)).mono' ((hAm n).norm.pow 2)
    filter_upwards [] with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hA n x
  have hDI (n) : Integrable (fun x=>‖D n x‖^2) μ := by
    apply (hvI.const_mul ((2*K)^2)).mono' ((hDm n).norm.pow 2)
    filter_upwards [] with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hD n x
  have hAS : Tendsto (fun n=>∫ x,‖A n x‖^2 ∂μ) atTop (𝓝 0) := by
    have hTop : Tendsto (fun n=>K^2*(∫ x,‖V n x-v x‖^2 ∂μ)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x:=K^2)).mul hStrong
    apply squeeze_zero (fun _=>integral_nonneg fun _=>sq_nonneg _) _ hTop
    intro n
    have h := integral_mono (hAI n) ((hDiff n).const_mul (K^2)) (hA n)
    change (∫ x,‖A n x‖^2 ∂μ)≤∫ x,K^2*‖V n x-v x‖^2 ∂μ at h
    rwa [integral_const_mul] at h
  have hDL : ∀ᵐ x ∂μ,Tendsto (fun n=>‖D n x‖^2) atTop (𝓝 (0:ℝ)) := by
    filter_upwards [hLim] with x hx
    simpa only [D,sub_self,zero_mul,norm_zero,zero_pow (by norm_num : (2:ℕ)≠0)] using
      (((hx.sub (tendsto_const_nhds (x:=b x))).mul (tendsto_const_nhds (x:=v x))).norm.pow 2)
  have hDS : Tendsto (fun n=>∫ x,‖D n x‖^2 ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (fun x=>(2*K)^2*‖v x‖^2)
      (fun n=>(hDm n).norm.pow 2) (hvI.const_mul ((2*K)^2))
      (fun n=>Filter.Eventually.of_forall fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact hD n x) hDL
    simpa only [integral_zero] using h
  have hEq (n x) : B n x*V n x-b x*v x=A n x+D n x := by
    unfold A D
    ring
  have hP (n x) : ‖B n x*V n x-b x*v x‖^2≤2*‖A n x‖^2+2*‖D n x‖^2 := by
    rw [hEq]
    have h := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
      (norm_add_le (A n x) (D n x))
    nlinarith only [h,sq_nonneg (‖A n x‖-‖D n x‖)]
  have hI (n) : Integrable (fun x=>‖B n x*V n x-b x*v x‖^2) μ := by
    have hm : AEStronglyMeasurable (fun x=>B n x*V n x-b x*v x) μ :=
      ((hBM n).mul (hVM n)).sub (hbm.mul hvm)
    apply (((hAI n).const_mul 2).add ((hDI n).const_mul 2)).mono' (hm.norm.pow 2)
    filter_upwards [] with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hP n x
  have hUp (n) : (∫ x,‖B n x*V n x-b x*v x‖^2 ∂μ)≤
      2*(∫ x,‖A n x‖^2 ∂μ)+2*(∫ x,‖D n x‖^2 ∂μ) := by
    have h := integral_mono (hI n) (((hAI n).const_mul 2).add ((hDI n).const_mul 2)) (hP n)
    change (∫ x,‖B n x*V n x-b x*v x‖^2 ∂μ)≤∫ x,2*‖A n x‖^2+2*‖D n x‖^2 ∂μ at h
    rwa [integral_add ((hAI n).const_mul 2) ((hDI n).const_mul 2),integral_const_mul,integral_const_mul] at h
  have hUpLim : Tendsto (fun n=>2*(∫ x,‖A n x‖^2 ∂μ)+2*(∫ x,‖D n x‖^2 ∂μ)) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using ((tendsto_const_nhds (x:=(2:ℝ))).mul hAS).add
      ((tendsto_const_nhds (x:=(2:ℝ))).mul hDS)
  exact squeeze_zero (fun _=>integral_nonneg fun _=>sq_nonneg _) hUp hUpLim


variable {d : ℕ}
local notation "E" => (Fin (d+1)→ℝ)

theorem actual_physical_lattice_eta_scale_limit (h : ℕ→ℝ) (h0 : ℝ) (hh0 : 0<h0)
    (hT : Tendsto h atTop (𝓝 h0)) (k : ℕ) (x : E) :
    Tendsto (fun n=>actualPhysicalLatticeEta (h n) k x) atTop (𝓝 (actualPhysicalLatticeEta h0 k x)) ∧
      ∀ (j : Fin (d+1)),Tendsto (fun n=>actualPhysicalLatticeEtaJet (h n) k j x) atTop (𝓝 (actualPhysicalLatticeEtaJet h0 k j x)) := by
  let y := actualCartesianEuclidean d x
  let z := actualLatticeEnumeration d k
  have hPair : Tendsto (fun n=>(h n,y)) atTop (𝓝 (h0,y)) := hT.prodMk_nhds tendsto_const_nhds
  constructor
  · change Tendsto (fun n=>scaledLatticeEta (h n) z y) atTop (𝓝 (scaledLatticeEta h0 z y))
    have hInv : Tendsto (fun n=>(h n)⁻¹) atTop (𝓝 h0⁻¹) := hT.inv₀ hh0.ne'
    have hCoord : Tendsto (fun n=>scaledLatticeCoordinates (h n) y) atTop (𝓝 (scaledLatticeCoordinates h0 y)) := by
      change Tendsto (fun n=>(h n)⁻¹ • latticeCoordinates (d+1) y) atTop
        (𝓝 (h0⁻¹ • latticeCoordinates (d+1) y))
      exact hInv.smul tendsto_const_nhds
    have hC : Continuous (latticeEta actualLatticeBump z) :=
      ((actual_smooth_lattice_partition (scaledLatticeCoordinates h0 y)).1 z).continuous
    simpa only [scaledLatticeEta,Function.comp_def] using (hC.tendsto (scaledLatticeCoordinates h0 y)).comp hCoord
  · intro j
    change Tendsto (fun n=>fderiv ℝ (scaledLatticeEta (h n) z) y (EuclideanSpace.single j 1)) atTop
      (𝓝 (fderiv ℝ (scaledLatticeEta h0 z) y (EuclideanSpace.single j 1)))
    have hD : Tendsto (fun n=>fderiv ℝ (scaledLatticeEta (h n) z) y) atTop
        (𝓝 (fderiv ℝ (scaledLatticeEta h0 z) y)) :=
      by simpa only [Function.comp_def] using (actual_scaled_lattice_joint_deriv_continuity h0 y hh0.ne' z).tendsto.comp hPair
    have hEval : Continuous (fun A : Position (d+1)→L[ℝ]ℝ=>A (EuclideanSpace.single j 1)) :=
      continuous_id.clm_apply continuous_const
    simpa only [Function.comp_def] using (hEval.tendsto (fderiv ℝ (scaledLatticeEta h0 z) y)).comp hD


#print axioms actual_signed_multiplier_L2_continuity
#print axioms actual_physical_lattice_eta_scale_limit
end LiebFiniteSpinSewing
