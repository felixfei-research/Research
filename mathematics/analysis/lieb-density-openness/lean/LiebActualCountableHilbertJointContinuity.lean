import LiebActualCountableHilbertPhysical

/-! Actual countable norm and derivative strong continuity in the
joint family, once scalar component energies converge in ℓ².
This uses the literal Hilbert direction and derived zero-set locality
of the input family rather than uniform convergence of normalized
determinants near nodal configurations. -/
set_option maxHeartbeats 3400000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
local notation "H" => (lp (fun _ : ℕ=>ℝ) 2)
variable {Q : Type*} [MeasurableSpace Q]

theorem actual_countable_Hilbert_difference_energy (μ : Measure Q) (v w : ℕ→Q→ℝ)
    (hm : ∀ k,Measurable (v k)) (hwm : ∀ k,Measurable (w k))
    (hI : ∀ k,Integrable (fun x=>(v k x)^2) μ) (hwI : ∀ k,Integrable (fun x=>(w k x)^2) μ)
    (hS : Summable (fun k=>∫ x,(v k x)^2 ∂μ)) (hwS : Summable (fun k=>∫ x,(w k x)^2 ∂μ)) :
    (∫ x,‖actualCountableHilbert v x-actualCountableHilbert w x‖^2 ∂μ)=
      ∑' k,∫ x,(v k x-w k x)^2 ∂μ := by
  let D k x := v k x-w k x
  have hD (k) : Integrable (fun x=>(D k x)^2) μ := by
    have h := actual_L2_sq_sub_integrable μ (v k) (w k) (hm k).aestronglyMeasurable (hwm k).aestronglyMeasurable
      (by simpa only [Real.norm_eq_abs,sq_abs] using hI k) (by simpa only [Real.norm_eq_abs,sq_abs] using hwI k)
    simpa only [D,Real.norm_eq_abs,sq_abs] using h
  have hDS : Summable (fun k=>∫ x,(D k x)^2 ∂μ) := by
    apply (((hS.mul_left 2).add (hwS.mul_left 2))).of_nonneg_of_le (fun _=>integral_nonneg fun _=>sq_nonneg _) 
    intro k
    have h := integral_mono (hD k) (((hI k).const_mul 2).add ((hwI k).const_mul 2))
      (fun x=>by dsimp [D]; nlinarith [sq_nonneg (v k x+w k x)])
    change (∫ x,(D k x)^2 ∂μ)≤∫ x,2*(v k x)^2+2*(w k x)^2 ∂μ at h
    rw [integral_add ((hI k).const_mul 2) ((hwI k).const_mul 2),integral_const_mul,integral_const_mul] at h
    exact h
  have hV := actual_countable_Hilbert_field μ v hm hI hS
  have hW := actual_countable_Hilbert_field μ w hwm hwI hwS
  have hF := actual_countable_Hilbert_field μ D (fun k=>(hm k).sub (hwm k)) hD hDS
  have hEq : (fun x=>actualCountableHilbert v x-actualCountableHilbert w x)=ᵐ[μ] actualCountableHilbert D := by
    filter_upwards [hV.2.1,hW.2.1,hF.2.1] with x hx hy hz
    apply lp.ext
    funext k
    rw [lp.coeFn_sub,Pi.sub_apply,hx k,hy k,hz k]
  refine (integral_congr_ae ?_).trans hF.2.2
  filter_upwards [hEq] with x hx
  rw [hx]

theorem actual_countable_root_joint_strong (μ : Measure Q) (V W : ℕ→ℕ→Q→ℝ) (v w : ℕ→Q→ℝ)
    (hVM : ∀ n k,Measurable (V n k)) (hWM : ∀ n k,Measurable (W n k))
    (hvM : ∀ k,Measurable (v k)) (hwM : ∀ k,Measurable (w k))
    (hVI : ∀ n k,Integrable (fun x=>(V n k x)^2) μ) (hWI : ∀ n k,Integrable (fun x=>(W n k x)^2) μ)
    (hvI : ∀ k,Integrable (fun x=>(v k x)^2) μ) (hwI : ∀ k,Integrable (fun x=>(w k x)^2) μ)
    (hVS : ∀ n,Summable (fun k=>∫ x,(V n k x)^2 ∂μ)) (hWS : ∀ n,Summable (fun k=>∫ x,(W n k x)^2 ∂μ))
    (hvS : Summable (fun k=>∫ x,(v k x)^2 ∂μ)) (hwS : Summable (fun k=>∫ x,(w k x)^2 ∂μ))
    (hVal : Tendsto (fun n=>∑' k,∫ x,(V n k x-v k x)^2 ∂μ) atTop (𝓝 0))
    (hJet : Tendsto (fun n=>∑' k,∫ x,(W n k x-w k x)^2 ∂μ) atTop (𝓝 0))
    (hLoc : ∀ k,∀ᵐ x ∂μ,v k x=0→w k x=0) :
    Tendsto (fun n=>∫ x,(actualCountableRoot (V n) x-actualCountableRoot v x)^2 ∂μ) atTop (𝓝 0) ∧
    Tendsto (fun n=>∫ x,(actualCountableRootJet (V n) (W n) x-actualCountableRootJet v w x)^2 ∂μ) atTop (𝓝 0) := by
  let U n := actualCountableHilbert (V n)
  let u := actualCountableHilbert v
  let T n := actualCountableHilbert (W n)
  let t := actualCountableHilbert w
  have hU n := actual_countable_Hilbert_field μ (V n) (hVM n) (hVI n) (hVS n)
  have hu := actual_countable_Hilbert_field μ v hvM hvI hvS
  have hT n := actual_countable_Hilbert_field μ (W n) (hWM n) (hWI n) (hWS n)
  have ht := actual_countable_Hilbert_field μ w hwM hwI hwS
  have hUS : Tendsto (fun n=>∫ x,‖U n x-u x‖^2 ∂μ) atTop (𝓝 0) := by
    apply hVal.congr'
    filter_upwards [] with n
    exact (actual_countable_Hilbert_difference_energy μ (V n) v (hVM n) hvM (hVI n) hvI (hVS n) hvS).symm
  have hTS : Tendsto (fun n=>∫ x,‖T n x-t x‖^2 ∂μ) atTop (𝓝 0) := by
    apply hJet.congr'
    filter_upwards [] with n
    exact (actual_countable_Hilbert_difference_energy μ (W n) w (hWM n) hwM (hWI n) hwI (hWS n) hwS).symm
  have hLocH : ∀ᵐ x ∂μ,u x=0→t x=0 := by
    filter_upwards [hu.2.1,ht.2.1,ae_all_iff.mpr hLoc] with x hx hy hl huZero
    apply lp.ext
    funext k
    rw [hy k,lp.coeFn_zero,Pi.zero_apply]
    apply hl k
    rw [←hx k]
    change u x k=0
    rw [huZero,lp.coeFn_zero,Pi.zero_apply]
  have hGrad := actual_Hilbert_norm_gradient_strong_without_pointwise μ U u T t (fun n=>(hU n).1) hu.1
    (fun n=>(hT n).1) ht.1 hUS hTS hLocH
  have hNorm := actual_Hilbert_norm_value_strong μ U u (fun n=>(hU n).1.aestronglyMeasurable) hu.1.aestronglyMeasurable
    (fun n=>(memLp_two_iff_integrable_sq_norm ((hU n).1.sub hu.1).aestronglyMeasurable).mp ((hU n).1.sub hu.1)) hUS
  have hev n := (actual_countable_square_summable_ae μ (V n) (hVI n) (hVS n)).1
  have hew n := (actual_countable_square_summable_ae μ (W n) (hWI n) (hWS n)).1
  have h0v := (actual_countable_square_summable_ae μ v hvI hvS).1
  have h0w := (actual_countable_square_summable_ae μ w hwI hwS).1
  refine ⟨?_,?_⟩
  · apply hNorm.congr'
    filter_upwards [] with n
    apply integral_congr_ae
    filter_upwards [hev n,h0v] with x hx hy
    rw [show ‖U n x‖=actualCountableRoot (V n) x from actual_sequence_Hilbert_norm _ hx,
      show ‖u x‖=actualCountableRoot v x from actual_sequence_Hilbert_norm _ hy]
  · apply hGrad.congr'
    filter_upwards [] with n
    apply integral_congr_ae
    filter_upwards [hev n,hew n,h0v,h0w] with x hx hy hz hw
    rw [show inner ℝ (actualHilbertDirection (U n x)) (T n x)=actualCountableRootJet (V n) (W n) x from
        actual_sequence_Hilbert_inner_direction _ _ hx hy,
      show inner ℝ (actualHilbertDirection (u x)) (t x)=actualCountableRootJet v w x from
        actual_sequence_Hilbert_inner_direction _ _ hz hw]

#print axioms actual_countable_Hilbert_difference_energy
#print axioms actual_countable_root_joint_strong
end LiebFiniteSpinSewing
