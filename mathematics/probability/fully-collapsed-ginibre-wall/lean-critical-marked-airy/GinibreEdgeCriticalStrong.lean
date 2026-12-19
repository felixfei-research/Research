import GinibreEdgeCriticalInverse
import GinibreEdgeCriticalPositiveNorm

open Filter Set
open scoped Topology Real InnerProductSpace
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 2000000

theorem edgeCritical_inverse_strong (P : BulkEnd) (hself : P.adjoint = P)
    (hP : ∀ f, Tendsto (fun n => edgeProjector n f) atTop (𝓝 (P f)))
    (hcut : EdgeCriticalDenseness P) (f : BulkL2) (hf : P f = f) :
    Tendsto (fun n => Ring.inverse (edgeGram n (Real.sqrt 2)) f) atTop
      (𝓝 ((2*Real.sqrt 2) • f)) := by
  let a := Real.sqrt 2
  let c := bulkPositiveBound (a+1) 2
  let C := 2*c⁻¹
  have ha : 0 < a := Real.sqrt_pos.2 (by norm_num)
  have hc : 0 < c := Real.exp_pos _
  have hC : 0 < C := by unfold C; positivity
  have hbnd (z : ℝ) (hz₁ : a ≤ z) (hz₂ : z ≤ a+1) (n : ℕ) (x : BulkL2) :
      ‖Ring.inverse (edgeGram n z) x‖ ≤ c⁻¹*‖x‖ := by
    apply bulkCoercive_inverse_bound _ _ hc _ x
    intro y
    apply le_trans (mul_le_mul_of_nonneg_right _ (sq_nonneg _)) (edgeGram_coercive_all n z y)
    unfold c bulkPositiveBound
    rw [abs_of_nonneg (ha.le.trans hz₁),abs_of_nonneg (by positivity)]
    apply Real.exp_le_exp.mpr
    linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  let d := min (1:ℝ) (min (ε/(8*(‖f‖+1))) (ε^2/(32*C*(‖f‖^2+1))))
  have hd : 0 < d := lt_min (by norm_num)
    (lt_min (div_pos hε (by positivity)) (div_pos (by positivity) (by positivity)))
  let b := a+d
  have hab : a < b := by unfold b; linarith
  have hb : b ≤ a+1 := add_le_add_left (min_le_left _ _) _
  let D (n : ℕ) := Ring.inverse (edgeGram n b) - Ring.inverse (edgeGram n a)
  have hDb (n : ℕ) (x : BulkL2) : ‖D n x‖ ≤ C*‖x‖ := by
    change ‖Ring.inverse (edgeGram n b) x-Ring.inverse (edgeGram n a) x‖ ≤ _
    calc
      _ ≤ _ := norm_sub_le _ _
      _ ≤ c⁻¹*‖x‖+c⁻¹*‖x‖ := add_le_add (hbnd b hab.le hb n x)
            (hbnd a le_rfl (by linarith) n x)
      _ = _ := by unfold C; ring
  have hQsub (n : ℕ) (x : BulkL2) : edgeQuad (D n) x =
      edgeQuad (Ring.inverse (edgeGram n b)) x-edgeQuad (Ring.inverse (edgeGram n a)) x := by
    unfold D edgeQuad
    rw [ContinuousLinearMap.sub_apply,inner_sub_right,Complex.sub_re]
  have hDsq (n : ℕ) : ‖D n f‖^2 ≤ C*edgeQuad (D n) f := by
    apply edgePositive_norm_le_quad _ _ hC _ _ (hDb n)
    · intro x
      rw [hQsub]
      exact sub_nonneg.mpr (edgeInverse_mono_parameter n hab.le x)
    · intro x y
      unfold D
      rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,
        inner_sub_left,inner_sub_right,edgeInverse_symm_form,edgeInverse_symm_form]
  have hS := edgeGramInverse_strong P hself hP b hab f
  have hQb := edgeQuad_limit_of_strong _ f _ hS
  rw [edgeQuad_real_smul] at hQb
  have hQa := edgeCritical_inverse_quad P hself hP hcut f hf
  have hQD : Tendsto (fun n => C*edgeQuad (D n) f) atTop (𝓝 (C*(2*b*‖f‖^2-2*a*‖f‖^2))) := by
    have hh := (hQb.sub hQa).const_mul C
    simpa [hQsub,a] using hh
  have hd₁ : d ≤ ε/(8*(‖f‖+1)) := (min_le_right _ _).trans (min_le_left _ _)
  have hd₂ : d ≤ ε^2/(32*C*(‖f‖^2+1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hlim₁ : C*(2*b*‖f‖^2-2*a*‖f‖^2) < (ε/2)^2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 32*C*(‖f‖^2+1))).1 hd₂
    have hh : 0 < C*d := mul_pos hC hd
    unfold b
    nlinarith
  have hlim₂ : dist ((2*b) • f) ((2*a) • f) < ε/2 := by
    rw [dist_eq_norm,← sub_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
    have h := (le_div_iff₀ (by positivity : 0 < 8*(‖f‖+1))).1 hd₁
    unfold b
    nlinarith
  let η := ε/2-dist ((2*b) • f) ((2*a) • f)
  have hη : 0 < η := sub_pos.mpr hlim₂
  filter_upwards [hQD.eventually (Iio_mem_nhds hlim₁),Metric.tendsto_nhds.mp hS η hη] with n hn hns
  have hdN : ‖D n f‖ < ε/2 := by nlinarith [hDsq n, norm_nonneg (D n f)]
  have hnorm : dist (Ring.inverse (edgeGram n a) f) (Ring.inverse (edgeGram n b) f) = ‖D n f‖ := by
    rw [dist_eq_norm,←norm_neg,neg_sub]
    rfl
  change dist (Ring.inverse (edgeGram n a) f) ((2*a) • f) < ε
  apply lt_of_le_of_lt (dist_triangle _ (Ring.inverse (edgeGram n b) f) _)
  rw [hnorm]
  have hdt := dist_triangle (Ring.inverse (edgeGram n b) f) ((2*b) • f) ((2*a) • f)
  unfold η at hns
  linarith

lemma edgeCritical_finite_projector_idempotent (n : ℕ) (f : BulkL2) :
    edgeProjector n (edgeProjector n f) = edgeProjector n f := by
  let B := edgePhysicalBasis n
  apply B.repr.injective
  ext j
  simp only [B,HilbertBasis.repr_apply_apply,edgeProjection_coeff]
  split_ifs <;> rfl

theorem edgeCritical_compressed_inverse_strong (P : BulkEnd) (hself : P.adjoint = P)
    (hP : ∀ f, Tendsto (fun n => edgeProjector n f) atTop (𝓝 (P f)))
    (hcut : EdgeCriticalDenseness P) (f : BulkL2) :
    Tendsto (fun n => Ring.inverse (edgeGram n (Real.sqrt 2)) (edgeProjector n f)) atTop
      (𝓝 ((2*Real.sqrt 2) • P f)) := by
  have hPfx : P (P f) = P f := by
    have h := bulkStrongProjection_apply_moving edgeProjector P
      (fun n f => bulkDefFiniteCutoff_contracts _ _ _ _ _) hP _ _ (hP f)
    simp_rw [edgeCritical_finite_projector_idempotent] at h
    exact tendsto_nhds_unique h (hP f)
  let a := Real.sqrt 2
  let c := bulkPositiveBound a 2
  have hc : 0 < c := Real.exp_pos _
  have h0 : Tendsto (fun n => Ring.inverse (edgeGram n a) (edgeProjector n f-P f)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) (fun n => bulkCoercive_inverse_bound _ _ hc
      (edgeGram_coercive_all n a) _)
    simpa using (((hP f).sub (tendsto_const_nhds (x:=P f))).norm).const_mul c⁻¹
  have hi : Tendsto (fun n => Ring.inverse (edgeGram n a) (P f)) atTop
      (𝓝 ((2*a) • P f)) := edgeCritical_inverse_strong P hself hP hcut (P f) hPfx
  simpa only [map_sub,sub_add_cancel,zero_add] using h0.add hi

#print axioms edgeCritical_compressed_inverse_strong
#print axioms edgeCritical_inverse_strong
end
end GinibreWall
