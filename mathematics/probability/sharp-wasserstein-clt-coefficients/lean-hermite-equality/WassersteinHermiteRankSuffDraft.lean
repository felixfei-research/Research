import WassersteinHermiteRankSmoothDraft
import WassersteinHermiteQuadraticDraft

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal NNReal
noncomputable section
namespace WassersteinHermite
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 1800000 in
theorem divergence_annihilates_rank_dual (c : ℝ≥0) (p a b : ℝ) (hp : 2≤p)
    (e : E) (he : ‖e‖=1) (W : E → E)
    (hW : AEStronglyMeasurable W ((volume : Measure E).withDensity fun x=>gaussianShape c x))
    (hInt : Integrable (fun x=>‖W x‖^p) ((volume : Measure E).withDensity fun x=>gaussianShape c x))
    (hdiv : ZeroWeightedDivergence ((volume : Measure E).withDensity fun x=>gaussianShape c x) W) :
    (∫ x, inner ℝ (dualField p (fun y=>rankProfile a b (inner ℝ e y) • e) x) (W x)
        ∂((volume : Measure E).withDensity fun x=>gaussianShape c x))=0 := by
  let μ := (volume : Measure E).withDensity fun x=>gaussianShape c x
  let l := innerSL ℝ e
  let F (n : ℕ) (x : E) := mollifiedPrimitive p a b n (l x)
  let D (n : ℕ) (x : E) := mollifiedProfile p a b n (l x) • l
  let A := profileBound p a b
  let q := profileExponent p
  have hq : 0≤q := by dsimp [q,profileExponent]; linarith
  have hA : 0≤A := (profileBound_pos p a b).le
  have hnL : ‖l‖=1 := by simp [l,innerSL_apply_norm,he]
  have hl (x : E) : ‖l x‖≤‖x‖ := by simpa [hnL] using l.le_opNorm x
  have hF (n : ℕ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (F n) :=
    (mollifiedPrimitive_smooth p a b n).comp l.contDiff
  have hD (n : ℕ) (x : E) : fderiv ℝ (F n) x=D n x := by
    have hd := (mollifiedPrimitive_deriv p a b n (l x)).hasFDerivAt.comp x l.hasFDerivAt
    change HasFDerivAt (F n) _ x at hd
    rw [hd.fderiv]
    ext y
    simp [D,ContinuousLinearMap.one_apply,mul_comm]
  have hv (n : ℕ) (x : E) : ‖F n x‖≤A*(1+‖x‖)^(q+1) :=
    (mollifiedPrimitive_bound p a b hp n (l x)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith [hl x]) (by linarith)) hA)
  have hgrad (n : ℕ) (x : E) : ‖D n x‖≤A*(1+‖x‖)^q := by
    simp only [D,norm_smul,hnL,mul_one]
    exact (mollifiedProfile_bound p a b hp n (l x)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith [hl x]) hq) hA)
  have hInt' (s : ℝ) (hs : 0≤s) : Integrable (fun x=>(1+‖x‖)^s*‖W x‖) μ :=
    gaussian_moment_mul_of_norm_rpow c p s hp hs W hW hInt
  have hI (n : ℕ) : (∫ x, D n x (W x) ∂μ)=0 := by
    have h0 := divergence_annihilates_smooth_potential μ W hW hdiv (F n) (hF n)
      (integrable_weighted_of_power_bound μ hW ((hF n).continuous_fderiv (by simp))
        hA (fun x => by rw [hD]; exact hgrad n x) (hInt' q hq))
      (integrable_weighted_of_power_bound μ hW (hF n).continuous hA (hv n) (hInt' (q+1) (by linarith)))
    simpa only [hD] using h0
  let G : E → E := fun x=>dualField p (fun y=>rankProfile a b (inner ℝ e y) • e) x
  have hlN (x : E) : Tendsto (fun n : ℕ=> D n x (W x)) atTop (𝓝 (inner ℝ (G x) (W x))) := by
    have hδ : Tendsto (fun n : ℕ=>((n:ℝ)+1)⁻¹) atTop (𝓝 0) := by
      apply tendsto_inv_atTop_zero.comp
      exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have ht := (tendsto_const_nhds (x:=rankProfile a b (l x)^2)).add hδ
    rw [add_zero] at ht
    have ht' := (ht.rpow_const (Or.inr (by linarith : 0≤(p-2)/2))).mul_const
      (rankProfile a b (l x)*l (W x))
    convert ht' using 1
    · funext n
      simp [D,mollifiedProfile]
      ring
    · congr 1
      simp only [G,dualField,norm_smul,he,mul_one,real_inner_smul_left,l,innerSL_apply]
      rw [show rankProfile a b (inner ℝ e x)^2 = ‖rankProfile a b (inner ℝ e x)‖^2 by simp [Real.norm_eq_abs,sq_abs],
        ← Real.rpow_two,← Real.rpow_mul (norm_nonneg _)]
      rw [show (2:ℝ)*((p-2)/2)=p-2 by ring] <;> ring
  have hdom := tendsto_integral_filter_of_dominated_convergence
    (fun x=>A*((1+‖x‖)^q*‖W x‖))
    (F:=fun n x=>D n x (W x)) (f:=fun x=>inner ℝ (G x) (W x))
    (Eventually.of_forall fun n => (ContinuousLinearMap.apply ℝ ℝ).aestronglyMeasurable_comp₂ hW
      (((hF n).continuous_fderiv (by simp)).aestronglyMeasurable.congr
        (Eventually.of_forall (hD n))))
    (Eventually.of_forall fun n=>Eventually.of_forall fun x=> by
      change ‖D n x (W x)‖ ≤ A*((1+‖x‖)^q*‖W x‖)
      rw [←mul_assoc]
      exact ((D n x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hgrad n x) (norm_nonneg _)))
    ((hInt' q hq).const_mul A) (Eventually.of_forall hlN)
  have hz : (fun n : ℕ=>∫ x, D n x (W x) ∂μ)=(fun _=>0) := funext hI
  rw [hz] at hdom
  exact tendsto_nhds_unique hdom tendsto_const_nhds

#print axioms divergence_annihilates_rank_dual
end WassersteinHermite
