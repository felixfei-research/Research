import GranularWeakKernel

open Set Filter MeasureTheory
open scoped Topology
namespace GranularLocal

noncomputable def weightedNorm (m : Measure Vel) (f : Vel→ℝ) : ℝ :=
  ∫ v, |f v| *weight2 v ∂m

theorem weighted_norm_nonneg (m : Measure Vel) (f : Vel→ℝ) : 0≤weightedNorm m f :=
  integral_nonneg (fun v => mul_nonneg (abs_nonneg _) (by unfold weight2; positivity))

def secondMomentIntegrable (m : Measure Vel) (f : Vel→ℝ) : Prop :=
    Integrable (fun v => |f v| *weight2 v) m

noncomputable def fullPairing (σ : Measure Impact) (m : Measure Vel) (e : ℝ)
    (f g φ : Vel→ℝ) : ℝ :=
    ∫ p : (Vel×Vel)×Impact,
      f p.1.1*g p.1.2*collisionKernel e φ p.1.1 p.1.2 p.2 ∂(m.prod m).prod σ

theorem full_majorant_integrable {σ : Measure Impact} [IsFiniteMeasure σ]
    {m : Measure Vel} [SFinite m] {C : ℝ} {f g : Vel→ℝ}
    (hf : secondMomentIntegrable m f) (hg : secondMomentIntegrable m g) :
    Integrable (fun p : (Vel×Vel)×Impact =>
      (32*C)*((|f p.1.1| *weight2 p.1.1)*(|g p.1.2| *weight2 p.1.2))) ((m.prod m).prod σ) := by
  have hh := hf.mul_prod hg
  have hi := (hh.const_mul (32*C)).mul_prod (integrable_const (μ:=σ) (1:ℝ))
  simpa only [mul_one] using hi

theorem fullPairing_integrable {σ : Measure Impact} [IsFiniteMeasure σ]
    {m : Measure Vel} [SFinite m] {e C : ℝ} (he : 0≤e) (he1 : e≤1) (hC : 0≤C)
    {f g φ : Vel→ℝ} (hf : Measurable f) (hg : Measurable g) (hφ : Measurable φ)
    (hf₂ : secondMomentIntegrable m f) (hg₂ : secondMomentIntegrable m g)
    (hφ₁ : ∀ v, |φ v|≤C*(1+‖v‖)) :
    Integrable (fun p : (Vel×Vel)×Impact =>
      f p.1.1*g p.1.2*collisionKernel e φ p.1.1 p.1.2 p.2) ((m.prod m).prod σ) := by
  refine (full_majorant_integrable (σ:=σ) (C:=C) hf₂ hg₂).mono' ?_ (ae_of_all _ (fun p=>?_))
  · exact (((hf.comp (measurable_fst.comp measurable_fst)).mul
      (hg.comp (measurable_snd.comp measurable_fst))).mul
      (collision_kernel_measurable e φ hφ)).aestronglyMeasurable
  · simp only [Real.norm_eq_abs,abs_mul]
    have hh := mul_le_mul_of_nonneg_left (collision_kernel_envelope he he1 hC φ hφ₁ p.1.1 p.1.2 p.2)
      (mul_nonneg (abs_nonneg (f p.1.1)) (abs_nonneg (g p.1.2)))
    nlinarith only [hh]

theorem fullPairing_bound {σ : Measure Impact} [IsFiniteMeasure σ]
    {m : Measure Vel} [SFinite m] {e C : ℝ} (he : 0≤e) (he1 : e≤1) (hC : 0≤C)
    {f g φ : Vel→ℝ} (hf : Measurable f) (hg : Measurable g) (hφ : Measurable φ)
    (hf₂ : secondMomentIntegrable m f) (hg₂ : secondMomentIntegrable m g)
    (hφ₁ : ∀ v, |φ v|≤C*(1+‖v‖)) :
    |fullPairing σ m e f g φ|≤(32*C)*σ.real univ * weightedNorm m f * weightedNorm m g := by
  unfold fullPairing
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm (μ:=(m.prod m).prod σ) (fun p : (Vel×Vel)×Impact =>
    f p.1.1*g p.1.2*collisionKernel e φ p.1.1 p.1.2 p.2)).trans ?_
  have hh (p : (Vel×Vel)×Impact) := mul_le_mul_of_nonneg_left
    (collision_kernel_envelope he he1 hC φ hφ₁ p.1.1 p.1.2 p.2)
    (mul_nonneg (abs_nonneg (f p.1.1)) (abs_nonneg (g p.1.2)))
  calc
    _ ≤ ∫ p : (Vel×Vel)×Impact,
        (32*C)*((|f p.1.1| *weight2 p.1.1)*(|g p.1.2| *weight2 p.1.2)) ∂(m.prod m).prod σ := by
      apply integral_mono (fullPairing_integrable he he1 hC hf hg hφ hf₂ hg₂ hφ₁).norm
        (full_majorant_integrable hf₂ hg₂)
      intro p
      simp only [Real.norm_eq_abs,abs_mul]
      nlinarith only [hh p]
    _ = _ := by
      rw [integral_const_mul]
      have h := integral_prod_mul (μ:=m.prod m) (ν:=σ)
        (fun p => (|f p.1| *weight2 p.1)*(|g p.2| *weight2 p.2)) (fun _ : Impact => (1:ℝ))
      simp only [mul_one,integral_const,smul_eq_mul] at h
      rw [h,integral_prod_mul (μ:=m) (ν:=m) (fun v => |f v| *weight2 v) (fun v => |g v| *weight2 v)]
      unfold weightedNorm
      ring

theorem secondMoment_sub {m : Measure Vel} {f g : Vel→ℝ} (hf : secondMomentIntegrable m f)
    (hg : secondMomentIntegrable m g) (hfm : Measurable f) (hgm : Measurable g) :
    secondMomentIntegrable m (f-g) := by
  refine (hf.add hg).mono' (by unfold weight2; fun_prop) (ae_of_all _ (fun x=>?_))
  have h := mul_le_mul_of_nonneg_right (abs_sub (f x) (g x))
    (by unfold weight2; positivity : 0≤weight2 x)
  rw [show ‖ |(f-g) x| *weight2 x‖ = |f x-g x| *weight2 x by
       rw [Real.norm_eq_abs,abs_of_nonneg (by unfold weight2; positivity)]; rfl]
  change _ ≤ |f x| *weight2 x + |g x| *weight2 x
  rw [← add_mul]
  exact h

theorem fullPairing_change_density {σ : Measure Impact} [IsFiniteMeasure σ]
    {m : Measure Vel} [SFinite m] {e C : ℝ} (he : 0≤e) (he1 : e≤1) (hC : 0≤C)
    {f g φ : Vel→ℝ} (hf : Measurable f) (hg : Measurable g) (hφ : Measurable φ)
    (hf₂ : secondMomentIntegrable m f) (hg₂ : secondMomentIntegrable m g)
    (hφ₁ : ∀ v, |φ v|≤C*(1+‖v‖)) :
    |fullPairing σ m e f f φ-fullPairing σ m e g g φ| ≤
      (32*C)*σ.real univ*weightedNorm m (f-g)*(weightedNorm m f+weightedNorm m g) := by
  have hsub := secondMoment_sub hf₂ hg₂ hf hg
  have hi := fullPairing_integrable (σ:=σ) he he1 hC (hf.sub hg) hf hφ hsub hf₂ hφ₁
  have hi' := fullPairing_integrable (σ:=σ) he he1 hC hg (hf.sub hg) hφ hg₂ hsub hφ₁
  have hsplit : fullPairing σ m e f f φ-fullPairing σ m e g g φ =
      fullPairing σ m e (f-g) f φ+fullPairing σ m e g (f-g) φ := by
    unfold fullPairing
    simp only [Pi.sub_apply]
    rw [← integral_sub (fullPairing_integrable he he1 hC hf hf hφ hf₂ hf₂ hφ₁)
      (fullPairing_integrable he he1 hC hg hg hφ hg₂ hg₂ hφ₁), ←integral_add hi hi']
    apply integral_congr_ae (ae_of_all _ (fun _ => by ring))
  rw [hsplit]
  have hA := fullPairing_bound (σ:=σ) he he1 hC (hf.sub hg) hf hφ hsub hf₂ hφ₁
  have hB := fullPairing_bound (σ:=σ) he he1 hC hg (hf.sub hg) hφ hg₂ hsub hφ₁
  change |fullPairing σ m e (f-g) f φ| ≤ _ at hA
  change |fullPairing σ m e g (f-g) φ| ≤ _ at hB
  exact (abs_add_le _ _).trans (by
    have hh := add_le_add hA hB
    change _ ≤ (32*C*σ.real univ*weightedNorm m (f-g))*weightedNorm m f +
      32*C*σ.real univ*weightedNorm m g*weightedNorm m (f-g) at hh
    exact hh.trans_eq (by ring))

/-- The actual hard-sphere weak collision pairing (1) has the S7 limit from
the weighted L¹₂ convergence and the shared linear log-test envelope. -/
theorem weak_collision_limit_S7 {σ : Measure Impact} [IsFiniteMeasure σ]
    {m : Measure Vel} [SFinite m] {e C B : ℝ} (he : 0≤e) (he1 : e≤1) (hC : 0≤C)
    (f : ℕ→Vel→ℝ) (g : Vel→ℝ) (φ : ℕ→Vel→ℝ) (ψ : Vel→ℝ)
    (hf : ∀ j, Measurable (f j)) (hg : Measurable g)
    (hφ : ∀ j, Measurable (φ j)) (hψ : Measurable ψ)
    (hf₂ : ∀ j, secondMomentIntegrable m (f j)) (hg₂ : secondMomentIntegrable m g)
    (hbound : ∀ j, weightedNorm m (f j)+weightedNorm m g ≤ B)
    (hφ₁ : ∀ j v, |φ j v|≤C*(1+‖v‖)) (hψ₁ : ∀ v, |ψ v|≤C*(1+‖v‖))
    (hpoint : ∀ v, Tendsto (fun j => φ j v) atTop (𝓝 (ψ v)))
    (hnorm : Tendsto (fun j => weightedNorm m (f j-g)) atTop (𝓝 0)) :
    Tendsto (fun j => collisionWeak σ m e (f j) (φ j)) atTop
      (𝓝 (collisionWeak σ m e g ψ)) := by
  have effect : Tendsto (fun j => fullPairing σ m e (f j) (f j) (φ j) -
      fullPairing σ m e g g (φ j)) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [dist_zero_right,Real.norm_eq_abs]
    apply squeeze_zero (g:=fun j => ((32*C)*σ.real univ*B)*weightedNorm m (f j-g))
    · intro j; positivity
    · intro j
      refine (fullPairing_change_density he he1 hC (hf j) hg (hφ j) (hf₂ j) hg₂ (hφ₁ j)).trans ?_
      rw [mul_right_comm ((32*C)*σ.real univ)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hbound j) (by positivity)) (weighted_norm_nonneg _ _)
    · simpa using hnorm.const_mul ((32*C)*σ.real univ*B)
  have hp : Tendsto (fun j => fullPairing σ m e g g (φ j)) atTop
      (𝓝 (fullPairing σ m e g g ψ)) := by
    unfold fullPairing
    apply tendsto_integral_of_dominated_convergence
      (fun p : (Vel×Vel)×Impact => (32*C)*((|g p.1.1| *weight2 p.1.1)*(|g p.1.2| *weight2 p.1.2)))
    · intro j
      exact (fullPairing_integrable he he1 hC hg hg (hφ j) hg₂ hg₂ (hφ₁ j)).aestronglyMeasurable
    · exact full_majorant_integrable hg₂ hg₂
    · intro j
      apply ae_of_all
      intro p
      simp only [Real.norm_eq_abs,abs_mul]
      have hh := mul_le_mul_of_nonneg_left (collision_kernel_envelope he he1 hC (φ j) (hφ₁ j) p.1.1 p.1.2 p.2)
        (mul_nonneg (abs_nonneg (g p.1.1)) (abs_nonneg (g p.1.2)))
      nlinarith only [hh]
    · apply ae_of_all
      intro p
      unfold collisionKernel
      exact ((((hpoint _).add (hpoint _)).sub (hpoint _)).sub (hpoint _)).const_mul _ |>.const_mul _
  have hres := effect.add hp
  simp only [sub_add_cancel,zero_add] at hres
  rw [show (fun j => collisionWeak σ m e (f j) (φ j)) =
      (fun j => (1/2:ℝ)*fullPairing σ m e (f j) (f j) (φ j)) by
    funext j; rw [collisionWeak,fullPairing,integral_prod _
      (fullPairing_integrable he he1 hC (hf j) (hf j) (hφ j) (hf₂ j) (hf₂ j) (hφ₁ j))]]
  rw [collisionWeak]
  rw [show (∫ p : Vel×Vel, ∫ n, g p.1*g p.2*collisionKernel e ψ p.1 p.2 n ∂σ ∂m.prod m) =
      fullPairing σ m e g g ψ by rw [fullPairing,integral_prod _
        (fullPairing_integrable he he1 hC hg hg hψ hg₂ hg₂ hψ₁)]]
  exact hres.const_mul _

end GranularLocal
