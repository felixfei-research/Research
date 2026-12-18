import WiredGraphForm
open Set Filter Topology
open scoped ENNReal
namespace WiredTransfer

def clip (δ x : ℝ) := max (-δ) (min δ x)

theorem clip_zero (δ : ℝ) (hδ : 0≤δ) : clip δ 0=0 := by
  simp [clip,min_eq_right hδ,max_eq_right (by linarith : -δ≤0)]

theorem clip_zero_width (x : ℝ) : clip 0 x=0 := by
  simp [clip,max_eq_left (min_le_left _ _)]

theorem clip_lipschitz (δ : ℝ) : LipschitzWith 1 (clip δ) :=
  by
    have h₁ : LipschitzWith 1 (fun _ : ℝ=> -δ) := LipschitzWith.const (-δ) |>.weaken (by simp)
    have h₂ : LipschitzWith 1 (fun _ : ℝ=>δ) := LipschitzWith.const δ |>.weaken (by simp)
    have hi : LipschitzWith 1 (fun x : ℝ=>x) := LipschitzWith.id
    simpa only [clip,max_self] using h₁.max (h₂.min hi)

theorem clip_dist (δ x y : ℝ) : |clip δ x-clip δ y|≤|x-y| := by
  simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using (clip_lipschitz δ).dist_le_mul x y

theorem clip_abs {δ : ℝ} (hδ : 0≤δ) (x : ℝ) : |clip δ x|≤|x| := by
  simpa only [clip_zero δ hδ,sub_zero] using clip_dist δ x 0

theorem clip_eq_self {δ x : ℝ} (h : |x|≤δ) : clip δ x=x := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  simp [clip,min_eq_right h₂,max_eq_right h₁]

theorem clip_width_tendsto (x : ℝ) : Tendsto (fun δ=>clip δ x) (𝓝[>] 0) (𝓝 0) := by
  have h : Continuous (fun δ:ℝ=>clip δ x) := by unfold clip; fun_prop
  simpa only [clip_zero_width] using (h.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))

theorem ℓ2_dominate {A : Type*} (f : A→ℝ) (u : L2 A)
    (h : ∀ i,|f i|≤|u i|) : Memℓp f (2:ℝ≥0∞) := by
  apply ℓ2_mk_sq
  apply Summable.of_nonneg_of_le (fun i=>sq_nonneg _) _ (ℓ2_summable_sq u)
  intro i
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h i) 2

variable {V E : Type*} [DecidableEq V]

theorem clipped_grad_abs (N : Network V E) (u : V→ℝ) (δ : ℝ) (e : E) :
    |edgeGrad N (fun v=>clip δ (u v)) e|≤|edgeGrad N u e| := by
  unfold edgeGrad
  rw [abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (clip_dist _ _ _) (abs_nonneg _)

noncomputable def clipGraph (N : Network V E) (z : graph N) (δ : ℝ) (hδ : 0≤δ) :
    graph N := by
  let u := fun v=>clip δ (z.val.1 v)
  let g := edgeGrad N u
  have hu := ℓ2_dominate u z.val.1 (fun v=>clip_abs hδ (z.val.1 v))
  have hg := ℓ2_dominate g z.val.2 (fun e=>by
    rw [show z.val.2 e=edgeGrad N z.val.1 e from z.property e]
    exact clipped_grad_abs N _ δ e)
  exact ⟨(⟨u,hu⟩,⟨g,hg⟩),fun _=>rfl⟩

noncomputable def cutGraph (N : Network V E) (z : graph N) (δ : ℝ) (hδ : 0≤δ) :
    graph N := z-clipGraph N z δ hδ

theorem cutGraph_finite (N : Network V E) (z : graph N) {δ : ℝ} (hδ : 0<δ) :
    {v | (cutGraph N z δ hδ.le).val.1 v≠0}.Finite := by
  have hh := (ℓ2_summable_sq z.val.1).tendsto_cofinite_zero.eventually_lt_const (sq_pos_of_pos hδ)
  have hsmall : ∀ᶠ v in cofinite, |z.val.1 v|≤δ := by
    filter_upwards [hh] with v hv
    by_contra hh
    have H:=pow_lt_pow_left₀ (not_le.mp hh) hδ.le (by decide : 2≠0)
    rw [sq_abs] at H
    linarith
  apply Filter.eventually_cofinite.mp
  filter_upwards [hsmall] with v hv
  change z.val.1 v-clip δ (z.val.1 v)=0
  simp [clip_eq_self hv]

noncomputable def positiveCut (N : Network V E) (z : graph N) (δ : ℝ) : graph N :=
  cutGraph N z (max δ 0) (le_max_right _ _)

theorem clip_width_tendsto_max (x : ℝ) : Tendsto (fun δ=>clip (max δ 0) x) (𝓝[>] 0) (𝓝 0) := by
  apply (clip_width_tendsto x).congr'
  filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with δ hδ
  have h : 0<δ := hδ
  rw [max_eq_left h.le]

theorem clipGraph_norm_zero (N : Network V E) (z : graph N) :
    Tendsto (fun δ=>‖(clipGraph N z (max δ 0) (le_max_right _ _)).val‖) (𝓝[>] 0) (𝓝 0) := by
  have hF (v : V) : Tendsto (fun δ=>clip (max δ 0) (z.val.1 v)^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (clip_width_tendsto_max (z.val.1 v)).pow 2
  have hG (e : E) : Tendsto (fun δ=>edgeGrad N (fun v=>clip (max δ 0) (z.val.1 v)) e ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    unfold edgeGrad
    have h := ((clip_width_tendsto_max (z.val.1 (N.head e))).sub
      (clip_width_tendsto_max (z.val.1 (N.tail e)))).const_mul (Real.sqrt (N.conductance e))
    simpa using h.pow 2
  have hA : Tendsto (fun δ=>∑' v,clip (max δ 0) (z.val.1 v)^2) (𝓝[>] 0) (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence (ℓ2_summable_sq z.val.1) hF
      (Eventually.of_forall (fun δ v=>by
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
          (clip_abs (le_max_right δ 0) (z.val.1 v)) 2))
    simpa only [tsum_zero] using h
  have hB : Tendsto (fun δ=>∑' e,edgeGrad N (fun v=>clip (max δ 0) (z.val.1 v)) e^2) (𝓝[>] 0) (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence (ℓ2_summable_sq z.val.2) hG
      (Eventually.of_forall (fun δ e=>by
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        rw [show z.val.2 e=edgeGrad N z.val.1 e from z.property e]
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
          (clipped_grad_abs N z.val.1 (max δ 0) e) 2))
    simpa only [tsum_zero] using h
  have h1 : Tendsto (fun δ=>‖(clipGraph N z (max δ 0) (le_max_right _ _)).val.1‖) (𝓝[>] 0) (𝓝 0) := by
    have hf := hA.sqrt
    simp only [Real.sqrt_zero] at hf
    apply hf.congr'
    refine Eventually.of_forall (fun δ=>?_ )
    change Real.sqrt (∑' v,(clipGraph N z (max δ 0) (le_max_right _ _)).val.1 v ^ 2) = _
    rw [←ℓ2_norm_sq ((clipGraph N z (max δ 0) (le_max_right _ _)).val.1),
      Real.sqrt_sq (norm_nonneg _)]
  have h2 : Tendsto (fun δ=>‖(clipGraph N z (max δ 0) (le_max_right _ _)).val.2‖) (𝓝[>] 0) (𝓝 0) := by
    have hf := hB.sqrt
    simp only [Real.sqrt_zero] at hf
    apply hf.congr'
    refine Eventually.of_forall (fun δ=>?_ )
    change Real.sqrt (∑' e,(clipGraph N z (max δ 0) (le_max_right _ _)).val.2 e ^ 2) = _
    rw [←ℓ2_norm_sq ((clipGraph N z (max δ 0) (le_max_right _ _)).val.2),
      Real.sqrt_sq (norm_nonneg _)]
  simpa only [Prod.norm_def,max_self] using h1.max h2

theorem cutGraph_tendsto (N : Network V E) (z : graph N) :
    Tendsto (fun δ=>(positiveCut N z δ).val) (𝓝[>] 0) (𝓝 z.val) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(clipGraph_norm_zero N z).eventually_lt_const hε] with δ h
  change dist (z.val-(clipGraph N z (max δ 0) (le_max_right _ _)).val) z.val<ε
  simpa [dist_eq_norm,sub_sub_cancel_left,norm_neg] using h

end WiredTransfer
