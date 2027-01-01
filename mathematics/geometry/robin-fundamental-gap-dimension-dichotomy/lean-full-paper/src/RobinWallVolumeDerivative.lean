import RobinRadialPowerVariation
noncomputable section
open Set Filter MeasureTheory Metric ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)] {ι : Type*} [Fintype ι] [Nonempty ι]
set_option maxHeartbeats 1300000
theorem polytope_volume_surface_derivative (K : Region dim) (hc : (0:Point dim)∈K.carrier) (hd : 0<dim)
    (D : ℝ→Region dim) (hD : ∀ t,(0:Point dim)∈(D t).carrier)
    (L : ι→Point dim→L[ℝ]ℝ) (b : ι→ℝ) (hb : ∀ j,0<b j)
    (hK : K.carrier={z | ∀ j,L j z<b j})
    (hDc : ∀ᶠ t : ℝ in 𝓝[>] 0,(D t).carrier={z | ∀ j,L j z<b j+t*‖L j‖}) :
    Tendsto (fun t : ℝ=>((BulkMeasure (D t).carrier).real univ-(BulkMeasure K.carrier).real univ)/t)
      (𝓝[>](0:ℝ)) (𝓝 ((surfaceMeasure (⟨K,0,hc⟩ : CenteredRegion dim)).real univ)) := by
  obtain ⟨R,hR,hRbd⟩:=region_radius_bound K (0:Point dim)
  have hR' (θ : Sphere dim) : radialRadius K 0 θ≤R := radial_radius_uniform_upper K hc hRbd θ
  let v := fun j=>‖L j‖
  let M := max 0 (Finset.univ.sup' Finset.univ_nonempty (fun j=>v j/b j))
  have hM : 0≤M := le_max_left _ _
  have hv (j : ι) : 0≤v j ∧ v j≤M*b j := by
    refine ⟨norm_nonneg _,(div_le_iff₀ (hb j)).mp ?_⟩
    exact (Finset.le_sup' (fun i=>v i/b i) (Finset.mem_univ j)).trans (le_max_right _ _)
  have hDb : ∀ᶠ t : ℝ in 𝓝[>] 0,∀ j,0<b j+t*v j := by
    filter_upwards [(self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>](0:ℝ),t∈Ioi 0)] with t ht j
    exact (hb j).trans_le (le_add_of_nonneg_right (mul_nonneg (le_of_lt ht) (hv j).1))
  let B:= (1+M)*R
  have hB : 0≤B := by dsimp [B]; positivity
  let C:=M*R*(dim:ℝ)*B^(dim-1)/(dim:ℝ)
  have hC : 0≤C := by dsimp [C]; positivity
  let F (t : ℝ) (θ : Sphere dim) := ((radialRadius (D t) 0 θ)^dim/(dim:ℝ)-(radialRadius K 0 θ)^dim/(dim:ℝ))/t
  let G (θ : Sphere dim) := radialSurfaceWeight K 0 θ
  have hF (t : ℝ) : Measurable (F t) := by
    dsimp [F]
    exact ((((radial_radius_continuous (D t) (hD t)).pow dim).div_const _).sub
      (((radial_radius_continuous K hc).pow dim).div_const _)).div_const t |>.measurable
  have hG (θ : Sphere dim) : 0≤G θ := by
    dsimp [G,radialSurfaceWeight]
    exact mul_nonneg (pow_nonneg (radial_radius_pos K hc θ).le _) (norm_nonneg _)
  have hBound : ∀ᶠ t : ℝ in 𝓝[>] 0,∀ θ,‖F t θ‖≤C := by
    filter_upwards [hDc,self_mem_nhdsWithin (s:=Ioi (0:ℝ)),nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with t ht ht0 ht1 θ
    have hp : 0<t:=ht0
    have ht1' : t≤1:=ht1.le
    have H := wall_radius_variation_bound K hc (D t) (hD t) L b v hb hK hp hM hv ht θ
    let x := radialRadius (D t) 0 θ
    let y := radialRadius K 0 θ
    have hx : 0≤x := (radial_radius_pos (D t) (hD t) θ).le
    have hy : 0≤y := (radial_radius_pos K hc θ).le
    have hxy : y≤x:=H.1
    have hxy' : x≤(1+t*M)*y:=H.2
    have hxd : x-y≤t*M*R := by
      have H1 := mul_le_mul_of_nonneg_left (hR' θ) (mul_nonneg hp.le hM)
      nlinarith [hxy']
    have hxB : x≤B := by
      apply hxy'.trans
      exact mul_le_mul (by nlinarith [mul_nonneg (sub_nonneg.mpr ht1') hM] : 1+t*M≤1+M)
        (hR' θ) hy (by linarith)
    have H1 : |x^dim-y^dim|≤t*M*R*(dim:ℝ)*B^(dim-1) := by
      refine (abs_pow_sub_pow_le (a:=x) (b:=y) (n:=dim)).trans ?_
      rw [abs_of_nonneg hx,abs_of_nonneg hy,max_eq_left hxy,abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hxd (by positivity)) (pow_le_pow_left₀ hx hxB _)
        (pow_nonneg hx _) (by positivity)
    change |(x^dim/(dim:ℝ)-y^dim/(dim:ℝ))/t|≤C
    rw [←sub_div,abs_div,abs_div,abs_of_pos (show 0<(dim:ℝ) by exact_mod_cast hd),abs_of_pos hp]
    dsimp [C]
    apply (div_le_iff₀ hp).mpr
    apply (div_le_iff₀ (show 0<(dim:ℝ) by exact_mod_cast hd)).mpr
    have hdn : (dim:ℝ)≠0 := by positivity
    convert H1 using 1 <;> field_simp <;> ring
  have hpt : ∀ᵐ θ ∂sphereMeasure dim,Tendsto (fun t=>F t θ) (𝓝[>](0:ℝ)) (𝓝 (G θ)) := by
    filter_upwards [gauge_sphere_ae_diff K hc] with θ hθ
    let s:=‖fderiv ℝ (radialGauge K 0) θ.val‖
    have ha (j : ι) (hj : L j θ.val/b j=radialGauge K 0 θ.val) : v j/b j=s := by
      dsimp [s,v]
      rw [active_wall_gauge_fderiv K hc L b hb hK θ.val hθ j hj,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hb j)),div_eq_mul_inv,mul_comm]
    have H := wall_radius_variation_affine K hc D hD L b v hb hK hDb hDc θ ha
    have H' := radial_power_variation (radialRadius K 0 θ) s dim hd
    change Tendsto (fun t=>F t θ) _ (𝓝 (radialRadius K 0 θ ^ dim*s))
    apply H'.congr'
    filter_upwards [H] with t ht
    unfold F
    rw [ht]
    ring
  have H : Tendsto (fun t=>∫ θ,F t θ ∂sphereMeasure dim) (𝓝[>](0:ℝ))
      (𝓝 (∫ θ,G θ ∂sphereMeasure dim)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _=>C)
    · exact Eventually.of_forall fun t=>(hF t).aestronglyMeasurable
    · exact hBound.mono fun t ht=>ae_of_all _ ht
    · exact integrable_const C
    · exact hpt
  have he (t : ℝ) : (∫ θ,F t θ ∂sphereMeasure dim)=
      ((BulkMeasure (D t).carrier).real univ-(BulkMeasure K.carrier).real univ)/t := by
    unfold F
    have hI1 : Integrable (fun θ : Sphere dim=>(radialRadius (D t) 0 θ)^dim/(dim:ℝ)) (sphereMeasure dim) :=
      (radial_radius_continuous (D t) (hD t)).pow dim |>.div_const _ |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hI2 : Integrable (fun θ : Sphere dim=>(radialRadius K 0 θ)^dim/(dim:ℝ)) (sphereMeasure dim) :=
      (radial_radius_continuous K hc).pow dim |>.div_const _ |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_div,integral_sub hI1 hI2,←polar_region_volume_real (D t) (hD t) hd,←polar_region_volume_real K hc hd]
  simp_rw [he] at H
  have hG' := radial_surface_real_integral (⟨K,0,hc⟩ : CenteredRegion dim) (fun _=>1) measurable_const
  simp only [integral_const,smul_eq_mul,mul_one] at hG'
  rw [←hG'] at H
  exact H
#print axioms polytope_volume_surface_derivative
end RobinFull
