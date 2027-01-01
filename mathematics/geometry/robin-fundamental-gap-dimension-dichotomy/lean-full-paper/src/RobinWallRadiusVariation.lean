import RobinPolarRegionIntegral
noncomputable section
open Set Filter MeasureTheory Metric ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace Pointwise
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)] {ι : Type*} [Fintype ι] [Nonempty ι]
set_option maxHeartbeats 1000000
theorem wall_radius_variation_limit (K : Region dim) (hc : (0:Point dim)∈K.carrier)
    (D : ℝ→Region dim) (hD : ∀ t,(0:Point dim)∈(D t).carrier)
    (L : ι→Point dim→L[ℝ]ℝ) (b v : ι→ℝ) (hb : ∀ j,0<b j)
    (hK : K.carrier={z | ∀ j,L j z<b j})
    (hDb : ∀ᶠ t : ℝ in 𝓝[>] 0,∀ j,0<b j+t*v j)
    (hDc : ∀ᶠ t : ℝ in 𝓝[>] 0,(D t).carrier={z | ∀ j,L j z<b j+t*v j})
    (θ : Sphere dim) {s : ℝ}
    (ha : ∀ j,L j θ.val/b j=radialGauge K 0 θ.val→v j/b j=s) :
    Tendsto (fun t=> (radialRadius (D t) 0 θ-radialRadius K 0 θ)/t) (𝓝[>](0:ℝ))
      (𝓝 (radialRadius K 0 θ*s)) := by
  have hg := polytope_wall_gauge K hc L b hb hK θ.val
  have H := (finite_wall_variation L b v hb θ.val hg.symm ha).filter_mono (nhdsWithin_le_nhds : 𝓝[>](0:ℝ)≤𝓝 0)
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0,radialRadius (D t) 0 θ=radialRadius K 0 θ*(1+t*s) := by
    filter_upwards [H,hDb,hDc] with t ht hbt hct
    unfold radialRadius
    rw [polytope_wall_gauge (D t) (hD t) L (fun j=>b j+t*v j) hbt hct θ.val,ht,inv_div,div_eq_mul_inv,mul_comm]
  apply tendsto_const_nhds.congr'
  filter_upwards [he,(self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>](0:ℝ),t∈Ioi 0)] with t ht hpos
  have ht0 : t≠0 := (show 0<t from hpos).ne'
  rw [ht]
  field_simp
  ring

theorem wall_radius_variation_bound (K : Region dim) (hc : (0:Point dim)∈K.carrier)
    (D : Region dim) (hc' : (0:Point dim)∈D.carrier)
    (L : ι→Point dim→L[ℝ]ℝ) (b v : ι→ℝ) (hb : ∀ j,0<b j)
    (hK : K.carrier={z | ∀ j,L j z<b j}) {t M : ℝ} (ht : 0<t) (hM : 0≤M)
    (hv : ∀ j,0≤v j ∧ v j≤M*b j) (hD : D.carrier={z | ∀ j,L j z<b j+t*v j})
    (θ : Sphere dim) :
    radialRadius K 0 θ≤radialRadius D 0 θ ∧
      radialRadius D 0 θ≤(1+t*M)*radialRadius K 0 θ := by
  have hDb (j : ι) : 0<b j+t*v j := (hb j).trans_le (le_add_of_nonneg_right (mul_nonneg ht.le (hv j).1))
  have h1 : K.carrier⊆D.carrier := by
    intro z hz
    rw [hK] at hz
    rw [hD]
    exact fun j=>(hz j).trans_le (le_add_of_nonneg_right (mul_nonneg ht.le (hv j).1))
  have hs : 0<1+t*M := by positivity
  have h2 : D.carrier⊆(scaledRegion K (1+t*M) hs).carrier := by
    intro z hz
    rw [hD] at hz
    change z∈(fun x=>(1+t*M)•x) '' K.carrier
    refine ⟨(1+t*M)⁻¹•z,?_,?_⟩
    · rw [hK]
      intro j
      rw [map_smul,smul_eq_mul,←div_eq_inv_mul,div_lt_iff₀ hs]
      have H := (hz j).trans_le (add_le_add_left (mul_le_mul_of_nonneg_left (hv j).2 ht.le) _)
      linarith
    · change (1+t*M)•((1+t*M)⁻¹•z)=z
      rw [smul_smul,mul_inv_cancel₀ hs.ne',one_smul]
  have hk : radialRadius K 0 θ≤radialRadius D 0 θ := (radial_mem_closure_iff D hc' θ (radial_radius_pos K hc θ).le).mp
    ((closure_mono h1) (frontier_subset_closure (radial_boundary_mem K hc θ)))
  have hcs : (0:Point dim)∈(scaledRegion K (1+t*M) hs).carrier := by
    change (0:Point dim)∈(1+t*M)•K.carrier
    simpa only [smul_zero] using (smul_mem_smul_set hc : (1+t*M)•(0:Point dim)∈(1+t*M)•K.carrier)
  have hd : radialRadius D 0 θ≤radialRadius (scaledRegion K (1+t*M) hs) 0 θ :=
    (radial_mem_closure_iff _ hcs θ (radial_radius_pos D hc' θ).le).mp
      ((closure_mono h2) (frontier_subset_closure (radial_boundary_mem D hc' θ)))
  refine ⟨hk,?_⟩
  have he := scaled_radial_radius (⟨K,0,hc⟩ : CenteredRegion dim) (1+t*M) hs θ
  exact hd.trans_eq (by simpa only [smul_zero] using he)

#print axioms wall_radius_variation_limit
#print axioms wall_radius_variation_bound
end RobinFull
