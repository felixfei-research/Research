import RobinWallRadiusVariation
noncomputable section
open Set Filter MeasureTheory Metric ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)] {ι : Type*} [Fintype ι] [Nonempty ι]
set_option maxHeartbeats 1000000
theorem wall_radius_variation_affine (K : Region dim) (hc : (0:Point dim)∈K.carrier)
    (D : ℝ→Region dim) (hD : ∀ t,(0:Point dim)∈(D t).carrier)
    (L : ι→Point dim→L[ℝ]ℝ) (b v : ι→ℝ) (hb : ∀ j,0<b j)
    (hK : K.carrier={z | ∀ j,L j z<b j})
    (hDb : ∀ᶠ t : ℝ in 𝓝[>] 0,∀ j,0<b j+t*v j)
    (hDc : ∀ᶠ t : ℝ in 𝓝[>] 0,(D t).carrier={z | ∀ j,L j z<b j+t*v j})
    (θ : Sphere dim) {s : ℝ}
    (ha : ∀ j,L j θ.val/b j=radialGauge K 0 θ.val→v j/b j=s) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,radialRadius (D t) 0 θ=radialRadius K 0 θ*(1+t*s) := by
  have hg := polytope_wall_gauge K hc L b hb hK θ.val
  have H := (finite_wall_variation L b v hb θ.val hg.symm ha).filter_mono (nhdsWithin_le_nhds : 𝓝[>](0:ℝ)≤𝓝 0)
  filter_upwards [H,hDb,hDc] with t ht hbt hct
  unfold radialRadius
  rw [polytope_wall_gauge (D t) (hD t) L (fun j=>b j+t*v j) hbt hct θ.val,ht,inv_div,div_eq_mul_inv,mul_comm]

theorem radial_power_variation (R s : ℝ) (n : ℕ) (hn : 0<n) :
    Tendsto (fun t : ℝ=>((R*(1+t*s))^n-R^n)/(n:ℝ)/t) (𝓝[>](0:ℝ)) (𝓝 (R^n*s)) := by
  have h1 : HasDerivAt (fun t : ℝ=>R*(1+t*s)) (R*s) 0 := by
    simpa only [one_mul,zero_mul,add_zero] using (((hasDerivAt_id (0:ℝ)).mul_const s).const_add 1).const_mul R
  have h2 := (h1.pow n).div_const (n:ℝ)
  have he : (n:ℝ)*(R*(1+0*s))^(n-1)*(R*s)/(n:ℝ)=R^n*s := by
    simp only [zero_mul,add_zero,mul_one]
    have hn' : (n:ℝ)≠0 := by positivity
    rw [show (n:ℝ)*R^(n-1)*(R*s)/(n:ℝ)=R^(n-1)*R*s by field_simp]
    rw [←pow_succ,show n-1+1=n by omega]
  rw [he] at h2
  have H := h2.tendsto_slope_zero_right
  apply H.congr'
  filter_upwards with t
  simp only [zero_add,Pi.pow_apply,zero_mul,add_zero,mul_one,smul_eq_mul]
  ring
#print axioms wall_radius_variation_affine
#print axioms radial_power_variation
end RobinFull
