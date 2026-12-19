import MakKernelCompare
import WiredRegularizedOrder
import WiredStrongLimit
open Filter Set
open scoped Topology InnerProductSpace
namespace MakWindow
open WiredTransfer
variable {V E : Type*} [DecidableEq V] [DecidableEq E]

theorem regularized_under_wired (N : Network V E) {ε : ℝ} (hε : 0<ε) (y : L2 E) :
    ⟪y,regularized N ε y⟫_ℝ ≤ ⟪y,wiredProjection N y⟫_ℝ := by
  have he : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η ∧ η ≤ ε := by
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0),
      (show ∀ᶠ η : ℝ in 𝓝 0, η ≤ ε from Iic_mem_nhds hε).filter_mono nhdsWithin_le_nhds] with η h₀ h₁
    exact ⟨h₀,h₁⟩
  have hcont : Continuous (fun z : L2 E => ⟪y,z⟫_ℝ) :=
    continuous_const.inner continuous_id
  have ht : Tendsto (fun η => ⟪y,regularized N η y⟫_ℝ) (𝓝[>] 0) (𝓝 ⟪y,wiredProjection N y⟫_ℝ) :=
    hcont.continuousAt.tendsto.comp (wired_transfer_strong_limit N y)
  apply ge_of_tendsto ht
  filter_upwards [he] with η he
  exact quadratic_regularization_monotone N he.1 he.2 y

theorem regularized_symm (N : Network V E) (ε : ℝ) (x y : L2 E) :
    ⟪x,regularized N ε y⟫_ℝ = ⟪y,regularized N ε x⟫_ℝ := by
  have h := (scaledGraph N ε).inner_starProjection_left_eq_right
    (WithLp.toLp 2 (0,x)) (WithLp.toLp 2 (0,y))
  change ⟪lifted N ε x, WithLp.toLp 2 (0,y)⟫_ℝ =
     ⟪WithLp.toLp 2 (0,x), lifted N ε y⟫_ℝ at h
  simp only [WithLp.prod_inner_apply,WithLp.ofLp_toLp,inner_zero_right,inner_zero_left,zero_add] at h
  change ⟪regularized N ε x,y⟫_ℝ=⟪x,regularized N ε y⟫_ℝ at h
  rw [← h,real_inner_comm]

theorem regularized_add (N : Network V E) (ε : ℝ) (x y : L2 E) :
    regularized N ε (x+y) = regularized N ε x + regularized N ε y := by
  unfold regularized lifted
  rw [show WithLp.toLp 2 ((0:L2 V),x+y) = WithLp.toLp 2 ((0:L2 V),x)+
    WithLp.toLp 2 ((0:L2 V),y) from by rw [← WithLp.toLp_add]; simp, map_add]
  rfl

theorem regularized_smul (N : Network V E) (ε c : ℝ) (x : L2 E) :
    regularized N ε (c•x) = c•regularized N ε x := by
  unfold regularized lifted
  rw [show WithLp.toLp 2 ((0:L2 V),c•x) = c•WithLp.toLp 2 ((0:L2 V),x) from by
    rw [← WithLp.toLp_smul]; simp, map_smul]
  rfl

theorem nonneg_quadratic_cs {a b c : ℝ} (hc : 0≤c)
    (hpol : ∀ t : ℝ, 0≤a+2*b*t+c*t^2) : b^2≤a*c := by
  by_cases h0 : c=0
  · have hb : b=0 := by
      by_contra hn
      have h := hpol (-(a+1)/(2*b))
      rw [h0,zero_mul,add_zero] at h
      have hE : 2*b*(-(a+1)/(2*b)) = -(a+1) := by field_simp
      linarith
    simp [h0,hb]
  · have h := hpol (-b/c)
    have hpos : 0 < c := lt_of_le_of_ne hc (Ne.symm h0)
    have hh := mul_nonneg h hpos.le
    have hE : (a+2*b*(-b/c)+c*(-b/c)^2)*c = a*c-b^2 := by field_simp <;> ring
    linarith

noncomputable def projectionError (N : Network V E) (ε : ℝ) (x y : L2 E) : ℝ :=
  ⟪x,wiredProjection N y⟫_ℝ-⟪x,regularized N ε y⟫_ℝ

theorem projectionError_cs (N : Network V E) {ε : ℝ} (hε : 0<ε) (x y : L2 E) :
    (projectionError N ε x y)^2 ≤ projectionError N ε x x * projectionError N ε y y := by
  apply nonneg_quadratic_cs (sub_nonneg.mpr (regularized_under_wired N hε y))
  intro t
  have h := regularized_under_wired N hε (x+t•y)
  unfold projectionError wiredProjection at *
  simp only [map_add,map_smul,regularized_add,regularized_smul,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right] at h
  have hs : ⟪y,(wiredSpace N).starProjection x⟫_ℝ =
      ⟪x,(wiredSpace N).starProjection y⟫_ℝ := by
    rw [← (wiredSpace N).inner_starProjection_left_eq_right y x, real_inner_comm]
  rw [hs, regularized_symm N ε y x] at h
  linarith
end MakWindow
