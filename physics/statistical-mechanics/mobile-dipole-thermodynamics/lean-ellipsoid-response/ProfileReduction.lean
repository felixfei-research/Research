import EllipsoidResponse

noncomputable section
namespace DipoleResponse
open scoped RealInnerProductSpace
open Set
variable {V W U : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Per-volume macroscopic cost. The projection is normalized so its squared norm
is the energy per unit volume. -/
def profileObjective (localCost : U → ℝ) (mean : U → V)
    (proj : U → W) (E : V) (u : U) : ℝ :=
  localCost u - ⟪E,mean u⟫ + 2*Real.pi*‖proj u‖^2

/-- The precise ellipsoid orthogonal splitting. The cross identity bundles the
classical ellipsoid field formula plus self-adjointness of the physical projection. -/
theorem ellipsoid_profile_projection_split (mean : U → V) (proj : U → W)
    (constantProfile : V → U) (N : V →ₗ[ℝ] V)
    (hMean : ∀ x, mean (constantProfile x) = x)
    (hCross : ∀ x u, ⟪proj (constantProfile x),proj u⟫ = ⟪N x,mean u⟫)
    (u : U) :
    ‖proj u‖^2 = ⟪N (mean u),mean u⟫ +
      ‖proj u - proj (constantProfile (mean u))‖^2 := by
  have h₁ := hCross (mean u) u
  have h₂ := hCross (mean u) (constantProfile (mean u))
  rw [hMean] at h₂
  simp only [← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right]
  rw [real_inner_comm (proj (constantProfile (mean u))) (proj u)]
  linarith

theorem ellipsoid_profile_reduction_eq3 {A : Set U} {S : Set V} {g : V → ℝ}
    (localCost : U → ℝ) (mean : U → V) (proj : U → W)
    (constantProfile : V → U) (N : V →ₗ[ℝ] V) (E : V)
    (hMean : ∀ x, mean (constantProfile x) = x)
    (hCross : ∀ x u, ⟪proj (constantProfile x),proj u⟫ = ⟪N x,mean u⟫)
    (hFeasible : ∀ u ∈ A, mean u ∈ S)
    (hConstantFeasible : ∀ x ∈ S, constantProfile x ∈ A)
    (hJensen : ∀ u ∈ A, g (mean u) ≤ localCost u)
    (hConstantCost : ∀ x ∈ S, localCost (constantProfile x) = g x)
    (m : V) (hm : Minimizes S (appliedCost g N (2*Real.pi) E) m) :
    Minimizes A (profileObjective localCost mean proj E) (constantProfile m) ∧
      sInf (profileObjective localCost mean proj E '' A) = ellipsoidFreeEnergy S g N E := by
  have heq : profileObjective localCost mean proj E (constantProfile m) =
      appliedCost g N (2*Real.pi) E m := by
    have h := ellipsoid_profile_projection_split mean proj constantProfile N hMean hCross
      (constantProfile m)
    rw [hMean,sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero] at h
    simp only [profileObjective,appliedCost,fieldCost,energy,hMean,hConstantCost m hm.1,h]
  have hmin : Minimizes A (profileObjective localCost mean proj E) (constantProfile m) := by
    refine ⟨hConstantFeasible m hm.1,fun u hu => ?_⟩
    rw [heq]
    apply (hm.2 (mean u) (hFeasible u hu)).trans
    have h := ellipsoid_profile_projection_split mean proj constantProfile N hMean hCross u
    unfold appliedCost fieldCost energy profileObjective
    rw [h]
    nlinarith only [hJensen u hu,
      mul_nonneg (show 0 ≤ 2*Real.pi by positivity) (sq_nonneg ‖proj u-proj (constantProfile (mean u))‖)]
  refine ⟨hmin,?_⟩
  rw [attained_inf_eq hmin,heq,ellipsoidFreeEnergy,attained_inf_eq hm]
#print axioms ellipsoid_profile_reduction_eq3
end DipoleResponse
end

noncomputable section
namespace DipoleResponse
open scoped RealInnerProductSpace
open Set Metric
variable {V W U : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [ProperSpace V]
variable [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem ellipsoid_profile_internal_field {A : Set U} {S : Set V} {g : V → ℝ}
    (hS : S.Nonempty) (hg : ConvexOn ℝ S g) (hcl : IsClosed (closedEpigraphSet S g))
    (L R : ℝ) (hb : S ⊆ closedBall 0 R) (hL : ∀ x ∈ S, L ≤ g x)
    (localCost : U → ℝ) (mean : U → V) (proj : U → W)
    (constantProfile : V → U) (N : V →L[ℝ] V) (E : V)
    (hN : ∀ x y, ⟪N x,y⟫ = ⟪N y,x⟫) (hP : ∀ x ≠ 0, 0 < ⟪N x,x⟫)
    (hMean : ∀ x, mean (constantProfile x) = x)
    (hCross : ∀ x u, ⟪proj (constantProfile x),proj u⟫ = ⟪N x,mean u⟫)
    (hFeasible : ∀ u ∈ A, mean u ∈ S)
    (hConstantFeasible : ∀ x ∈ S, constantProfile x ∈ A)
    (hJensen : ∀ u ∈ A, g (mean u) ≤ localCost u)
    (hConstantCost : ∀ x ∈ S, localCost (constantProfile x) = g x) :
    ∃ m, (∀ u, Minimizes A (profileObjective localCost mean proj E) u → mean u = m) ∧
      Minimizes A (profileObjective localCost mean proj E) (constantProfile m) ∧
      Minimizes S (fieldCost g (E-(4*Real.pi) • N m)) m ∧
      sInf (profileObjective localCost mean proj E '' A) =
        intrinsicFreeEnergy S g (E-(4*Real.pi) • N m) - 2*Real.pi*⟪N m,m⟫ := by
  obtain ⟨m,⟨hm,hmi,hval⟩,_⟩ :=
    exact_ellipsoid_internal_field_eq4 hS hg hcl L R hb hL N hN hP E
  have hr := ellipsoid_profile_reduction_eq3 localCost mean proj constantProfile N.toLinearMap E
    hMean hCross hFeasible hConstantFeasible hJensen hConstantCost m hm
  refine ⟨m,?_,hr.1,hmi,hr.2.trans hval⟩
  intro u hu
  have hObj : profileObjective localCost mean proj E u =
      appliedCost g N.toLinearMap (2*Real.pi) E m := by
    have h₁ := attained_inf_eq hu
    have h₂ := attained_inf_eq hm
    rw [← h₁,hr.2,ellipsoidFreeEnergy,h₂]
  have hB : appliedCost g N.toLinearMap (2*Real.pi) E (mean u) ≤
      profileObjective localCost mean proj E u := by
    have h := ellipsoid_profile_projection_split mean proj constantProfile N.toLinearMap
      hMean hCross u
    unfold appliedCost fieldCost energy profileObjective
    rw [h]
    nlinarith only [hJensen u hu.1,
      mul_nonneg (show 0 ≤ 2*Real.pi by positivity) (sq_nonneg ‖proj u-proj (constantProfile (mean u))‖)]
  rw [hObj] at hB
  have hmU : Minimizes S (appliedCost g N.toLinearMap (2*Real.pi) E) (mean u) :=
    ⟨hFeasible u hu.1,fun x hx => hB.trans (hm.2 x hx)⟩
  exact minimizer_unique hg N.toLinearMap hN _ (fun d hd => mul_pos (by positivity) (hP d hd))
    E (mean u) m hmU hm
#print axioms ellipsoid_profile_internal_field
end DipoleResponse
end
