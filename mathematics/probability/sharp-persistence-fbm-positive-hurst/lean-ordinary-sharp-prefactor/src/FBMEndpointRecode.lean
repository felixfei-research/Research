import FBMFastBlockClosure
import FBMEndpointRegressionGeometry
import FBMKilledOperator

/-!
Actual endpoint coordinates, not a new finite model. The full pair
of ordinary fBM states is measurably and pointwise recoded as all
two-list fast sum/difference modes plus all four slow heads. This
transport connects the validated fast density provider to the slow
endpoint regression without a sample-ℓ² assumption.
-/

noncomputable section
set_option maxHeartbeats 900000
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

abbrev GaussianEndpointCube := FastCoordinateSpace × ((Bool → ℝ) × (Bool → ℝ))

def endpointFastDiag (e : Bool) (x y : ℝ) : ℝ :=
  (Real.sqrt 2)⁻¹ * (if e then x+y else x-y)

def rawEndpointToCube (x : State × State) : GaussianEndpointCube :=
  (fun k ↦ endpointFastDiag k.1 (fastNormal x.1 k.2.1 k.2.2) (fastNormal x.2 k.2.1 k.2.2),
   (fun i ↦ slowNormal x.1 i),fun i ↦ slowNormal x.2 i)

def cubeToRawEndpoint (x : GaussianEndpointCube) : State × State :=
  ((x.2.1 true,x.2.1 false,fun i n ↦ endpointFastDiag true (x.1 (true,(i,n))) (x.1 (false,(i,n)))),
   (x.2.2 true,x.2.2 false,fun i n ↦ endpointFastDiag false (x.1 (true,(i,n))) (x.1 (false,(i,n)))))

theorem endpointFastDiag_undo (e : Bool) (x y : ℝ) :
    endpointFastDiag e (endpointFastDiag true x y) (endpointFastDiag false x y) =
      if e then x else y := by
  have hs : (Real.sqrt (2 : ℝ))^2 = 2 := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt (2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hInv : ((Real.sqrt (2 : ℝ))⁻¹)^2 = 1/2 := by rw [inv_pow,hs,one_div]
  cases e <;> simp only [endpointFastDiag,Bool.false_eq_true,if_false,if_true]
  · calc
      _ = ((Real.sqrt (2 : ℝ))⁻¹)^2 * (2*y) := by ring
      _ = _ := by rw [hInv]; ring
  · calc
      _ = ((Real.sqrt (2 : ℝ))⁻¹)^2 * (2*x) := by ring
      _ = _ := by rw [hInv]; ring

theorem rawEndpointToCube_left_inverse :
    Function.LeftInverse cubeToRawEndpoint rawEndpointToCube := by
  rintro ⟨⟨x₀,y₀,z₀⟩,⟨x₁,y₁,z₁⟩⟩
  apply Prod.ext
  · change (x₀,y₀,fun i n ↦ endpointFastDiag true (endpointFastDiag true (z₀ i n) (z₁ i n))
        (endpointFastDiag false (z₀ i n) (z₁ i n))) = (x₀,y₀,z₀)
    simp only [endpointFastDiag_undo,if_true]
  · change (x₁,y₁,fun i n ↦ endpointFastDiag false (endpointFastDiag true (z₀ i n) (z₁ i n))
        (endpointFastDiag false (z₀ i n) (z₁ i n))) = (x₁,y₁,z₁)
    simp only [endpointFastDiag_undo,Bool.false_eq_true,if_false]

theorem rawEndpointToCube_right_inverse :
    Function.RightInverse cubeToRawEndpoint rawEndpointToCube := by
  rintro ⟨z,u,v⟩
  apply Prod.ext
  · funext k
    rcases k with ⟨e,i,n⟩
    change endpointFastDiag e (endpointFastDiag true (z (true,(i,n))) (z (false,(i,n))))
      (endpointFastDiag false (z (true,(i,n))) (z (false,(i,n)))) = z (e,(i,n))
    rw [endpointFastDiag_undo]
    cases e <;> rfl
  · apply Prod.ext
    · funext i
      cases i <;> rfl
    · funext i
      cases i <;> rfl

theorem measurable_endpointFastDiag (e : Bool) : Measurable fun z : ℝ × ℝ ↦
    endpointFastDiag e z.1 z.2 := by
  cases e
  · exact (measurable_fst.sub measurable_snd).const_mul _
  · exact (measurable_fst.add measurable_snd).const_mul _

theorem measurable_rawEndpointToCube : Measurable rawEndpointToCube := by
  apply Measurable.prodMk
  · apply measurable_pi_iff.mpr
    intro k
    exact (measurable_endpointFastDiag k.1).comp
      ((((measurable_pi_apply k.2.2).comp (measurable_fastNormal k.2.1)).comp measurable_fst).prodMk
        (((measurable_pi_apply k.2.2).comp (measurable_fastNormal k.2.1)).comp measurable_snd))
  · have hSlow (i : Bool) : Measurable (fun x : State ↦ slowNormal x i) := by
      cases i
      · exact measurable_fst.comp measurable_snd
      · exact measurable_fst
    exact (measurable_pi_iff.mpr fun i ↦ (hSlow i).comp measurable_fst).prodMk
      (measurable_pi_iff.mpr fun i ↦ (hSlow i).comp measurable_snd)

theorem measurable_cubeToRawEndpoint : Measurable cubeToRawEndpoint := by
  have hD (e : Bool) (i : Bool) (n : ℕ) : Measurable (fun x : GaussianEndpointCube ↦
      endpointFastDiag e (x.1 (true,(i,n))) (x.1 (false,(i,n)))) := by
    have h1 : Measurable (fun x : GaussianEndpointCube ↦ x.1 (true,(i,n))) :=
      (measurable_pi_apply (true,(i,n))).comp measurable_fst
    have h2 : Measurable (fun x : GaussianEndpointCube ↦ x.1 (false,(i,n))) :=
      (measurable_pi_apply (false,(i,n))).comp measurable_fst
    exact (measurable_endpointFastDiag e).comp (h1.prodMk h2)
  apply Measurable.prodMk
  · exact ((measurable_pi_apply true).comp (measurable_fst.comp measurable_snd)).prodMk
      (((measurable_pi_apply false).comp (measurable_fst.comp measurable_snd)).prodMk
        (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun n ↦ hD true i n))
  · exact ((measurable_pi_apply true).comp (measurable_snd.comp measurable_snd)).prodMk
      (((measurable_pi_apply false).comp (measurable_snd.comp measurable_snd)).prodMk
        (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun n ↦ hD false i n))

def rawEndpointCubeEquiv : State × State ≃ᵐ GaussianEndpointCube where
  toFun := rawEndpointToCube
  invFun := cubeToRawEndpoint
  left_inv := rawEndpointToCube_left_inverse
  right_inv := rawEndpointToCube_right_inverse
  measurable_toFun := measurable_rawEndpointToCube
  measurable_invFun := measurable_cubeToRawEndpoint

def diagonalRegressionBase (H : PositiveHurst) (s : ℝ)
    (x : FastCoordinateSpace × (Bool → ℝ)) : RegressionIndex → ℝ
  | .inl (.inl i) => x.2 i
  | .inl (.inr k) => endpointFastDiag false (x.1 (true,k)) (x.1 (false,k))
  | .inr k => (endpointFastDiag true (x.1 (true,k)) (x.1 (false,k)) -
      fastEndpointR H s k.2*endpointFastDiag false (x.1 (true,k)) (x.1 (false,k))) /
        Real.sqrt (1-(fastEndpointR H s k.2)^2)

theorem measurable_diagonalRegressionBase (H : PositiveHurst) (s : ℝ) :
    Measurable (diagonalRegressionBase H s) := by
  have hD (e : Bool) (k : Channel) : Measurable
      (fun x : FastCoordinateSpace × (Bool → ℝ) ↦ endpointFastDiag e (x.1 (true,k)) (x.1 (false,k))) := by
    have h1 : Measurable (fun x : FastCoordinateSpace × (Bool → ℝ) ↦ x.1 (true,k)) :=
      (measurable_pi_apply (true,k)).comp measurable_fst
    have h2 : Measurable (fun x : FastCoordinateSpace × (Bool → ℝ) ↦ x.1 (false,k)) :=
      (measurable_pi_apply (false,k)).comp measurable_fst
    exact (measurable_endpointFastDiag e).comp (h1.prodMk h2)
  apply measurable_pi_iff.mpr
  rintro ((i|k)|k)
  · exact (measurable_pi_apply i).comp measurable_snd
  · exact hD false k
  · exact ((hD true k).sub ((hD false k).const_mul _)).div_const _

variable {Ω I : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable (G : NormalSeed (I := I) μ) (b : HilbertBasis I ℝ WhiteChannels)
variable [IsCountablyGenerated (atTop : Filter (Finset I))]

def actualEndpointCubeSample (H : PositiveHurst) (s : ℝ) (ω : Ω) : GaussianEndpointCube :=
  (fastEndpointActualMap μ G b H s ω,
    (fun i ↦ isonormalSample μ G b (aggregateU H i 0) ω),
    (fun i ↦ isonormalSample μ G b (aggregateU H i s) ω))

theorem ae_endpointFastDiag (e : Bool) (x y : WhiteChannels) :
    isonormalSample μ G b ((Real.sqrt 2)⁻¹ • (if e then x+y else x-y)) =ᵐ[μ]
      fun ω ↦ endpointFastDiag e (isonormalSample μ G b x ω) (isonormalSample μ G b y ω) := by
  let A := latentWhiteRealization μ G b
  let c : ℝ := (Real.sqrt 2)⁻¹
  have hx := (ae_isonormalSample μ G b x).symm
  have hy := (ae_isonormalSample μ G b y).symm
  cases e
  · have he : isonormalSample μ G b (c • (x-y)) =ᵐ[μ] (c • (A x-A y) : Lp ℝ 2 μ) := by
      simpa only [map_smul,map_sub] using ae_isonormalSample μ G b (c • (x-y))
    filter_upwards [he,Lp.coeFn_smul c (A x-A y),Lp.coeFn_sub (A x) (A y),hx,hy] with ω h₁ h₂ h₃ hₓ hᵧ
    simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply] at h₂ h₃
    exact h₁.trans (h₂.trans (congrArg (c * ·) (h₃.trans (congrArg₂ (· - ·) hₓ hᵧ))))
  · have he : isonormalSample μ G b (c • (x+y)) =ᵐ[μ] (c • (A x+A y) : Lp ℝ 2 μ) := by
      simpa only [map_smul,map_add] using ae_isonormalSample μ G b (c • (x+y))
    filter_upwards [he,Lp.coeFn_smul c (A x+A y),Lp.coeFn_add (A x) (A y),hx,hy] with ω h₁ h₂ h₃ hₓ hᵧ
    simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply] at h₂ h₃
    exact h₁.trans (h₂.trans (congrArg (c * ·) (h₃.trans (congrArg₂ (· + ·) hₓ hᵧ))))

theorem ae_actual_rawEndpointToCube (H : PositiveHurst) (s : ℝ) :
    rawEndpointToCube ∘ exactStatePairSample μ G b H s =ᵐ[μ] actualEndpointCubeSample μ G b H s := by
  have h (k : FastDiagonalIndex) :
      (fun ω ↦ (actualEndpointCubeSample μ G b H s ω).1 k) =ᵐ[μ]
        (fun ω ↦ (rawEndpointToCube (exactStatePairSample μ G b H s ω)).1 k) := by
    rcases k with ⟨e,i,n⟩
    let x := aggregateFast H i n 0
    let y := aggregateFast H i n s
    have he : fastDiagVector H s (e,(i,n)) =
        (Real.sqrt 2)⁻¹ • (if e then x+y else x-y) := by
      cases e <;> rfl
    have hL (ω : Ω) : (actualEndpointCubeSample μ G b H s ω).1 (e,(i,n)) =
        isonormalSample μ G b (fastDiagVector H s (e,(i,n))) ω := rfl
    have hR (ω : Ω) : (rawEndpointToCube (exactStatePairSample μ G b H s ω)).1 (e,(i,n)) =
        endpointFastDiag e (isonormalSample μ G b x ω) (isonormalSample μ G b y ω) := rfl
    filter_upwards [ae_endpointFastDiag μ G b e x y] with ω hω
    exact (hL ω).trans ((congrArg (fun z : WhiteChannels ↦ isonormalSample μ G b z ω) he).trans
      (hω.trans (hR ω).symm))
  filter_upwards [ae_all_iff.mpr h] with ω hω
  apply Prod.ext
  · exact funext (fun k ↦ (hω k).symm)
  · apply Prod.ext <;> funext i <;> cases i <;> rfl

#print axioms rawEndpointCubeEquiv
#print axioms ae_actual_rawEndpointToCube

end PositiveHurstFBM
