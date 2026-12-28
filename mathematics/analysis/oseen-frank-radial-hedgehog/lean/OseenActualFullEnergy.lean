import OseenActualSobolevData
open Real Set MeasureTheory Filter
noncomputable section
namespace OseenRecovery

theorem ballRadiusPositive (y:Vec3) (hy:y≠0) : 0<radius y := by
  unfold radius
  apply Real.sqrt_pos.mpr
  have hz : ∃ i:Fin 3,y i≠0 := by
    by_contra h
    push_neg at h
    apply hy
    funext i; exact h i
  obtain ⟨i,hi⟩:=hz
  unfold vdot
  fin_cases i <;> simp at hi <;> nlinarith only [sq_nonneg (y 0),sq_nonneg (y 1),sq_nonneg (y 2),sq_pos_of_ne_zero hi]

theorem ballInteriorTime (y:Vec3) (hy:y∈euclideanUnitBall) (h0:y≠0) : 0<cartTime y := by
  have hr := ballRadiusPositive y h0
  have h1:radius y<1 := by
    unfold radius
    rw [Real.sqrt_lt (by unfold vdot; nlinarith [sq_nonneg (y 0),sq_nonneg (y 1),sq_nonneg (y 2)]) (by norm_num)]
    simpa using hy
  exact neg_pos.mpr (Real.log_neg hr h1)

theorem actualPuncturedBallLocalLip (T γ l0 l r r0 N:ℝ)
    (hT:32<T) (hγ:0<γ) (hp0:0<l0) (h1:l0<l) (h2:l<r) (h3:r<r0) (hp1:r0<Real.pi) (hN:2≤N) :
    ∀ y∈euclideanUnitBall,y≠0→LocalLipAt (cartField T γ l0 l r r0 N) y := by
  intro y hy hz
  exact cartFieldLocalLip T γ l0 l r r0 N y hT hγ hp0 h1 h2 h3 hp1 hN (ballRadiusPositive y hz) (ballInteriorTime y hy hz)

theorem dotSquareLe (u v:Vec3) : (vdot u v)^2≤vdot u u*vdot v v := by
  unfold vdot
  nlinarith only [sq_nonneg (u 0*v 1-u 1*v 0),sq_nonneg (u 0*v 2-u 2*v 0),sq_nonneg (u 1*v 2-u 2*v 1)]

theorem curlSquareBound (J:Fin 3→Fin 3→ℝ) : vdot (curl3 J) (curl3 J)≤2*frobSq J := by
  unfold curl3 frobSq vdot
  simp
  nlinarith only [sq_nonneg (J 2 1+J 1 2),sq_nonneg (J 0 2+J 2 0),sq_nonneg (J 1 0+J 0 1),
    sq_nonneg (J 0 0),sq_nonneg (J 1 1),sq_nonneg (J 2 2)]

theorem divSquareBound (J:Fin 3→Fin 3→ℝ) : (divcart J)^2≤3*frobSq J := by
  unfold divcart frobSq vdot
  nlinarith only [sq_nonneg (J 0 0-J 1 1),sq_nonneg (J 0 0-J 2 2),sq_nonneg (J 1 1-J 2 2),sq_nonneg (J 0 1),sq_nonneg (J 0 2),sq_nonneg (J 1 0),sq_nonneg (J 1 2),sq_nonneg (J 2 0),sq_nonneg (J 2 1)]

theorem crossDotIdentity (u v:Vec3) : vdot (cross3 u v) (cross3 u v) = vdot u u*vdot v v-(vdot u v)^2 := by unfold cross3 vdot; simp; ring

theorem cartComponentMeasurable (T γ l0 l r r0 N:ℝ)
    (hT:32<T) (hγ:0<γ) (h1:l0<l) (h2:l<r) (h3:r<r0) (i:Fin 3) :
    Measurable (fun y=>cartField T γ l0 l r r0 N y i) := by
  have ht:Measurable cartTime:=by unfold cartTime; exact Real.measurable_log.comp radius_continuous.measurable |>.neg
  have hθ:Measurable cartTheta:=by unfold cartTheta; exact Real.continuous_arccos.measurable.comp ((measurable_pi_apply 2).div radius_continuous.measurable)
  have ha:Measurable (fun y=>scheduleA T (cartTime y)):=(scheduleA_continuous T hT).measurable.comp ht
  have hb:Measurable (fun y=>scheduleB T γ (cartTime y)):=(scheduleB_continuous T γ hT hγ).measurable.comp ht
  have hh:Measurable (fun y=>taper l0 l r r0 (cartTheta y)):=(taper_continuous l0 l r r0 h1 h2 h3).measurable.comp hθ
  have hr:Measurable (fun y=>radialCartesian y i):=by unfold radialCartesian; exact (measurable_pi_apply i).div radius_continuous.measurable
  have hr0:Measurable radius:=radius_continuous.measurable
  have hc0:Measurable cylinder:=cylinder_continuous.measurable
  have hp:Measurable (fun y=>polarCartesian y i):=by
    fin_cases i <;> simp [polarCartesian] <;> fun_prop
  have hf:Measurable (fun y=>azimuthCartesian y i):=by
    fin_cases i <;> simp [azimuthCartesian] <;> fun_prop
  let p:=fun y:Vec3=>physicalParams T γ l0 l r r0 N (cartTime y) (cartTheta y)
  have hα:Measurable (fun y=>α (p y)):=by
    change Measurable (fun y=>taper l0 l r r0 (cartTheta y)*scheduleA T (cartTime y)*Real.cos (N*(cartTheta y-Real.pi/2)))
    fun_prop
  have hB:Measurable (fun y=>B (p y) N⁻¹):=by
    change Measurable (fun y=>N⁻¹*(taper l0 l r r0 (cartTheta y)^2*scheduleB T γ (cartTime y)*Real.sin (2*(N*(cartTheta y-Real.pi/2)))))
    fun_prop
  have hR:Measurable (fun y=>R (p y) N⁻¹):=Real.continuous_sqrt.measurable.comp (measurable_const.sub (hB.pow_const 2))
  have hA:Measurable (fun y=>A (p y) N⁻¹):=hR.mul (Real.continuous_cos.measurable.comp hα)
  have hC:Measurable (fun y=>C (p y) N⁻¹):=hR.mul (Real.continuous_sin.measurable.comp hα)
  unfold cartField
  simp only [ite_apply]
  change Measurable (fun y=>if cylinder y=0 then radialCartesian y i else A (p y) N⁻¹*radialCartesian y i+B (p y) N⁻¹*polarCartesian y i+C (p y) N⁻¹*azimuthCartesian y i)
  exact Measurable.ite (measurableSet_eq_fun cylinder_continuous.measurable measurable_const) hr (((hA.mul hr).add (hB.mul hp)).add (hC.mul hf))

def actualSplayDensity (T γ l0 l r r0 N:ℝ) (y:Vec3) := (divcart (Jcart T γ l0 l r r0 N y))^2
def actualTwistDensity (T γ l0 l r r0 N:ℝ) (y:Vec3) := (vdot (cartField T γ l0 l r r0 N y) (curl3 (Jcart T γ l0 l r r0 N y)))^2
def actualBendDensity (T γ l0 l r r0 N:ℝ) (y:Vec3) :=
  vdot (cross3 (cartField T γ l0 l r r0 N y) (curl3 (Jcart T γ l0 l r r0 N y))) (cross3 (cartField T γ l0 l r r0 N y) (curl3 (Jcart T γ l0 l r r0 N y)))

theorem actualEnergyIntegrabilities (T γ l0 l r r0 N:ℝ)
    (hT:32<T) (hγ:0<γ) (hp0:0<l0) (h1:l0<l) (h2:l<r) (h3:r<r0) (hp1:r0<Real.pi) (hN:2≤N) :
    IntegrableOn (actualSplayDensity T γ l0 l r r0 N) euclideanUnitBall volume ∧
    IntegrableOn (actualTwistDensity T γ l0 l r r0 N) euclideanUnitBall volume ∧
    IntegrableOn (actualBendDensity T γ l0 l r r0 N) euclideanUnitBall volume := by
  have hG:=actualGradientSquareIntegrable T γ l0 l r r0 N hT hγ hp0 h1 h2 h3 hp1 hN
  have hMeas (i j:Fin 3):Measurable (fun y=>Jcart T γ l0 l r r0 N y i j) := by
    unfold Jcart linearMatrix
    exact (measurable_pi_apply i).comp ((show Continuous (fun L : Vec3→L[ℝ]Vec3 => L (Pi.single j (1:ℝ))) from by fun_prop).measurable.comp (measurable_fderiv ℝ _))
  have hu (i:Fin 3):Measurable (fun y=>cartField T γ l0 l r r0 N y i):=cartComponentMeasurable T γ l0 l r r0 N hT hγ h1 h2 h3 i
  have hunit:=actualFieldUnitAE T γ l0 l r r0 N hT hγ h1 h2 h3 hN
  refine ⟨(hG.const_mul 3).mono' ?_ ?_,(hG.const_mul 2).mono' ?_ ?_,(hG.const_mul 2).mono' ?_ ?_⟩
  · apply Measurable.aestronglyMeasurable
    unfold actualSplayDensity divcart; fun_prop
  · filter_upwards with y
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact divSquareBound _
  · apply Measurable.aestronglyMeasurable
    unfold actualTwistDensity vdot curl3
    simp
    fun_prop
  · filter_upwards [hunit] with y hy
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    unfold actualTwistDensity
    exact (dotSquareLe _ _).trans (by rw [hy,one_mul]; exact curlSquareBound _)
  · apply Measurable.aestronglyMeasurable
    unfold actualBendDensity cross3 curl3 vdot
    simp
    fun_prop
  · filter_upwards [hunit] with y hy
    unfold actualBendDensity
    rw [Real.norm_eq_abs,abs_of_nonneg (by unfold vdot; nlinarith only [sq_nonneg ((cross3 (cartField T γ l0 l r r0 N y) (curl3 (Jcart T γ l0 l r r0 N y))) 0),sq_nonneg ((cross3 (cartField T γ l0 l r r0 N y) (curl3 (Jcart T γ l0 l r r0 N y))) 1),sq_nonneg ((cross3 (cartField T γ l0 l r r0 N y) (curl3 (Jcart T γ l0 l r r0 N y))) 2)])]
    rw [crossDotIdentity,hy,one_mul]
    exact (sub_le_self _ (sq_nonneg _)).trans (curlSquareBound _)

#print axioms actualPuncturedBallLocalLip
#print axioms actualEnergyIntegrabilities
end OseenRecovery
