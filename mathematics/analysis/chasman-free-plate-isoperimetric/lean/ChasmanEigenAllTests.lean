import ChasmanCompactTestCalculus

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 1500000

def plateTestGrad {d:ℕ}(f:(Fin d→ℝ)→ℝ)(j:Fin d): (Fin d→ℝ)→ℝ:=platePartial f j
def plateTestHess {d:ℕ}(f:(Fin d→ℝ)→ℝ)(j k:Fin d):(Fin d→ℝ)→ℝ:=platePartial (platePartial f j) k

lemma plate_smooth_weakH2 {d:ℕ}(hd:2≤d){f:(Fin d→ℝ)→ℝ}(hf:ContDiff ℝ plateSmoothOrder f):
    PlateWeakH2 (actualOriginBall d) f (plateTestGrad f) (plateTestHess f):=by
  have h₁(j:Fin d):ContDiff ℝ 1 (platePartial f j):=(plate_partial_smooth hf j).of_le plate_smooth_order_one
  have h₂(j k:Fin d):ContDiff ℝ 1 (platePartial (platePartial f j) k):=
    (plate_partial_smooth (plate_partial_smooth hf j) k).of_le plate_smooth_order_one
  refine ⟨plate_test_function_memLp (hf.of_le plate_smooth_order_one),fun j=>plate_test_function_memLp (h₁ j),
    fun j k=>plate_test_function_memLp (h₂ j k),fun j=>plate_smooth_weak_partial_on_ball hd (hf.of_le plate_smooth_order_one) j,
    fun j k=>plate_smooth_weak_partial_on_ball hd (h₁ j) k⟩

lemma plate_constant_weakH2 {d:ℕ}(hd:2≤d)(c:ℝ):
    PlateWeakH2 (actualOriginBall d) (fun _:Fin d→ℝ=>c) (fun _ _=>0) (fun _ _ _=>0):=by
  have h:=plate_smooth_weakH2 hd (contDiff_const:ContDiff ℝ plateSmoothOrder (fun _:Fin d→ℝ=>c))
  have A:plateTestGrad (fun _:Fin d→ℝ=>c)=(fun _ _=>0):=by funext j x;exact plate_partial_const c j x
  have B:plateTestHess (fun _:Fin d→ℝ=>c)=(fun _ _ _=>0):=by
    funext j k x
    unfold plateTestHess
    have E:platePartial (fun _:Fin d→ℝ=>c) j=(fun _=>0):=funext (plate_partial_const c j)
    rw [E];exact plate_partial_const 0 k x
  rw [A,B] at h
  exact h

lemma plate_ball_integral_const {d:ℕ}(c:ℝ):
    (∫x in actualOriginBall d,c)=actualBallVolume d*c:=by
  rw [integral_const,smul_eq_mul]
  congr 1
  unfold actualBallVolume
  rw [measureReal_def]
  rw [Measure.restrict_apply_univ]

/-- The actual mean-zero first weak variational equation holds against
every genuine weak-H² test after subtracting its constant mean. -/
theorem plate_first_eigen_all_tests {d:ℕ}(hd:2≤d){σ τ:ℝ}
    {F:(Fin d→ℝ)→ℝ}{G:Fin d→(Fin d→ℝ)→ℝ}{H:Fin d→Fin d→(Fin d→ℝ)→ℝ}
    (hW:PlateWeakH2 (actualOriginBall d) F G H)(hMean:(∫x in actualOriginBall d,F x)=0)
    (hE:PlateBallWeakFirstEigen σ τ F G H)
    {f:(Fin d→ℝ)→ℝ}{g:Fin d→(Fin d→ℝ)→ℝ}{h:Fin d→Fin d→(Fin d→ℝ)→ℝ}
    (T:PlateWeakH2 (actualOriginBall d) f g h):
    plateBallBilinear σ τ G g H h=plateFirstRayleigh (actualOriginBall d) σ τ*plateBallPair F f:=by
  let μ:=volume.restrict (actualOriginBall d)
  letI:IsFiniteMeasure μ:=⟨by dsimp [μ];rw [Measure.restrict_apply_univ];exact (actual_ball_measure_finite d).lt_top⟩
  let c:ℝ:=-(∫x in actualOriginBall d,f x)/actualBallVolume d
  have hc:(∫x in actualOriginBall d,c)=-(∫x in actualOriginBall d,f x):=by
    rw [plate_ball_integral_const];unfold c;field_simp [(actual_ball_volume_positive d).ne']
  have S:PlateWeakH2 (actualOriginBall d) (fun x=>f x+c) g h:=by
    simpa only [add_zero] using plate_ball_weakH2_add T (plate_constant_weakH2 hd c)
  have hM:(∫x in actualOriginBall d,f x+c)=0:=by
    have I:Integrable f μ:=T.1.integrable (by norm_num)
    have E:(∫x,f x+c ∂μ)=(∫x,f x ∂μ)+(∫x,c ∂μ):=integral_add I (integrable_const c)
    rw [E,hc,add_neg_cancel]
  have hPair:plateBallPair F (fun x=>f x+c)=plateBallPair F f:=by
    unfold plateBallPair
    have E:(fun x=>F x*(f x+c))=(fun x=>F x*f x+c*F x):=by funext x;ring
    rw [E]
    have I:Integrable F μ:=hW.1.integrable (by norm_num)
    have I2:Integrable (fun x=>F x*f x) μ:=hW.1.integrable_mul T.1
    have J:(∫x,F x*f x+c*F x ∂μ)=(∫x,F x*f x ∂μ)+(∫x,c*F x ∂μ):=
      integral_add I2 (I.const_mul c)
    rw [J,integral_const_mul,hMean,mul_zero,add_zero]
  have E:=hE _ _ _ S hM
  rw [hPair] at E
  exact E

#print axioms plate_smooth_weakH2
#print axioms plate_first_eigen_all_tests
end
end ChasmanFreePlate
