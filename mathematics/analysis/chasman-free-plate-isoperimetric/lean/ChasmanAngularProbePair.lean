import ChasmanPhysicalPolynomialDensity

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure MvPolynomial
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 1600000

def plateProbePair {d:ℕ}(n:ℕ)(F:(Fin d→ℝ)→ℝ)(p:PlatePoly d):ℝ:=
  plateBallPair F (plateAngularProbe n p)

lemma plate_probe_pair_add {d:ℕ}(n:ℕ){F:(Fin d→ℝ)→ℝ}
    (hF:MemLp F 2 (volume.restrict (actualOriginBall d)))(p q:PlatePoly d):
    plateProbePair n F (p+q)=plateProbePair n F p+plateProbePair n F q:=by
  unfold plateProbePair plateBallPair
  have e:(fun x=>F x*plateAngularProbe n (p+q) x)=
    (fun x=>F x*plateAngularProbe n p x+F x*plateAngularProbe n q x):=by
    funext x;unfold plateAngularProbe;rw [map_add];ring
  rw [e]
  exact integral_add (hF.integrable_mul (plate_probe_ball_memLp n p)) (hF.integrable_mul (plate_probe_ball_memLp n q))

lemma plate_probe_pair_scalar {d:ℕ}(n:ℕ)(F:(Fin d→ℝ)→ℝ)(a:ℝ)(p:PlatePoly d):
    plateProbePair n F (C a*p)=a*plateProbePair n F p:=by
  unfold plateProbePair plateBallPair
  have E:(fun x=>F x*plateAngularProbe n (C a*p) x)=
    fun x=>a*(F x*plateAngularProbe n p x):=by
    funext x;unfold plateAngularProbe;rw [map_mul,eval_C];ring
  rw [E,integral_const_mul]

lemma plate_probe_pair_zero {d:ℕ}(n:ℕ)(F:(Fin d→ℝ)→ℝ):plateProbePair n F 0=0:=by
  unfold plateProbePair plateBallPair plateAngularProbe
  simp

lemma plate_probe_pair_sum {d:ℕ}{ι:Type*}(n:ℕ){F:(Fin d→ℝ)→ℝ}
    (hF:MemLp F 2 (volume.restrict (actualOriginBall d)))(s:Finset ι)(p:ι→PlatePoly d):
    plateProbePair n F (∑i∈s,p i)=∑i∈s,plateProbePair n F (p i):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp [plate_probe_pair_zero]
  | insert a s ha IH=>rw [Finset.sum_insert ha,Finset.sum_insert ha,plate_probe_pair_add n hF,IH]

lemma plate_probe_pair_neg {d:ℕ}(n:ℕ)(F:(Fin d→ℝ)→ℝ)(p:PlatePoly d):
    plateProbePair n F (-p)= -plateProbePair n F p:=by
  simpa using plate_probe_pair_scalar n F (-1) p

def plateWeakAngularPair {d:ℕ}(n:ℕ)(G:Fin d→(Fin d→ℝ)→ℝ)(p:PlatePoly d):ℝ:=
  (1/2:ℝ)*(∑i,∑j,plateBallPair (plateAngularField G i j) (plateAngularProbe n (platePolyRot p i j)))

/-- For all physical weak first-derivative graphs F,G, the actual
cutoff polynomial angular form is precisely the formal Casimir tested
against F, with the literal factor -1/2. -/
theorem plate_weak_angular_pair_casimir {d:ℕ}(n:ℕ){F:(Fin d→ℝ)→ℝ}
    {G:Fin d→(Fin d→ℝ)→ℝ}(hF:MemLp F 2 (volume.restrict (actualOriginBall d)))
    (hG:∀j,MemLp (G j) 2 (volume.restrict (actualOriginBall d)))
    (hW:∀j,PlateWeakPartialOn (actualOriginBall d) j F (G j))
    (p:PlatePoly d):
    plateWeakAngularPair n G p= -(1/2:ℝ)*plateProbePair n F (platePolyCasimir p):=by
  have E(i j:Fin d):plateBallPair (plateAngularField G i j) (plateAngularProbe n (platePolyRot p i j))=
    -plateProbePair n F (platePolyRot (platePolyRot p i j) i j):=by
    let q:=platePolyRot p i j
    have H:=plate_actual_angular_weak_ibp hF hG hW (plateAngularProbe n q)
      ((plate_angular_probe_smooth n q).of_le (by norm_num)) (plate_angular_probe_compact n q)
      (plate_angular_probe_tsupport n q) i j
    have HO:plateAngularTest (plateAngularProbe n q) i j=plateAngularProbe n (platePolyRot q i j):=
      funext (plate_angular_probe_rotation n q i j)
    rw [HO] at H;exact H
  unfold plateWeakAngularPair platePolyCasimir
  simp_rw [E,Finset.sum_neg_distrib,plate_probe_pair_sum n hF]
  ring

theorem plate_weak_angular_pair_eigen {d:ℕ}(n:ℕ){F:(Fin d→ℝ)→ℝ}
    {G:Fin d→(Fin d→ℝ)→ℝ}(hF:MemLp F 2 (volume.restrict (actualOriginBall d)))
    (hG:∀j,MemLp (G j) 2 (volume.restrict (actualOriginBall d)))
    (hW:∀j,PlateWeakPartialOn (actualOriginBall d) j F (G j))
    (p:PlatePoly d)(lambda:ℝ)(hP:platePolyCasimir p= -C (2*lambda)*p):
    plateWeakAngularPair n G p=lambda*plateProbePair n F p:=by
  rw [plate_weak_angular_pair_casimir n hF hG hW,hP,show -C (2*lambda)=C (-2*lambda) by simp,plate_probe_pair_scalar]
  ring

/-- Every smooth actual probe has its literal classical partial
derivatives as distributional derivatives, without the missing
separated-mode regularity assumption. -/
lemma plate_smooth_weak_partial_on_ball {d:ℕ}(hd:2≤d)
    {f:(Fin d→ℝ)→ℝ}(hf:ContDiff ℝ 1 f)(j:Fin d):
    PlateWeakPartialOn (actualOriginBall d) j f (platePartial f j):=by
  have hB(g:(Fin d→ℝ)→ℝ)(hg:Continuous g)(K:Set (Fin d→ℝ))(hK:IsCompact K):
      PlateBounded (volume.restrict K) g:=by
    obtain ⟨C,hC⟩:=hK.exists_bound_of_continuousOn hg.continuousOn
    refine ⟨hg.measurable.aestronglyMeasurable,max 0 C,le_max_left _ _,?_⟩
    filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with x hx
    exact (hC x hx).trans (le_max_right _ _)
  have hD:Continuous (platePartial f j):=(hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  exact (actual_weak_of_coordinate_fields hd j f (platePartial f j) 0 (hB f hf.continuous) (hB _ hD)
    (fun x _=>plate_partial_line_derivative (hf.differentiable (by norm_num)) x j)).on_domain

def plateProbeGrad {d:ℕ}(n:ℕ)(p:PlatePoly d)(j:Fin d): (Fin d→ℝ)→ℝ:=
  platePartial (plateAngularProbe n p) j

def plateProbeAngularPair {d:ℕ}(n:ℕ)(p q:PlatePoly d):ℝ:=
  plateWeakAngularPair n (plateProbeGrad n p) q

lemma plate_probe_grad_memLp {d:ℕ}(n:ℕ)(p:PlatePoly d)(j:Fin d):
    MemLp (plateProbeGrad n p j) 2 (volume.restrict (actualOriginBall d)):=
  plate_test_partial_memLp ((plate_angular_probe_smooth n p).of_le (by norm_num)) j

lemma plate_probe_grad_weak {d:ℕ}(hd:2≤d)(n:ℕ)(p:PlatePoly d)(j:Fin d):
    PlateWeakPartialOn (actualOriginBall d) j (plateAngularProbe n p) (plateProbeGrad n p j):=
  plate_smooth_weak_partial_on_ball hd ((plate_angular_probe_smooth n p).of_le (by norm_num)) j

lemma plate_probe_grad_angular {d:ℕ}(n:ℕ)(p:PlatePoly d)(i j:Fin d):
    plateAngularField (plateProbeGrad n p) i j=plateAngularProbe n (platePolyRot p i j):=
  funext (plate_angular_probe_rotation n p i j)

theorem plate_probe_angular_pair_symm {d:ℕ}(n:ℕ)(p q:PlatePoly d):
    plateProbeAngularPair n p q=plateProbeAngularPair n q p:=by
  unfold plateProbeAngularPair plateWeakAngularPair
  simp_rw [plate_probe_grad_angular]
  congr 1
  exact Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl
    (fun j _=>plate_ball_pair_comm _ _))

lemma plate_probe_angular_pair_self {d:ℕ}(n:ℕ)(p:PlatePoly d):
    plateProbeAngularPair n p p=plateAngularEnergy (plateProbeGrad n p):=by
  unfold plateProbeAngularPair plateWeakAngularPair
  rw [plate_angular_energy_expand (plate_probe_grad_memLp n p)]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [←plate_probe_grad_angular]
  unfold plateBallPair
  simp only [pow_two]

theorem plate_probe_angular_pair_eigen {d:ℕ}(hd:2≤d)(n:ℕ)(p q:PlatePoly d)(lambda:ℝ)
    (hq:platePolyCasimir q= -C (2*lambda)*q):
    plateProbeAngularPair n p q=lambda*plateProbePair n (plateAngularProbe n p) q:=
  plate_weak_angular_pair_eigen n (plate_probe_ball_memLp n p) (plate_probe_grad_memLp n p)
    (plate_probe_grad_weak hd n p) q lambda hq

#print axioms plate_weak_angular_pair_casimir
#print axioms plate_smooth_weak_partial_on_ball
#print axioms plate_probe_angular_pair_eigen
end
end ChasmanFreePlate
