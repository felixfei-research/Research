import ChasmanEigenAllTests

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 450000

lemma plate_ball_pair_sum_right {d:ℕ}{ι:Type*} (s:Finset ι)
    {F:(Fin d→ℝ)→ℝ}(hF:MemLp F 2 (volume.restrict (actualOriginBall d)))
    (f:ι→(Fin d→ℝ)→ℝ)(hf:∀i∈s,MemLp (f i) 2 (volume.restrict (actualOriginBall d))):
    plateBallPair F (fun x=>∑i∈s,f i x)=∑i∈s,plateBallPair F (f i):=by
  unfold plateBallPair
  simp_rw [Finset.mul_sum]
  exact integral_finset_sum s (fun i hi=>hF.integrable_mul (hf i hi))

lemma plate_ball_pair_sum_left {d:ℕ}{ι:Type*} (s:Finset ι)
    {F:(Fin d→ℝ)→ℝ}(hF:MemLp F 2 (volume.restrict (actualOriginBall d)))
    (f:ι→(Fin d→ℝ)→ℝ)(hf:∀i∈s,MemLp (f i) 2 (volume.restrict (actualOriginBall d))):
    plateBallPair (fun x=>∑i∈s,f i x) F=∑i∈s,plateBallPair (f i) F:=by
  rw [plate_ball_pair_comm,plate_ball_pair_sum_right s hF f hf]
  apply Finset.sum_congr rfl
  intro i hi;exact plate_ball_pair_comm _ _

lemma PlateCompactTest.memLp {d:ℕ}(T:PlateCompactTest d):
    MemLp T.f 2 (volume.restrict (actualOriginBall d)):=
  plate_test_function_memLp (T.smooth.of_le plate_smooth_order_one)

lemma plate_weak_pair_ibp {d:ℕ}{F D:(Fin d→ℝ)→ℝ}{j:Fin d}
    (h:PlateWeakPartialOn (actualOriginBall d) j F D)(T:PlateCompactTest d):
    plateBallPair D T.f= -plateBallPair F (T.partial j).f:=by
  have E:=h T.f (T.smooth.of_le plate_smooth_order_one) T.compact T.inside
  unfold plateBallPair
  change (∫x in actualOriginBall d,D x*T.f x)= -(∫x in actualOriginBall d,F x*platePartial T.f j x)
  linarith only [E]

lemma plate_weak_pair_ibp2 {d:ℕ}{F:(Fin d→ℝ)→ℝ}{G:Fin d→(Fin d→ℝ)→ℝ}
    {H:Fin d→Fin d→(Fin d→ℝ)→ℝ}(hW:PlateWeakH2 (actualOriginBall d) F G H)
    (T:PlateCompactTest d)(j k:Fin d):
    plateBallPair (H j k) T.f=plateBallPair F ((T.partial k).partial j).f:=by
  rw [plate_weak_pair_ibp (hW.2.2.2.2 j k) T,plate_weak_pair_ibp (hW.2.2.2.1 j) (T.partial k),neg_neg]

def plateTraceH {d:ℕ}(H:Fin d→Fin d→(Fin d→ℝ)→ℝ)(x:Fin d→ℝ):ℝ:=∑j,H j j x

lemma plate_trace_hessian_memLp {d:ℕ}{F:(Fin d→ℝ)→ℝ}{G:Fin d→(Fin d→ℝ)→ℝ}
    {H:Fin d→Fin d→(Fin d→ℝ)→ℝ}(hW:PlateWeakH2 (actualOriginBall d) F G H):
    MemLp (plateTraceH H) 2 (volume.restrict (actualOriginBall d)):=by
  unfold plateTraceH
  convert memLp_finset_sum' (Finset.univ:Finset (Fin d)) (f:=fun j=>H j j)
    (fun j _=>hW.2.2.1 j j) using 1
  ext x
  simp [Finset.sum_apply]

lemma plate_laplace_trace_weak {d:ℕ}{F:(Fin d→ℝ)→ℝ}{G:Fin d→(Fin d→ℝ)→ℝ}
    {H:Fin d→Fin d→(Fin d→ℝ)→ℝ}(hW:PlateWeakH2 (actualOriginBall d) F G H)
    (T:PlateCompactTest d):
    plateBallPair (plateTraceH H) T.f=plateBallPair F T.laplace.f:=by
  change plateBallPair (fun x=>∑j,H j j x) T.f=plateBallPair F (fun x=>∑j,platePartial (platePartial T.f j) j x)
  have hD(j:Fin d):MemLp (platePartial (platePartial T.f j) j) 2 (volume.restrict (actualOriginBall d)):=
    ((T.partial j).partial j).memLp
  rw [plate_ball_pair_sum_left Finset.univ T.memLp (fun j=>H j j) (fun j _=>hW.2.2.1 j j),
    plate_ball_pair_sum_right Finset.univ hW.1 (fun j=>platePartial (platePartial T.f j) j) (fun j _=>hD j)]
  apply Finset.sum_congr rfl
  intro j hj
  exact plate_weak_pair_ibp2 hW T j j

lemma plate_weak_hessian_pair_diagonal {d:ℕ}{F:(Fin d→ℝ)→ℝ}{G:Fin d→(Fin d→ℝ)→ℝ}
    {H:Fin d→Fin d→(Fin d→ℝ)→ℝ}(hW:PlateWeakH2 (actualOriginBall d) F G H)
    (T:PlateCompactTest d)(j k:Fin d):
    plateBallPair (H j k) (plateTestHess T.f j k)=
      plateBallPair F (platePartial (platePartial (platePartial (platePartial T.f k) k) j) j):=by
  change plateBallPair (H j k) ((T.partial j).partial k).f=_
  rw [plate_weak_pair_ibp2 hW ((T.partial j).partial k) j k]
  change plateBallPair F (platePartial (platePartial (platePartial (platePartial T.f j) k) k) j)=_
  rw [plate_partial_commute T.smooth j k,plate_partial_commute (plate_partial_smooth T.smooth k) j k]

lemma plate_weak_bilinear_compacttest {d:ℕ}{σ τ:ℝ}
    {F:(Fin d→ℝ)→ℝ}{G:Fin d→(Fin d→ℝ)→ℝ}{H:Fin d→Fin d→(Fin d→ℝ)→ℝ}
    (hW:PlateWeakH2 (actualOriginBall d) F G H)(T:PlateCompactTest d):
    plateBallBilinear σ τ G (plateTestGrad T.f) H (plateTestHess T.f)=
      plateBallPair F T.laplace.laplace.f-τ*plateBallPair F T.laplace.f:=by
  let D(j k:Fin d): (Fin d→ℝ)→ℝ:=platePartial (platePartial (platePartial (platePartial T.f k) k) j) j
  have hD(j k:Fin d):MemLp (D j k) 2 (volume.restrict (actualOriginBall d)):=
    ((((T.partial k).partial k).partial j).partial j).memLp
  have hS(j:Fin d):MemLp (fun x=>∑k,D j k x) 2 (volume.restrict (actualOriginBall d)):=by
    convert memLp_finset_sum' (Finset.univ:Finset (Fin d)) (f:=D j) (fun k _=>hD j k) using 1
    ext x
    simp [Finset.sum_apply]
  have HS:(∑j,∑k,plateBallPair F (D j k))=plateBallPair F T.laplace.laplace.f:=by
    have E:T.laplace.laplace.f=(fun x=>∑j,∑k,D j k x):=
      funext (plate_laplace_double_expand T.smooth)
    rw [E,plate_ball_pair_sum_right Finset.univ hW.1 (fun j x=>∑k,D j k x) (fun j _=>hS j)]
    apply Finset.sum_congr rfl
    intro j hj
    exact (plate_ball_pair_sum_right Finset.univ hW.1 (D j) (fun k _=>hD j k)).symm
  have Hf:(∑j,∑k,plateBallPair (H j k) (plateTestHess T.f j k))=plateBallPair F T.laplace.laplace.f:=by
    rw [←HS]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro k hk
    exact plate_weak_hessian_pair_diagonal hW T j k
  have Ht:(∑j,∑k,plateBallPair (H j j) (plateTestHess T.f k k))=plateBallPair F T.laplace.laplace.f:=by
    rw [←HS]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro k hk
    exact plate_weak_pair_ibp2 hW ((T.partial k).partial k) j j
  have Gs:(∑j,plateBallPair (G j) (plateTestGrad T.f j))= -plateBallPair F T.laplace.f:=by
    let D2(j:Fin d): (Fin d→ℝ)→ℝ:=platePartial (platePartial T.f j) j
    have hD2(j:Fin d):MemLp (D2 j) 2 (volume.restrict (actualOriginBall d)):=
      ((T.partial j).partial j).memLp
    have E(j:Fin d):plateBallPair (G j) (plateTestGrad T.f j)=
      -plateBallPair F (D2 j):=plate_weak_pair_ibp (hW.2.2.2.1 j) (T.partial j)
    calc
      _ = ∑j,-plateBallPair F (D2 j):=Finset.sum_congr rfl (fun j _=>E j)
      _ = -∑j,plateBallPair F (D2 j):=Finset.sum_neg_distrib _
      _ = _ :=by
        change -(∑j,plateBallPair F (D2 j))= -plateBallPair F (fun x=>∑j,D2 j x)
        rw [plate_ball_pair_sum_right Finset.univ hW.1 D2 (fun j _=>hD2 j)]
  unfold plateBallBilinear
  rw [Hf,Ht,Gs]
  ring

/-- Actual variational ball eigenfunction satisfies the biharmonic
equation in distributions on the open unit ball, without any
smoothness or separated-profile hypothesis on the eigenfunction. -/
theorem plate_actual_first_biharmonic_distribution {d:ℕ}(hd:2≤d){σ τ:ℝ}
    {F:(Fin d→ℝ)→ℝ}{G:Fin d→(Fin d→ℝ)→ℝ}{H:Fin d→Fin d→(Fin d→ℝ)→ℝ}
    (hW:PlateWeakH2 (actualOriginBall d) F G H)(hMean:(∫x in actualOriginBall d,F x)=0)
    (hE:PlateBallWeakFirstEigen σ τ F G H)(T:PlateCompactTest d):
    plateBallPair F T.laplace.laplace.f-τ*plateBallPair F T.laplace.f=
      plateFirstRayleigh (actualOriginBall d) σ τ*plateBallPair F T.f:=by
  rw [←plate_weak_bilinear_compacttest hW T]
  exact plate_first_eigen_all_tests hd hW hMean hE (plate_smooth_weakH2 hd T.smooth)

#print axioms plate_laplace_trace_weak
#print axioms plate_weak_bilinear_compacttest
#print axioms plate_actual_first_biharmonic_distribution
end
end ChasmanFreePlate
