import ASEPGenericBrownianInfiniteHorizonLaw
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
theorem asepJ1CadlagDistLEOne (x y:ASEPJ1CadlagPath):dist x y≤1:=by
  change (asepJ1BoundedDistance x.val y.val).toReal≤1
  have h:asepJ1BoundedDistance x.val y.val≤1:=min_le_left _ _
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top h
structure ASEPJ1HorizonFamily where
  path : ℕ→ASEPJ1CadlagPath
def asepJ1HorizonWeight (n:ℕ):ℝ:=(1/2:ℝ)^n
theorem asepJ1HorizonWeightPos (n:ℕ):0<asepJ1HorizonWeight n:=by unfold asepJ1HorizonWeight;positivity
theorem asepJ1HorizonWeightSummable:Summable asepJ1HorizonWeight:=summable_geometric_of_lt_one (by norm_num) (by norm_num)
def asepJ1HorizonDist (x y:ASEPJ1HorizonFamily):ℝ:=∑'n:ℕ,asepJ1HorizonWeight n*dist (x.path n) (y.path n)
theorem asepJ1HorizonDistSummable (x y:ASEPJ1HorizonFamily):Summable (fun n=>asepJ1HorizonWeight n*dist (x.path n) (y.path n)):=
  Summable.of_nonneg_of_le (fun n=>mul_nonneg (asepJ1HorizonWeightPos n).le dist_nonneg)
    (fun n=>by simpa only [mul_one] using mul_le_mul_of_nonneg_left (asepJ1CadlagDistLEOne (x.path n) (y.path n)) (asepJ1HorizonWeightPos n).le) asepJ1HorizonWeightSummable
theorem asepJ1HorizonDistCoordinateBound (x y:ASEPJ1HorizonFamily)(n:ℕ):
    asepJ1HorizonWeight n*dist (x.path n) (y.path n)≤asepJ1HorizonDist x y:=
  (asepJ1HorizonDistSummable x y).le_tsum n (fun j _=>mul_nonneg (asepJ1HorizonWeightPos j).le dist_nonneg)
instance :MetricSpace ASEPJ1HorizonFamily where
  dist:=asepJ1HorizonDist
  dist_self x:=by simp [asepJ1HorizonDist]
  dist_comm x y:=by unfold asepJ1HorizonDist;congr 1;funext n;rw [dist_comm]
  dist_triangle x y z:=by
    unfold asepJ1HorizonDist
    rw [←(asepJ1HorizonDistSummable x y).tsum_add (asepJ1HorizonDistSummable y z)]
    apply Summable.tsum_le_tsum _ (asepJ1HorizonDistSummable x z) ((asepJ1HorizonDistSummable x y).add (asepJ1HorizonDistSummable y z))
    intro n
    rw [←mul_add]
    exact mul_le_mul_of_nonneg_left (dist_triangle _ _ _) (asepJ1HorizonWeightPos n).le
  eq_of_dist_eq_zero {x y} hx:=by
    have h:∀n,dist (x.path n) (y.path n)=0:=by
      intro n
      have H:=asepJ1HorizonDistCoordinateBound x y n
      change asepJ1HorizonDist x y=0 at hx
      rw [hx] at H
      exact le_antisymm (nonpos_of_mul_nonpos_right H (asepJ1HorizonWeightPos n)) dist_nonneg
    cases x with
    | mk X=>cases y with
      | mk Y=>congr 1;funext n;exact eq_of_dist_eq_zero (h n)
instance :MeasurableSpace ASEPJ1HorizonFamily:=borel _
instance :BorelSpace ASEPJ1HorizonFamily:=⟨rfl⟩
theorem asepJ1HorizonCoordinateLipschitz (n:ℕ):
    LipschitzWith ((asepJ1HorizonWeight n)⁻¹).toNNReal (fun x:ASEPJ1HorizonFamily=>x.path n):=by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr (asepJ1HorizonWeightPos n).le),←div_eq_inv_mul]
  apply (le_div_iff₀ (asepJ1HorizonWeightPos n)).mpr
  rw [mul_comm]
  exact asepJ1HorizonDistCoordinateBound x y n
def asepJ1HorizonZero:ASEPJ1CadlagPath:=asepBrownianCadlagPath 0
def asepJ1HorizonTruncate (N:ℕ)(x:ASEPJ1HorizonFamily):ASEPJ1HorizonFamily:=⟨fun n=>if n<N then x.path n else asepJ1HorizonZero⟩
theorem asepJ1HorizonTruncationBound (N:ℕ)(x:ASEPJ1HorizonFamily):dist (asepJ1HorizonTruncate N x) x≤2*asepJ1HorizonWeight N:=by
  change asepJ1HorizonDist _ _≤_
  unfold asepJ1HorizonDist
  have hs: (∑ i ∈ Finset.range N,asepJ1HorizonWeight i*dist ((asepJ1HorizonTruncate N x).path i) (x.path i))=0:=by
    apply Finset.sum_eq_zero
    intro i hi
    simp [asepJ1HorizonTruncate,Finset.mem_range.mp hi]
  rw [←sum_add_tsum_nat_add N (asepJ1HorizonDistSummable (asepJ1HorizonTruncate N x) x),hs,zero_add]
  have hf:Summable (fun n=>asepJ1HorizonWeight (n+N)*dist ((asepJ1HorizonTruncate N x).path (n+N)) (x.path (n+N))):=
    (summable_nat_add_iff N).mpr (asepJ1HorizonDistSummable _ _)
  have hg:Summable (fun n=>asepJ1HorizonWeight (n+N)):=(summable_nat_add_iff N).mpr asepJ1HorizonWeightSummable
  calc
    _≤∑'n:ℕ,asepJ1HorizonWeight (n+N):=Summable.tsum_le_tsum (fun n=>by simpa only [mul_one] using mul_le_mul_of_nonneg_left (asepJ1CadlagDistLEOne _ _) (asepJ1HorizonWeightPos (n+N)).le) hf hg
    _=2*asepJ1HorizonWeight N:=by
      unfold asepJ1HorizonWeight
      simp_rw [pow_add]
      rw [tsum_mul_right,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
#print axioms asepJ1CadlagDistLEOne
#print axioms asepJ1HorizonDistSummable
#print axioms asepJ1HorizonDistCoordinateBound
#print axioms instMetricSpaceASEPJ1HorizonFamily
#print axioms asepJ1HorizonCoordinateLipschitz
#print axioms asepJ1HorizonTruncationBound
end
end ASEPTwoPin
