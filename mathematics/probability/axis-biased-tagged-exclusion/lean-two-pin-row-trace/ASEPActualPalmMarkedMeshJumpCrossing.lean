import ASEPActualPalmMarkedMartingaleGridEnergyLiminf
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 6000000

def actualPalmMeshCrossingIndex (T:NNReal) (N n:ℕ) (t:NNReal):ℕ:=
  if h:∃i,t≤actualPalmMarkedClippedMeshTime T n i then Nat.find h-1 else 0

theorem actualPalmMeshCrossingIndexBounds (T:NNReal) (N n:ℕ) (hN:T≤N) (hn:0<n) (t:NNReal) (ht:0<t) (htT:t≤T):
    let i:=actualPalmMeshCrossingIndex T N n t
    let q:=actualPalmMarkedClippedMeshTime T n
    i<N*n∧q i<t∧t≤q (i+1)∧(q (i+1):ℝ)-(q i:ℝ)≤1/(n:ℝ):=by
  dsimp only
  let q:=actualPalmMarkedClippedMeshTime T n
  have hEnd:q (N*n)=T:=actualPalmMarkedClippedMeshTimeEnd T N n hN hn
  have h:∃i,t≤q i:=⟨N*n,by rw [hEnd];exact htT⟩
  let i:=Nat.find h
  have hi:t≤q i:=Nat.find_spec h
  have hiN:i≤N*n:=Nat.find_min' h (show t≤q (N*n) by rw [hEnd];exact htT)
  have hip:0 < i:=by
    by_contra! h0
    have hiz:i=0:=by omega
    rw [hiz,show q 0=0 from actualPalmMarkedClippedMeshTimeZero T n] at hi
    exact (not_le_of_gt ht) hi
  have hSub:i-1+1=i:=by omega
  have hlt:q (i-1) < t:=lt_of_not_ge (Nat.find_min h (show i-1 < i by omega))
  have hI:actualPalmMeshCrossingIndex T N n t=i-1:=dif_pos h
  rw [hI]
  refine ⟨by omega,hlt,?_,(actualPalmMarkedClippedMeshStepBound T n (i-1) hn).2⟩
  simpa [hSub] using hi

theorem actualPalmMeshCrossingIndexLimit (T:NNReal) (N:ℕ) (hN:T≤N) (t:NNReal) (ht:0<t) (htT:t≤T):
    let i:=fun m:ℕ=>actualPalmMeshCrossingIndex T N (m+1) t
    let q:=fun m:ℕ=>actualPalmMarkedClippedMeshTime T (m+1)
    Tendsto (fun m=>(q m (i m):ℝ)) atTop (𝓝[<] (t:ℝ))∧
    Tendsto (fun m=>(q m (i m+1):ℝ)) atTop (𝓝[≥] (t:ℝ)):=by
  dsimp only
  let i:=fun m:ℕ=>actualPalmMeshCrossingIndex T N (m+1) t
  let q:=fun m:ℕ=>actualPalmMarkedClippedMeshTime T (m+1)
  have hB (m:ℕ):q m (i m)<t∧t≤q m (i m+1)∧(q m (i m+1):ℝ)-(q m (i m):ℝ)≤1/((m:ℝ)+1):=by
    simpa using (actualPalmMeshCrossingIndexBounds T N (m+1) hN (by omega) t ht htT).2
  have hZ:Tendsto (fun m:ℕ=>1/((m:ℝ)+1)) atTop (𝓝 0):=by
    simpa [one_div] using tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  constructor
  · rw [tendsto_nhdsWithin_iff]
    refine ⟨?_,Eventually.of_forall fun m=>show (q m (i m):ℝ)<t by exact_mod_cast (hB m).1⟩
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hZ.eventually (eventually_lt_nhds hε)] with m hm
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (show (q m (i m):ℝ)≤t by exact_mod_cast (hB m).1.le))]
    have h1: (t:ℝ)≤(q m (i m+1):ℝ):=by exact_mod_cast (hB m).2.1
    linarith [(hB m).2.2]
  · rw [tendsto_nhdsWithin_iff]
    refine ⟨?_,Eventually.of_forall fun m=>show (t:ℝ)≤(q m (i m+1):ℝ) by exact_mod_cast (hB m).2.1⟩
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hZ.eventually (eventually_lt_nhds hε)] with m hm
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (show (t:ℝ)≤(q m (i m+1):ℝ) by exact_mod_cast (hB m).2.1))]
    have h1:(q m (i m):ℝ)<t:=by exact_mod_cast (hB m).1
    linarith [(hB m).2.2]
#print axioms actualPalmMeshCrossingIndexBounds
#print axioms actualPalmMeshCrossingIndexLimit
end
end ASEPTwoPin
