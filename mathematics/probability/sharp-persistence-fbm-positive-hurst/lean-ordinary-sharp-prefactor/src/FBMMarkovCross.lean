import FBMTransition

/-!
The true compressed-state time cross-correlation operators form the
state *mean* semigroup. Its adjoint rows have support at most two, with
the original shifted-mix coefficient. This yields exact orthogonality
of every post-cut innovation against every earlier true latent
coordinate, not just against the present-state coordinates. Gaussian
block independence and the killed path semigroup are separate steps.
-/

noncomputable section
set_option maxHeartbeats 900000
open Set Filter
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

def latentUnit (i : LatentCoordinate) : LatentCoeff := lp.single 2 i (1 : ℝ)

theorem inner_latentUnit (i : LatentCoordinate) (x : LatentCoeff) :
    ⟪latentUnit i,x⟫_ℝ = x i := by
  rw [latentUnit,lp.inner_single_left]
  simp

theorem inner_latentUnit_right (i : LatentCoordinate) (x : LatentCoeff) :
    ⟪x,latentUnit i⟫_ℝ = x i := by rw [real_inner_comm,inner_latentUnit]

def slowDrift (H : PositiveHurst) (s : ℝ) (i : Bool) : ℝ :=
  Real.exp (-slowRate H.h i*s)

def fastDrift (H : PositiveHurst) (s : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-fastRate H.h n*s)

theorem slowDrift_add (H : PositiveHurst) (u v : ℝ) (i : Bool) :
    slowDrift H (u+v) i = slowDrift H u i * slowDrift H v i := by
  unfold slowDrift
  rw [mul_add,Real.exp_add]

theorem fastDrift_add (H : PositiveHurst) (u v : ℝ) (n : ℕ) :
    fastDrift H (u+v) n = fastDrift H u n * fastDrift H v n := by
  unfold fastDrift
  rw [mul_add,Real.exp_add]

theorem shiftedMix_add (H : PositiveHurst) (u v : ℝ) (i : Bool) (n : ℕ) :
    shiftedMix H i n (u+v) =
      fastDrift H u n * shiftedMix H i n v + shiftedMix H i n u * slowDrift H v i := by
  change shiftedMixBase H i n * (slowDrift H (u+v) i-fastDrift H (u+v) n) =
    fastDrift H u n * (shiftedMixBase H i n * (slowDrift H v i-fastDrift H v n)) +
      (shiftedMixBase H i n * (slowDrift H u i-fastDrift H u n)) * slowDrift H v i
  rw [slowDrift_add,fastDrift_add]
  ring

private theorem matrixSlowSlow (H : PositiveHurst) {s : ℝ} (hs : 0 ≤ s) (i j : Bool) :
    crossEntry H s (.inl i) (.inl j) = if j = i then slowDrift H s i else 0 := by
  change ⟪aggregateU H i 0,aggregateU H j s⟫_ℝ = _
  rw [aggregateU_cov H i j hs,sub_zero]
  simp [slowDrift,eq_comm]

private theorem matrixSlowFast (H : PositiveHurst) {s : ℝ} (hs : 0 ≤ s)
    (i : Bool) (k : Channel) :
    crossEntry H s (.inl i) (.inr k) = 0 :=
  aggregateU_fast_zero_later H i k.1 k.2 hs

private theorem matrixFastSlow (H : PositiveHurst) {s : ℝ} (hs : 0 ≤ s)
    (k : Channel) (i : Bool) :
    crossEntry H s (.inr k) (.inl i) = if i = k.1 then shiftedMix H k.1 k.2 s else 0 := by
  change ⟪aggregateFast H k.1 k.2 0,aggregateU H i s⟫_ℝ = _
  rw [aggregateFast_U_cov H k.1 i k.2 hs,sub_zero]
  by_cases h : i = k.1
  · subst i
    simp [shiftedMix,shiftedMixBase,fastSlowBase]
  · simp [h,Ne.symm h]

private theorem matrixFastFast (H : PositiveHurst) {s : ℝ} (hs : 0 ≤ s)
    (k j : Channel) :
    crossEntry H s (.inr k) (.inr j) = if j = k then fastDrift H s k.2 else 0 := by
  rcases k with ⟨i,n⟩
  rcases j with ⟨b,m⟩
  change ⟪aggregateFast H i n 0,aggregateFast H b m s⟫_ℝ = _
  rw [aggregateFast_cov]
  by_cases h : (b,m) = (i,n)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    simp [fastDrift,abs_of_nonneg hs]
  · simp [h,Ne.symm h]

theorem endpointCross_adjoint_coord (H : PositiveHurst) (s : ℝ) (i j : LatentCoordinate) :
    (endpointCross H s).adjoint (latentUnit i) j = crossEntry H s i j := by
  rw [← inner_latentUnit_right j,ContinuousLinearMap.adjoint_inner_left]
  exact endpointCross_matrix H s i j

theorem endpointCross_adjoint_slow (H : PositiveHurst) {s : ℝ} (hs : 0 ≤ s) (i : Bool) :
    (endpointCross H s).adjoint (latentUnit (.inl i)) =
      slowDrift H s i • latentUnit (.inl i) := by
  ext j
  rw [endpointCross_adjoint_coord]
  rcases j with j | k
  · rw [matrixSlowSlow H hs]
    by_cases h : j = i
    · subst j
      simp [latentUnit,lp.coeFn_smul,lp.coeFn_single]
    · have hj : (Sum.inl j : LatentCoordinate) ≠ .inl i := by simpa using h
      simp [latentUnit,lp.coeFn_smul,lp.coeFn_single,h,hj,Pi.single_eq_of_ne]
  · rw [matrixSlowFast H hs]
    simp [latentUnit,lp.coeFn_smul,lp.coeFn_single,Pi.single_eq_of_ne]

theorem endpointCross_adjoint_fast (H : PositiveHurst) {s : ℝ} (hs : 0 ≤ s) (k : Channel) :
    (endpointCross H s).adjoint (latentUnit (.inr k)) =
      shiftedMix H k.1 k.2 s • latentUnit (.inl k.1) +
        fastDrift H s k.2 • latentUnit (.inr k) := by
  ext j
  rw [endpointCross_adjoint_coord]
  rcases j with j|j
  · rw [matrixFastSlow H hs]
    by_cases h : j = k.1
    · subst j
      simp [latentUnit,lp.coeFn_add,lp.coeFn_smul,lp.coeFn_single,Pi.single_eq_of_ne]
    · have hj : (Sum.inl j : LatentCoordinate) ≠ .inl k.1 := by simpa using h
      simp [latentUnit,lp.coeFn_add,lp.coeFn_smul,lp.coeFn_single,h,hj,Pi.single_eq_of_ne]
  · rw [matrixFastFast H hs]
    by_cases h : j = k
    · subst j
      simp [latentUnit,lp.coeFn_add,lp.coeFn_smul,lp.coeFn_single,Pi.single_eq_of_ne]
    · have hj : (Sum.inr j : LatentCoordinate) ≠ .inr k := by simpa using h
      simp [latentUnit,lp.coeFn_add,lp.coeFn_smul,lp.coeFn_single,h,hj,Pi.single_eq_of_ne]

theorem endpointCross_at_slow (H : PositiveHurst) {s : ℝ} (hs : 0 ≤ s) (x : LatentCoeff)
    (i : Bool) :
    endpointCross H s x (.inl i) = slowDrift H s i * x (.inl i) := by
  rw [← inner_latentUnit,← ContinuousLinearMap.adjoint_inner_left,
    endpointCross_adjoint_slow H hs,real_inner_smul_left,inner_latentUnit]

theorem endpointCross_at_fast (H : PositiveHurst) {s : ℝ} (hs : 0 ≤ s) (x : LatentCoeff)
    (k : Channel) :
    endpointCross H s x (.inr k) =
      shiftedMix H k.1 k.2 s * x (.inl k.1) + fastDrift H s k.2 * x (.inr k) := by
  rw [← inner_latentUnit,← ContinuousLinearMap.adjoint_inner_left,
    endpointCross_adjoint_fast H hs,inner_add_left,real_inner_smul_left,
    real_inner_smul_left,inner_latentUnit,inner_latentUnit]

theorem endpointCross_semigroup (H : PositiveHurst) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    endpointCross H (u+v) = (endpointCross H u).comp (endpointCross H v) := by
  apply ContinuousLinearMap.ext
  intro x
  ext j
  rw [ContinuousLinearMap.comp_apply]
  rcases j with i|k
  · rw [endpointCross_at_slow H (add_nonneg hu hv),endpointCross_at_slow H hu,
      endpointCross_at_slow H hv,slowDrift_add]
    ring
  · rw [endpointCross_at_fast H (add_nonneg hu hv),endpointCross_at_fast H hu,
      endpointCross_at_slow H hv,endpointCross_at_fast H hv,shiftedMix_add,fastDrift_add]
    ring

def timeCross (H : PositiveHurst) (r t : ℝ) : LatentCoeff →L[ℝ] LatentCoeff :=
  (stateFrame H r).toContinuousLinearMap.adjoint.comp (stateFrame H t).toContinuousLinearMap

theorem timeCross_matrix (H : PositiveHurst) (r t : ℝ) (i j : LatentCoordinate) :
    ⟪latentUnit i,timeCross H r t (latentUnit j)⟫_ℝ =
      ⟪latentVector H r i,latentVector H t j⟫_ℝ := by
  unfold timeCross latentUnit
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right]
  simp

theorem latentCov_timeHomogeneous (H : PositiveHurst) {r t : ℝ} (h : r ≤ t)
    (i j : LatentCoordinate) :
    ⟪latentVector H r i,latentVector H t j⟫_ℝ = crossEntry H (t-r) i j := by
  rcases i with i|⟨i,n⟩ <;> rcases j with j|⟨j,m⟩
  · simp [latentVector,crossEntry,aggregateU_cov H i j h,aggregateU_cov H i j (sub_nonneg.mpr h)]
  · exact (aggregateU_fast_zero_later H i j m h).trans
      (aggregateU_fast_zero_later H i j m (sub_nonneg.mpr h)).symm
  · simp [latentVector,crossEntry,aggregateFast_U_cov H i j n h,
      aggregateFast_U_cov H i j n (sub_nonneg.mpr h)]
  · simp [latentVector,crossEntry,aggregateFast_cov]

theorem timeCross_eq (H : PositiveHurst) {r t : ℝ} (h : r ≤ t) :
    timeCross H r t = endpointCross H (t-r) := by
  have hAdj (i : LatentCoordinate) :
      (timeCross H r t).adjoint (latentUnit i) = (endpointCross H (t-r)).adjoint (latentUnit i) := by
    ext j
    rw [endpointCross_adjoint_coord,← inner_latentUnit_right j,ContinuousLinearMap.adjoint_inner_left,
      timeCross_matrix]
    exact latentCov_timeHomogeneous H h i j
  apply ContinuousLinearMap.ext
  intro x
  ext i
  rw [← inner_latentUnit i ((timeCross H r t) x),
    ← inner_latentUnit i ((endpointCross H (t-r)) x),
    ← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.adjoint_inner_left,hAdj]

def markovCoordinateInnovation (H : PositiveHurst) (t u : ℝ)
    (j : LatentCoordinate) : WhiteChannels :=
  latentVector H (t+u) j - stateFrame H t (endpointCross H u (latentUnit j))

theorem true_future_innovation_orthogonal_past (H : PositiveHurst) {r t u : ℝ}
    (hrt : r ≤ t) (hu : 0 ≤ u) (i j : LatentCoordinate) :
    ⟪latentVector H r i,markovCoordinateInnovation H t u j⟫_ℝ = 0 := by
  have hrtu : r ≤ t+u := le_trans hrt (le_add_of_nonneg_right hu)
  have he : t+u-r = (t-r)+u := by ring
  have hprod : timeCross H r (t+u) = (timeCross H r t).comp (endpointCross H u) := by
    rw [timeCross_eq H hrtu,timeCross_eq H hrt,he,endpointCross_semigroup H (sub_nonneg.mpr hrt) hu]
  have hF (x : LatentCoeff) :
      ⟪latentVector H r i,stateFrame H t x⟫_ℝ =
        ⟪latentUnit i,timeCross H r t x⟫_ℝ := by
    rw [timeCross,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right]
    simp [latentUnit]
  rw [markovCoordinateInnovation,inner_sub_right,← timeCross_matrix H r (t+u) i j,
    hF,hprod,ContinuousLinearMap.comp_apply,sub_self]

#print axioms endpointCross_semigroup
#print axioms timeCross_eq
#print axioms true_future_innovation_orthogonal_past

end PositiveHurstFBM
