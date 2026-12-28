import RubinsteinDukeNativeGridLimit
open Finset Filter
open scoped Topology
namespace RubinsteinDuke

/-- The actual normalized increments between successive rounded
deterministic-grid endpoints, with the native occupation propagated. -/
noncomputable def rdNativeGridIncrementList {n:ℕ}(d:ℝ)(m:ℕ)(S:Finset (Fin (n+1)))
    (as:List (RDAttempt n)):ℕ→List ℝ
 | 0=>[]
 | r+1=>rdWeightedWordTotal d S (as.take m)/rdLength n::
      rdNativeGridIncrementList d m (rdNativeOccupationEnd S (as.take m)) (as.drop m) r

theorem rd_native_grid_increment_length {n:ℕ}(d:ℝ)(m r:ℕ)(S:Finset (Fin (n+1)))(as:List (RDAttempt n)):
    (rdNativeGridIncrementList d m S as r).length=r:=by
  induction r generalizing S as with
  | zero=>rfl
  | succ r ih=>simp [rdNativeGridIncrementList,ih]

noncomputable def rdRealIncrementExtrema:List ℝ→ℝ×ℝ
 | []=>(0,0)
 | x::xs=>let z:=rdRealIncrementExtrema xs;(min 0 (x+z.1),max 0 (x+z.2))

theorem rd_native_grid_increment_extrema_exact {n:ℕ}(d:ℝ)(m r:ℕ)(S:Finset (Fin (n+1)))(as:List (RDAttempt n)):
    (rdNativeGridExtrema d m S as r).1/rdLength n=
      (rdRealIncrementExtrema (rdNativeGridIncrementList d m S as r)).1 ∧
    (rdNativeGridExtrema d m S as r).2/rdLength n=
      (rdRealIncrementExtrema (rdNativeGridIncrementList d m S as r)).2:=by
  have hL:=rd_length_pos n
  induction r generalizing S as with
  | zero=>simp [rdNativeGridExtrema,rdNativeGridIncrementList,rdRealIncrementExtrema]
  | succ r ih=>
    have H:=ih (rdNativeOccupationEnd S (as.take m)) (as.drop m)
    simp only [rdNativeGridExtrema,rdNativeGridIncrementList,rdRealIncrementExtrema]
    have hmin (a b:ℝ):min a b/rdLength n=min (a/rdLength n) (b/rdLength n):=by
      rcases le_total a b with h|h
      · rw [min_eq_left h,min_eq_left (div_le_div_of_nonneg_right h hL.le)]
      · rw [min_eq_right h,min_eq_right (div_le_div_of_nonneg_right h hL.le)]
    have hmax (a b:ℝ):max a b/rdLength n=max (a/rdLength n) (b/rdLength n):=by
      rcases le_total a b with h|h
      · rw [max_eq_right h,max_eq_right (div_le_div_of_nonneg_right h hL.le)]
      · rw [max_eq_left h,max_eq_left (div_le_div_of_nonneg_right h hL.le)]
    rw [hmin,hmax,zero_div,add_div,add_div,H.1,H.2]
    simp

noncomputable def rdRealIncrementSpan (xs:List ℝ):ℝ:=
    (rdRealIncrementExtrema xs).2-(rdRealIncrementExtrema xs).1

theorem rd_native_grid_increment_span_exact {n:ℕ}(d:ℝ)(m r:ℕ)(S:Finset (Fin (n+1)))(as:List (RDAttempt n)):
    rdNativeGridSpan d m r S as/rdLength n=
      rdRealIncrementSpan (rdNativeGridIncrementList d m S as r):=by
  have H:=rd_native_grid_increment_extrema_exact d m r S as
  unfold rdNativeGridSpan rdRealIncrementSpan
  rw [sub_div,H.1,H.2]

theorem rd_native_grid_range_test_exact {n:ℕ}(d:ℝ)(hd:0<d)(m r:ℕ)(S:Finset (Fin (n+1)))
    (as:List (RDAttempt n)):
    rdNativeGridRangeFraction d m r S (occDensity d*rdLength n) as=
      max 0 (occDensity d-rdRealIncrementSpan (rdNativeGridIncrementList d m S as r))/occDensity d:=by
  let L:=rdLength n
  have hL:0<L:=rd_length_pos n
  have hρ:0<occDensity d:=by unfold occDensity;positivity
  rw [←rd_native_grid_increment_span_exact d m r S as]
  unfold rdNativeGridRangeFraction
  change max 0 (occDensity d*L-rdNativeGridSpan d m r S as)/(occDensity d*L)=
    max 0 (occDensity d-rdNativeGridSpan d m r S as/L)/occDensity d
  by_cases h:0≤occDensity d*L-rdNativeGridSpan d m r S as
  · have h':0≤occDensity d-rdNativeGridSpan d m r S as/L:=by
      apply sub_nonneg.mpr
      rw [div_le_iff₀ hL]
      linarith
    rw [max_eq_right h,max_eq_right h']
    field_simp [hL.ne',hρ.ne']
  · have h':occDensity d-rdNativeGridSpan d m r S as/L≤0:=by
      apply sub_nonpos.mpr
      rw [le_div_iff₀ hL]
      linarith [lt_of_not_ge h]
    rw [max_eq_left (le_of_not_ge h),max_eq_left h',zero_div,zero_div]

theorem rd_native_grid_threshold_test_exact {n:ℕ}(d κ:ℝ)(m r:ℕ)(S:Finset (Fin (n+1)))
    (as:List (RDAttempt n)):
    rdNativeGridThreshold d m r S (κ*rdLength n) as=
      if rdRealIncrementSpan (rdNativeGridIncrementList d m S as r)≤κ then 1 else 0:=by
  have hL:=rd_length_pos n
  unfold rdNativeGridThreshold
  simp only [←rd_native_grid_increment_span_exact d m r S as,div_le_iff₀ hL]

noncomputable def rdIncrementFourierTest:List ℝ→List ℝ→ℂ
 | θ::θs,x::xs=>Complex.exp ((θ*x:ℝ)*Complex.I)*rdIncrementFourierTest θs xs
 | _,_=>1

theorem rd_native_grid_fourier_test_exact (n:ℕ)(d τ:ℝ)(S:Finset (Fin (n+1)))(as:List (RDAttempt n))
    (θs:List ℝ):
    rdIncrementFourierTest θs (rdNativeGridIncrementList d (rdCubicClockAttemptCount n d τ) S as θs.length)=
      rdCubicJointWordCharacteristic n d S as (θs.map (fun θ=>(θ,τ))):=by
  induction θs generalizing S as with
  | nil=>rfl
  | cons θ θs ih=>
    simp only [List.length_cons,rdNativeGridIncrementList,rdIncrementFourierTest,List.map_cons,rdCubicJointWordCharacteristic]
    rw [ih]
    rfl

theorem rd_equal_grid_joint_count (n:ℕ)(d τ:ℝ)(θs:List ℝ):
    rdCubicJointWordCount n d (θs.map (fun θ=>(θ,τ)))=
      θs.length*rdCubicClockAttemptCount n d τ:=by
  induction θs with
  | nil=>simp [rdCubicJointWordCount]
  | cons θ θs ih=>
    simp only [List.map_cons,List.length_cons,rdCubicJointWordCount,ih,Nat.succ_mul]
    omega

/-- Actual finite grid Fourier test convergence, at all frequencies.
The grid positive-part span and event tests above are deterministic
functions of exactly these increments. -/
theorem rd_actual_grid_fourier_test_gaussian_limit (d T:ℝ)(hd:0≤d)(hT:0≤T)(θs:List ℝ)
    (hr:0<θs.length):
    Tendsto (fun n:ℕ=>rdComplexStationaryWordExpectation n d
      (θs.length*rdCubicClockAttemptCount n d (T/(θs.length:ℝ)))
        (fun S as=>rdIncrementFourierTest θs
          (rdNativeGridIncrementList d (rdCubicClockAttemptCount n d (T/(θs.length:ℝ))) S as θs.length)))
      atTop (𝓝 (rdGaussianJointIncrementFactor d (θs.map (fun θ=>(θ,T/(θs.length:ℝ)))))):=by
  let τ:=T/(θs.length:ℝ)
  have hτ:0≤τ:=div_nonneg hT (Nat.cast_nonneg _)
  have H:=rd_actual_cubic_joint_gaussian_characteristic_limit d hd (θs.map (fun θ=>(θ,τ)))
    (fun p hp=>by obtain ⟨θ,_,rfl⟩:=List.mem_map.mp hp;exact hτ)
  apply H.congr
  intro n
  unfold rdCubicJointCharacteristic
  rw [rd_equal_grid_joint_count]
  congr 1
  funext S as
  exact (rd_native_grid_fourier_test_exact n d τ S as θs).symm

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_native_grid_increment_extrema_exact
#print axioms RubinsteinDuke.rd_native_grid_range_test_exact
#print axioms RubinsteinDuke.rd_native_grid_threshold_test_exact
#print axioms RubinsteinDuke.rd_actual_grid_fourier_test_gaussian_limit
