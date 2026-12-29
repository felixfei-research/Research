import ASEPActualPalmMarkedMeshJumpCrossing
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 6000000

theorem actualPalmMeshCrossingEventuallyInjOn (T:NNReal) (N:ℕ) (hN:T≤N) (S:Finset NNReal)
    (hS:∀t∈S,0<t∧t≤T):
    ∀ᶠm:ℕ in atTop,Set.InjOn (actualPalmMeshCrossingIndex T N (m+1)) (↑S:Set NNReal):=by
  have hZ:Tendsto (fun m:ℕ=>1/((m:ℝ)+1)) atTop (𝓝 0):=by
    simpa [one_div] using tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hPair:∀x∈S,∀y∈S,∀ᶠm:ℕ in atTop,actualPalmMeshCrossingIndex T N (m+1) x=actualPalmMeshCrossingIndex T N (m+1) y→x=y:=by
    intro x hx y hy
    by_cases he:x=y
    · simp [he]
    · have hne:(x:ℝ)≠(y:ℝ):=fun h=>he (NNReal.eq h)
      have hpos:0 < |(x:ℝ)-(y:ℝ)|:=abs_pos.mpr (sub_ne_zero.mpr hne)
      filter_upwards [hZ.eventually (eventually_lt_nhds hpos)] with m hm
      intro h
      have hx':=actualPalmMeshCrossingIndexBounds T N (m+1) hN (by omega) x (hS x hx).1 (hS x hx).2
      have hy':=actualPalmMeshCrossingIndexBounds T N (m+1) hN (by omega) y (hS y hy).1 (hS y hy).2
      dsimp only at hx' hy'
      rw [h] at hx'
      let q:=actualPalmMarkedClippedMeshTime T (m+1)
      let i:=actualPalmMeshCrossingIndex T N (m+1) y
      have h1:(q i:ℝ)<(x:ℝ):=by exact_mod_cast hx'.2.1
      have h2:(x:ℝ)≤(q (i+1):ℝ):=by exact_mod_cast hx'.2.2.1
      have h3:(q i:ℝ)<(y:ℝ):=by exact_mod_cast hy'.2.1
      have h4:(y:ℝ)≤(q (i+1):ℝ):=by exact_mod_cast hy'.2.2.1
      have h5:(q (i+1):ℝ)-(q i:ℝ)≤1/((m:ℝ)+1):=by exact_mod_cast hy'.2.2.2
      have h6:|(x:ℝ)-(y:ℝ)|≤1/((m:ℝ)+1):=abs_le.mpr ⟨by linarith,by linarith⟩
      exact False.elim (not_lt_of_ge h6 hm)
  have hAll:∀ᶠm:ℕ in atTop,∀x∈S,∀y∈S,actualPalmMeshCrossingIndex T N (m+1) x=actualPalmMeshCrossingIndex T N (m+1) y→x=y:=by
    rw [Finset.eventually_all]
    intro x hx
    rw [Finset.eventually_all]
    exact fun y hy=>hPair x hx y hy
  exact hAll.mono fun m hm x hx y hy=>hm x hx y hy
#print axioms actualPalmMeshCrossingEventuallyInjOn
end
end ASEPTwoPin
