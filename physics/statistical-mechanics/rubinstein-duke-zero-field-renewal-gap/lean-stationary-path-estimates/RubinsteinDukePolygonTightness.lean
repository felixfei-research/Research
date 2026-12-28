import RubinsteinDukePolygonModulus
open Filter
open scoped Topology
namespace RubinsteinDuke

noncomputable def rdPolygonMeshAttemptCount (n:ℕ)(d δ:ℝ):ℕ:=
    Nat.ceil (rdAttemptTotalRate n d*(rdLength n)^3*δ)

noncomputable def rdPolygonMeshBlockCount (T δ:ℝ):ℕ:=Nat.ceil (T/δ)

noncomputable def rdPolygonMeshDeviation (n:ℕ)(d T δ η:ℝ)(S:Finset (Fin (n+1))):ℝ:=
    rdAttemptWordExpectation n d (rdPolygonMeshBlockCount T δ*rdPolygonMeshAttemptCount n d δ)
      (fun as=>if rdNativePolygonModulusBad d η (rdPolygonMeshAttemptCount n d δ) (rdPolygonMeshBlockCount T δ) S as then 1 else 0)

theorem rd_polygon_mesh_covers_cubic_horizon (n:ℕ)(d T δ:ℝ)(hd:0≤d)(hT:0≤T)(hδ:0<δ):
    rdAttemptTotalRate n d*(rdLength n)^3*T≤
      (rdPolygonMeshBlockCount T δ:ℝ)*(rdPolygonMeshAttemptCount n d δ:ℝ) ∧
    rdAttemptTotalRate n d*(rdLength n)^3*δ≤(rdPolygonMeshAttemptCount n d δ:ℝ):=by
  let A:=rdAttemptTotalRate n d*(rdLength n)^3
  have hA:0<A:=mul_pos (rdAttemptTotalRate_pos n d hd) (pow_pos (rd_length_pos n) _)
  have hM:A*δ≤(rdPolygonMeshAttemptCount n d δ:ℝ):=Nat.le_ceil _
  have hR:T/δ≤(rdPolygonMeshBlockCount T δ:ℝ):=Nat.le_ceil _
  refine ⟨?_,hM⟩
  change A*T≤_
  calc
    _=(T/δ)*(A*δ):=by field_simp [hδ.ne']
    _≤(rdPolygonMeshBlockCount T δ:ℝ)*(rdPolygonMeshAttemptCount n d δ:ℝ):=
      mul_le_mul hR hM (by positivity) (Nat.cast_nonneg _)

/-- Actual rounded mesh: step size at least δ in normalized physical
attempt time, full horizon covered, and path-modulus probability
at most O(δ) uniformly over all initial occupations. -/
theorem rd_polygon_mesh_deviation_bound (n:ℕ)(hn:1≤n)(d T δ η:ℝ)
    (hd:0≤d)(hT:0≤T)(hδ:0<δ)(hη:0<η)
    (hAδ:1≤rdAttemptTotalRate n d*(rdLength n)^3*δ)
    (S:Finset (Fin (n+1))):
    rdPolygonMeshDeviation n d T δ η S≤256*(1+2*(2*d+1))^2*(T+δ)*δ/η^4:=by
  let A:=rdAttemptTotalRate n d*(rdLength n)^3
  let m:=rdPolygonMeshAttemptCount n d δ
  let r:=rdPolygonMeshBlockCount T δ
  let C:=1+2*(2*d+1)
  have hA:0<A:=mul_pos (rdAttemptTotalRate_pos n d hd) (pow_pos (rd_length_pos n) _)
  have hm:0<m:=Nat.ceil_pos.mpr (mul_pos hA hδ)
  have hm2:(m:ℝ)≤A*(2*δ):=by
    have H: (m:ℝ)<A*δ+1:=Nat.ceil_lt_add_one (mul_nonneg hA.le hδ.le)
    change 1≤A*δ at hAδ
    linarith
  have hr:(r:ℝ)≤T/δ+1:=(Nat.ceil_lt_add_one (div_nonneg hT hδ.le)).le
  have H:=rd_native_cubic_polygon_modulus_bound n hn d (2*δ) η hd (by positivity) hη m r hm hm2 S
  change rdPolygonMeshDeviation n d T δ η S≤_
  change rdPolygonMeshDeviation n d T δ η S≤(r:ℝ)*(64*C^2*(2*δ)^2/η^4) at H
  refine H.trans ?_
  calc
    _≤(T/δ+1)*(64*C^2*(2*δ)^2/η^4):=
      mul_le_mul_of_nonneg_right hr (by positivity)
    _=256*C^2*(T+δ)*δ/η^4:=by field_simp [hδ.ne',hη.ne'];ring
    _=_:=rfl

/-- Uniform over initial states, the actual deterministic-clock
polygonal current has vanishing short-time modulus tails. This is a
direct finite-word probability modulus estimate, not an invocation
of a path-space tightness theorem or a Gaussian limit. -/
theorem rd_polygon_mesh_modulus_tightness (d T η ζ:ℝ)(hd:0≤d)(hT:0≤T)(hη:0<η)(hζ:0<ζ):
    ∃ δ:ℝ,0<δ ∧ ∀ᶠ n:ℕ in atTop,
      ∀ S:Finset (Fin (n+1)),rdPolygonMeshDeviation n d T δ η S<ζ:=by
  let C:=1+2*(2*d+1)
  have hC:0<C:=by unfold C;positivity
  let δ:=min 1 (ζ*η^4/(512*C^2*(T+1)))
  have hδ:0<δ:=lt_min (by norm_num) (by positivity)
  have hδ1:δ≤1:=min_le_left _ _
  have hδB:δ≤ζ*η^4/(512*C^2*(T+1)):=min_le_right _ _
  have hB:256*C^2*(T+δ)*δ/η^4≤ζ/2:=by
    have H1:=mul_le_mul_of_nonneg_right (show T+δ≤T+1 by linarith) hδ.le
    have H2:=mul_le_mul_of_nonneg_left hδB (show 0≤T+1 by positivity)
    have H3:(T+δ)*δ≤ζ*η^4/(512*C^2):=H1.trans (by
      convert H2 using 1 <;> field_simp [hC.ne',show T+1≠0 by positivity] <;> ring)
    have H4:=mul_le_mul_of_nonneg_left H3 (show 0≤256*C^2 by positivity)
    apply (div_le_iff₀ (pow_pos hη _)).mpr
    calc
      _=256*C^2*((T+δ)*δ):=by ring
      _≤256*C^2*(ζ*η^4/(512*C^2)):=H4
      _=ζ/2*η^4:=by field_simp [hC.ne'];ring
  refine ⟨δ,hδ,?_⟩
  have hL:Tendsto (fun n:ℕ=>rdLength n) atTop atTop:=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hEvent:=Filter.Tendsto.eventually_ge_atTop hL (1/δ)
  filter_upwards [hEvent,eventually_ge_atTop (1:ℕ)] with n hLn hn S
  have hN:1≤rdLength n:=by unfold rdLength;linarith [show 0≤(n:ℝ) by positivity]
  have hRate:1≤rdAttemptTotalRate n d:=by unfold rdAttemptTotalRate;linarith [show 0≤(n:ℝ) by positivity]
  have hNδ:1≤rdLength n*δ:=(div_le_iff₀ hδ).mp hLn
  have hN3:rdLength n≤(rdLength n)^3:=by
    have H:=one_le_pow₀ hN (n:=2)
    nlinarith only [mul_le_mul_of_nonneg_left H (rd_length_pos n).le]
  have H2:=mul_le_mul_of_nonneg_right hRate (pow_nonneg (rd_length_pos n).le 3)
  have H3:rdLength n≤rdAttemptTotalRate n d*(rdLength n)^3:=hN3.trans (by simpa using H2)
  have hAδ:1≤rdAttemptTotalRate n d*(rdLength n)^3*δ:=hNδ.trans (mul_le_mul_of_nonneg_right H3 hδ.le)
  have H:=rd_polygon_mesh_deviation_bound n hn d T δ η hd hT hδ hη hAδ S
  exact H.trans_lt (hB.trans_lt (by linarith))

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_polygon_mesh_covers_cubic_horizon
#print axioms RubinsteinDuke.rd_polygon_mesh_deviation_bound
#print axioms RubinsteinDuke.rd_polygon_mesh_modulus_tightness
