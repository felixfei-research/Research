import ScottCurryLinearIsometry

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {d:ℕ}{H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
local notation "F" => Lp H 2 (volume:Measure (Space d))
local notation "∞s" => ((⊤:ℕ∞):WithTop ℕ∞)
set_option maxHeartbeats 2300000

theorem compact_dir_smooth_infty (f:Space (d+3)→H)(hf:ContDiff ℝ ∞s f)(v:Space (d+3)):
    ContDiff ℝ ∞s (dirDeriv f v):=
  (hf.fderiv_right (by simp : ∞s+1≤∞s)).clm_apply contDiff_const

def compactTagDerivativeLinear (e:Fin (d+3)≃Fin d⊕Fin 3)(f:Space (d+3)→H)
    (hc:ContDiff ℝ ∞s f)(hs:HasCompactSupport f)(x:Space 3):Space 3→ₗ[ℝ] F where
  toFun z:=compactSpectatorLp e (dirDeriv f (tagInjection e z))
    ((contDiff_infty.mp (compact_dir_smooth_infty f hc _)) 2) (smooth_dirDeriv_support f hs _) x
  map_add' z w:=by
    let g:=fun h:Space 3=>spectatorSlice e (dirDeriv f (tagInjection e h)) x
    have hm(h:Space 3):MemLp (g h) 2 volume:=
      (spectator_slice_smooth e _ ((contDiff_infty.mp (compact_dir_smooth_infty f hc _)) 2) x).continuous.memLp_of_hasCompactSupport
        (spectator_slice_support e _ (smooth_dirDeriv_support f hs _) x)
    change (hm (z+w)).toLp _=(hm z).toLp _+(hm w).toLp _
    apply Lp.ext
    filter_upwards [(hm (z+w)).coeFn_toLp,(hm z).coeFn_toLp,(hm w).coeFn_toLp,
      Lp.coeFn_add ((hm z).toLp _) ((hm w).toLp _)] with y h1 h2 h3 h4
    rw [h1,h4,Pi.add_apply,h2,h3]
    change fderiv ℝ f (sliceEmbed e y x) (tagInjection e (z+w))=_
    rw [map_add,map_add]
    rfl
  map_smul' c z:=by
    let g:=fun h:Space 3=>spectatorSlice e (dirDeriv f (tagInjection e h)) x
    have hm(h:Space 3):MemLp (g h) 2 volume:=
      (spectator_slice_smooth e _ ((contDiff_infty.mp (compact_dir_smooth_infty f hc _)) 2) x).continuous.memLp_of_hasCompactSupport
        (spectator_slice_support e _ (smooth_dirDeriv_support f hs _) x)
    change (hm (c • z)).toLp _=c • (hm z).toLp _
    apply Lp.ext
    filter_upwards [(hm (c • z)).coeFn_toLp,(hm z).coeFn_toLp,Lp.coeFn_smul c ((hm z).toLp _)] with y h1 h2 h3
    rw [h1,h3,Pi.smul_apply,h2]
    change fderiv ℝ f (sliceEmbed e y x) (tagInjection e (c • z))=_
    rw [map_smul,map_smul]
    rfl

def compactTagDerivative (e:Fin (d+3)≃Fin d⊕Fin 3)(f:Space (d+3)→H)
    (hc:ContDiff ℝ ∞s f)(hs:HasCompactSupport f)(x:Space 3):Space 3→L[ℝ] F:=
  (compactTagDerivativeLinear e f hc hs x).toContinuousLinearMap

/-- Actual Fréchet derivative of a smooth compact spectator-Hilbert
field. The difference-quotient squared error has a single integrable
bound over the spectator variables, obtained from the compactly
supported full derivative and global derivative bound. -/
theorem compact_spectator_hasFDerivAt (e:Fin (d+3)≃Fin d⊕Fin 3)(f:Space (d+3)→H)
    (hc:ContDiff ℝ ∞s f)(hs:HasCompactSupport f)(x:Space 3):
    HasFDerivAt (compactSpectatorLp e f ((contDiff_infty.mp hc) 2) hs) (compactTagDerivative e f hc hs x) x:=by
  let g:=fun z=>spectatorSlice e f z
  let A:=tagInjection e
  let w:=compactSpectatorLp e f ((contDiff_infty.mp hc) 2) hs
  let D:=compactTagDerivative e f hc hs x
  let h:=fun v=>spectatorSlice e (dirDeriv f (A v)) x
  have hgm(z:Space 3):MemLp (g z) 2 volume:=
    (spectator_slice_smooth e f ((contDiff_infty.mp hc) 2) z).continuous.memLp_of_hasCompactSupport (spectator_slice_support e f hs z)
  have hhm(v:Space 3):MemLp (h v) 2 volume:=
    (spectator_slice_smooth e _ ((contDiff_infty.mp (compact_dir_smooth_infty f hc _)) 2) x).continuous.memLp_of_hasCompactSupport
      (spectator_slice_support e _ (smooth_dirDeriv_support f hs _) x)
  let err:=fun z y=>g z y-g x y-h (z-x) y
  let Q:=fun z y=>‖z-x‖⁻¹*‖err z y‖
  have he(z:Space 3):‖w z-w x-D (z-x)‖^2=∫ y,‖err z y‖^2:=by
    change ‖(hgm z).toLp _-(hgm x).toLp _-(hhm (z-x)).toLp _‖^2=_
    rw [←MemLp.toLp_sub,←MemLp.toLp_sub,l2_norm_sq_physical]
    rfl
  obtain ⟨C,hC⟩:=((contDiff_infty.mp hc 2).continuous_fderiv (by norm_num)).bounded_above_of_compact_support (hs.fderiv ℝ)
  have hC0:0≤C:=(norm_nonneg _).trans (hC 0)
  obtain ⟨R₁,hR₁⟩:∃ R,tsupport f⊆closedBall 0 R:=hs.isBounded.subset_closedBall 0
  obtain ⟨R₂,hR₂⟩:∃ R,tsupport (fderiv ℝ f)⊆closedBall 0 R:=(hs.fderiv ℝ).isBounded.subset_closedBall 0
  let R:=max R₁ R₂
  have hz (z:Space 3)(y:Space d)(hy:y∉closedBall (0:Space d) R):g z y=0:=by
    by_contra hn
    have hh:‖sliceEmbed e y z‖≤R₁:=by simpa [mem_closedBall,dist_zero_right] using hR₁ (subset_tsupport _ hn)
    apply hy
    rw [mem_closedBall,dist_zero_right]
    exact (spectator_embed_norm e y z).trans (hh.trans (le_max_left _ _))
  have hd0(y:Space d)(hy:y∉closedBall (0:Space d) R):fderiv ℝ f (sliceEmbed e y x)=0:=by
    by_contra hn
    have hh:‖sliceEmbed e y x‖≤R₂:=by simpa [mem_closedBall,dist_zero_right] using hR₂ (subset_tsupport _ hn)
    apply hy
    rw [mem_closedBall,dist_zero_right]
    exact (spectator_embed_norm e y x).trans (hh.trans (le_max_right _ _))
  let bnd:Space d→ℝ:=(closedBall (0:Space d) R).indicator (fun _=>(2*C*‖A‖)^2)
  have hbnd:Integrable bnd:=(integrable_indicator_iff measurableSet_closedBall).mpr
    (integrableOn_const (C:=(2*C*‖A‖)^2) (isCompact_closedBall (0:Space d) R).measure_ne_top)
  have hDiff (z:Space 3)(y:Space d):‖g z y-g x y‖≤C*‖A‖*‖z-x‖:=by
    have h0:‖f (sliceEmbed e y z)-f (sliceEmbed e y x)‖≤C*‖sliceEmbed e y z-sliceEmbed e y x‖:=
      (convex_univ:Convex ℝ (univ:Set (Space (d+3)))).norm_image_sub_le_of_norm_fderiv_le
        (fun q _=>(hc.differentiable (by simp) q)) (fun q _=>hC q) (mem_univ _) (mem_univ _)
    have he':sliceEmbed e y z-sliceEmbed e y x=A (z-x):=by
      rw [slice_embed_affine e y z,slice_embed_affine e y x,add_sub_add_right_eq_sub,map_sub]
    rw [he'] at h0
    exact h0.trans (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left (A.le_opNorm _) hC0)
  have hLin (z:Space 3)(y:Space d):‖h (z-x) y‖≤C*‖A‖*‖z-x‖:=by
    change ‖fderiv ℝ f (sliceEmbed e y x) (A (z-x))‖≤_
    calc
      _≤‖fderiv ℝ f (sliceEmbed e y x)‖*‖A (z-x)‖:=(fderiv ℝ f (sliceEmbed e y x)).le_opNorm _
      _≤C*(‖A‖*‖z-x‖):=mul_le_mul (hC _) (A.le_opNorm _) (norm_nonneg _) hC0
      _=_:=by ring
  have hQbound(z:Space 3)(y:Space d):‖Q z y^2‖≤bnd y:=by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hy:y∈closedBall (0:Space d) R
    · rw [show bnd y=(2*C*‖A‖)^2 from indicator_of_mem hy _]
      have hE:‖err z y‖≤2*C*‖A‖*‖z-x‖:=
        (norm_sub_le _ _).trans (by linarith [hDiff z y,hLin z y])
      have hQ0:0≤Q z y:=by dsimp [Q];positivity
      have hQ1:Q z y≤2*C*‖A‖:=by
        by_cases hzx:‖z-x‖=0
        · simp [Q,hzx];positivity
        · have h:=mul_le_mul_of_nonneg_left hE (inv_nonneg.mpr (norm_nonneg (z-x)))
          change Q z y≤_ at h
          rwa [mul_comm (2*C*‖A‖) ‖z-x‖,←mul_assoc,inv_mul_cancel₀ hzx,one_mul] at h
      nlinarith
    · rw [show bnd y=0 from indicator_of_notMem hy _]
      have hh:h (z-x) y=0:=by
        change fderiv ℝ f (sliceEmbed e y x) (A (z-x))=0
        rw [hd0 y hy]
        rfl
      simp [Q,err,hz z y hy,hz x y hy,hh]
  have hMeas(z:Space 3):AEStronglyMeasurable (fun y=>Q z y^2) (volume:Measure (Space d)):=by
    exact (((((hgm z).sub (hgm x)).sub (hhm (z-x))).1.norm).const_mul ‖z-x‖⁻¹).pow 2
  have hPoint(y:Space d):Tendsto (fun z=>Q z y^2) (𝓝 x) (𝓝 (0:ℝ)):=by
    have h0:HasFDerivAt (fun z=>g z y) ((fderiv ℝ f (sliceEmbed e y x)).comp A) x:=by
      have he':(fun z=>g z y)=f ∘ (fun z=>A z+sliceEmbed e y 0):=by funext z;exact congrArg f (slice_embed_affine e y z)
      rw [he',show sliceEmbed e y x=A x+sliceEmbed e y 0 from slice_embed_affine e y x]
      exact ((hc.differentiable (by simp) _).hasFDerivAt).comp x (A.hasFDerivAt.add_const _)
    have hq:=hasFDerivAt_iff_tendsto.mp h0
    change Tendsto (Q · y) (𝓝 x) (𝓝 0) at hq
    simpa using hq.pow 2
  have hD:=tendsto_integral_filter_of_dominated_convergence (f:=fun _:Space d=>(0:ℝ)) bnd
    (Eventually.of_forall hMeas) (Eventually.of_forall (fun z=>ae_of_all _ (hQbound z))) hbnd (ae_of_all _ hPoint)
  simp only [integral_zero] at hD
  have hSq:Tendsto (fun z=>(‖z-x‖⁻¹*‖w z-w x-D (z-x)‖)^2) (𝓝 x) (𝓝 0):=by
    apply hD.congr
    intro z
    simp only [Q,mul_pow,integral_const_mul,he]
  have hh:Tendsto (fun z=>Real.sqrt ((‖z-x‖⁻¹*‖w z-w x-D (z-x)‖)^2)) (𝓝 x) (𝓝 (0:ℝ)):=by
    have h0:Tendsto Real.sqrt (𝓝 (0:ℝ)) (𝓝 (Real.sqrt 0)):=Real.continuous_sqrt.continuousAt.tendsto
    simpa only [Real.sqrt_zero] using h0.comp hSq
  exact hasFDerivAt_iff_tendsto.mpr (by simpa only [Real.sqrt_sq (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))] using hh)

end
end ScottKinetic
#print axioms ScottKinetic.compact_spectator_hasFDerivAt
