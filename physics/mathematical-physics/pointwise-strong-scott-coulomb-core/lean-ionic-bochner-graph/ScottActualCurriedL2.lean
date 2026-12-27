import ScottActualShiftedIonicFiber

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {d:ℕ}{H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
local notation "L" => Lp H 2 (volume:Measure (Space (d+3)))
local notation "P" => Lp H 2 (Measure.prod (volume:Measure (Space d)) (volume:Measure (Space 3)))
local notation "F" => Lp H 2 (volume:Measure (Space d))
local notation "A" => actualFreeKinetic (H:=H) (d:=d+3)
set_option maxHeartbeats 1800000

/-- Canonical actual spectator L² fibre of a product L² representative;
the zero branch is only used on an exceptional null set. -/
def productFiberLp (u:P)(x:Space 3):F:=by
  classical
  exact if h:MemLp (fun y=>u (y,x)) 2 volume then h.toLp _ else 0

theorem product_fiber_eq_toLp (u:P)(x:Space 3)(h:MemLp (fun y=>u (y,x)) 2 volume):
    productFiberLp u x=h.toLp _:=by
  unfold productFiberLp
  rw [dif_pos h]

theorem product_fiber_norm_sq (u:P):
    ∀ᵐ x ∂(volume:Measure (Space 3)),‖productFiberLp u x‖^2=∫ y,‖u (y,x)‖^2:=by
  filter_upwards [actual_product_memLp_slice u] with x hx
  rw [product_fiber_eq_toLp u x hx,l2_norm_sq_physical]

def compactSpectatorLp (e:Fin (d+3)≃Fin d⊕Fin 3)(f:Space (d+3)→H)
    (hc:ContDiff ℝ 2 f)(hs:HasCompactSupport f)(x:Space 3):F:=
  compactSmoothL2 (spectatorSlice e f x) ((spectator_slice_smooth e f hc x).of_le (by norm_num))
    (spectator_slice_support e f hs x)

/-- The actual L²-valued compact spectator slice is continuous in the
tag coordinate. The uniform compact support of all fibres gives the
dominating L¹ bound for squared norm differences. -/
theorem compact_spectator_lp_continuous (e:Fin (d+3)≃Fin d⊕Fin 3)(f:Space (d+3)→H)
    (hc:ContDiff ℝ 2 f)(hs:HasCompactSupport f):
    Continuous (compactSpectatorLp e f hc hs):=by
  apply continuous_iff_continuousAt.mpr
  intro x
  let g:=fun z=>spectatorSlice e f z
  have hm(z:Space 3):MemLp (g z) 2 volume:=
    (spectator_slice_smooth e f hc z).continuous.memLp_of_hasCompactSupport (spectator_slice_support e f hs z)
  let v:=compactSpectatorLp e f hc hs
  have he(z:Space 3):‖v z-v x‖^2=∫ y,‖g z y-g x y‖^2:=by
    change ‖(hm z).toLp _-(hm x).toLp _‖^2=_
    rw [←MemLp.toLp_sub,l2_norm_sq_physical]
    rfl
  obtain ⟨C,hC⟩:=hc.continuous.bounded_above_of_compact_support hs
  have hC0:0≤C:=(norm_nonneg _).trans (hC 0)
  obtain ⟨R,hR⟩:∃ R,tsupport f⊆closedBall 0 R:=hs.isBounded.subset_closedBall 0
  have hz (z:Space 3)(y:Space d)(hy:y∉closedBall (0:Space d) R):g z y=0:=by
    by_contra hne
    have hh:=hR (subset_tsupport _ hne)
    apply hy
    have hh':‖sliceEmbed e y z‖≤R:=by simpa [mem_closedBall,dist_zero_right] using hh
    simpa [mem_closedBall,dist_zero_right] using (spectator_embed_norm e y z).trans hh'
  let bound:Space d→ℝ:=(closedBall (0:Space d) R).indicator (fun _=>(2*C)^2)
  have hb:Integrable bound:= (integrable_indicator_iff measurableSet_closedBall).mpr
    (integrableOn_const (C:=(2*C)^2) (isCompact_closedBall (0:Space d) R).measure_ne_top)
  have hbnd:∀ z y,‖‖g z y-g x y‖^2‖≤bound y:=by
    intro z y
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hy:y∈closedBall (0:Space d) R
    · rw [show bound y=(2*C)^2 from indicator_of_mem hy _]
      have h1:‖g z y‖≤C:=hC (sliceEmbed e y z)
      have h2:‖g x y‖≤C:=hC (sliceEmbed e y x)
      have h:‖g z y-g x y‖≤2*C:=(norm_sub_le _ _).trans (by linarith)
      nlinarith [norm_nonneg (g z y-g x y)]
    · rw [hz z y hy,hz x y hy,show bound y=0 from indicator_of_notMem hy _]
      simp
  have hcont(y:Space d):Continuous (fun z:Space 3=>g z y):=by
    have he:(fun z=>g z y)=f ∘ (fun z=>tagInjection e z+sliceEmbed e y 0):=by
      funext z
      exact congrArg f (slice_embed_affine e y z)
    rw [he]
    exact hc.continuous.comp ((tagInjection e).continuous.add continuous_const)
  have hP:∀ᵐ y ∂(volume:Measure (Space d)),Tendsto (fun z:Space 3=>‖g z y-g x y‖^2) (𝓝 x) (𝓝 (0:ℝ)):=by
    apply ae_of_all
    intro y
    have h: Tendsto (fun z=>g z y) (𝓝 x) (𝓝 (g x y)):=(hcont y).continuousAt.tendsto
    simpa using ((h.sub (tendsto_const_nhds (x:=g x y))).norm.pow 2)
  have hD:=tendsto_integral_filter_of_dominated_convergence (f:=fun _:Space d=>(0:ℝ)) bound
    (Eventually.of_forall (fun z=>((hm z).sub (hm x)).1.norm.pow 2))
    (Eventually.of_forall (fun z=>ae_of_all _ (hbnd z))) hb hP
  simp only [integral_zero] at hD
  have hN:Tendsto (fun z=>‖v z-v x‖^2) (𝓝 x) (𝓝 0):=hD.congr (fun z=>(he z).symm)
  have hN':Tendsto (fun z=>Real.sqrt (‖v z-v x‖^2)) (𝓝 x) (𝓝 (0:ℝ)):=by
    have h: Tendsto Real.sqrt (𝓝 (0:ℝ)) (𝓝 (Real.sqrt 0)):=Real.continuous_sqrt.continuousAt.tendsto
    simpa only [Real.sqrt_zero] using h.comp hN
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [Real.sqrt_sq (norm_nonneg _)] using hN')

end
end ScottKinetic
#print axioms ScottKinetic.product_fiber_norm_sq
#print axioms ScottKinetic.compact_spectator_lp_continuous
