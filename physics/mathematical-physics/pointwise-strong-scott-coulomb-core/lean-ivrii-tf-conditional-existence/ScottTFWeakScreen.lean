import ScottTFProbeKineticAndSaturation

namespace ScottKinetic
noncomputable section
open ScottActual MeasureTheory Set Filter Metric
open scoped ENNReal Topology BigOperators
local notation "X" => Space 3
set_option maxHeartbeats 1400000

/-- Weak L5/3 test convergence as actual integral convergence against
every L5/2 test function. This is the topology needed for the TF
direct method, not convergence of the screened field itself. -/
def TFWeakTests (u:ℕ→X→ℝ)(f:X→ℝ):Prop:=
  ∀ ψ:X→ℝ,MemLp ψ (ENNReal.ofReal (5/2:ℝ)) volume→
    Tendsto (fun n:ℕ=>∫ x,u n x*ψ x) atTop (𝓝 (∫ x,f x*ψ x))

theorem tf_screen_near_error {f:X→ℝ}(hf:TFDensity f){r:ℝ}(hr:0<r)(x:X):
    0≤tfScreen f x-(∫ y,f y*tfNearKernel r x y) ∧
    tfScreen f x-(∫ y,f y*tfNearKernel r x y)≤(∫ y,f y)/r:=by
  have H:=tf_near_kernel_Lp hr x
  have hh:(5/3:ℝ).HolderConjugate (5/2:ℝ):=Real.holderConjugate_iff.mpr (by norm_num)
  letI:ENNReal.HolderConjugate (ENNReal.ofReal (5/3:ℝ)) (ENNReal.ofReal (5/2:ℝ)):=hh.ennrealOfReal
  have hNear:Integrable (fun y=>f y*tfNearKernel r x y):=hf.lp.integrable_mul H.1
  let g:=fun y:X=>if dist x y<r then 0 else f y/dist x y
  have hG:Measurable g:=Measurable.ite
    (measurableSet_lt (measurable_const.dist measurable_id) measurable_const) measurable_const
    (hf.meas.div (measurable_const.dist measurable_id))
  have hBound:∀ y,0≤g y ∧ g y≤f y/r:=by
    intro y
    dsimp [g]
    split
    · exact ⟨le_rfl,div_nonneg (hf.nonneg _) hr.le⟩
    · rename_i H
      exact ⟨div_nonneg (hf.nonneg _) dist_nonneg,div_le_div_of_nonneg_left (hf.nonneg _) hr (le_of_not_gt H)⟩
  have hFar:Integrable g:=(hf.int.div_const r).mono' hG.aestronglyMeasurable
    (ae_of_all _ (fun y=>by rw [Real.norm_of_nonneg (hBound y).1];exact (hBound y).2))
  have hFarBound:(∫ y,g y)≤(∫ y,f y)/r:=by
    rw [←integral_div]
    exact integral_mono hFar (hf.int.div_const r) (fun y=>(hBound y).2)
  have hSplit:(fun y=>f y/dist x y)=(fun y=>f y*tfNearKernel r x y+g y):=by
    funext y
    dsimp [g,tfNearKernel]
    split <;> simp [*,div_eq_mul_inv]
  unfold tfScreen
  rw [hSplit,integral_add hNear hFar,add_sub_cancel_left]
  exact ⟨integral_nonneg (fun y=>(hBound y).1),hFarBound⟩

/-- The actual screened Coulomb field converges pointwise under weak L5/3
test convergence with a uniform L1 mass bound. The singular near
kernel is admissible as an L5/2 test; the omitted tail is uniformly
at most mass divided by radius. -/
theorem tf_screen_from_weak_tests {u:ℕ→X→ℝ}{f:X→ℝ}{N:ℝ}
    (hu:∀ n,TFDensity (u n))(hf:TFDensity f)
    (hm:∀ n,(∫ x,u n x)≤N)(hmf:(∫ x,f x)≤N)
    (hweak:TFWeakTests u f)(x:X):
    Tendsto (fun n:ℕ=>tfScreen (u n) x) atTop (𝓝 (tfScreen f x)):=by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hN:0≤N:=(integral_nonneg (hf.nonneg)).trans hmf
  let r:=1+4*N/ε
  have hr:0<r:=by dsimp [r];positivity
  have hsmall:N/r<ε/4:=by
    apply (div_lt_iff₀ hr).mpr
    dsimp [r]
    have H:(ε/4)*(1+4*N/ε)=ε/4+N:=by field_simp [hε.ne']
    rw [H];linarith
  have H:=hweak (tfNearKernel r x) (tf_near_kernel_Lp hr x).1
  have H':∀ᶠ n:ℕ in atTop,dist (∫ y,u n y*tfNearKernel r x y) (∫ y,f y*tfNearKernel r x y)<ε/2:=
    Metric.tendsto_nhds.mp H (ε/2) (by positivity)
  filter_upwards [H'] with n hn
  have A:=tf_screen_near_error (hu n) hr x
  have B:=tf_screen_near_error hf hr x
  have Au:tfScreen (u n) x-(∫ y,u n y*tfNearKernel r x y)<ε/4:=
    A.2.trans_lt ((div_le_div_of_nonneg_right (hm n) hr.le).trans_lt hsmall)
  have Bu:tfScreen f x-(∫ y,f y*tfNearKernel r x y)<ε/4:=
    B.2.trans_lt ((div_le_div_of_nonneg_right hmf hr.le).trans_lt hsmall)
  rw [Real.dist_eq] at hn ⊢
  rw [abs_lt] at hn ⊢
  constructor <;> linarith [A.1,B.1]

end
end ScottKinetic
#print axioms ScottKinetic.tf_screen_near_error
#print axioms ScottKinetic.tf_screen_from_weak_tests
