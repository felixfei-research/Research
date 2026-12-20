import FBMKernelTranspose
import FBMPositiveKilledRadius

/-!
Strictly positive left and right modes on the actual negative domain,
with unit dual pairing. This uses the real positive-resolvent growth
argument, not a packaged complex spectral theorem.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

variable {X : Type*} [MeasurableSpace X] (m : Measure X) [IsProbabilityMeasure m]
local notation "E" => (Lp ℝ 2 m)
local notation "End" => (E →L[ℝ] E)

theorem negativeWallMask_adjoint {D : Set X} (hD : MeasurableSet D) :
    (wallMaskL2 m hD).adjoint = wallMaskL2 m hD := by
  apply ContinuousLinearMap.ext
  intro g
  apply ext_inner_left ℝ
  intro f
  rw [ContinuousLinearMap.adjoint_inner_right,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [wallMaskL2Fun_ae m hD f,wallMaskL2Fun_ae m hD g] with y hf hg
  change ⟪wallMaskL2Fun m hD f y,g y⟫_ℝ = ⟪f y,wallMaskL2Fun m hD g y⟫_ℝ
  rw [hf,hg]
  by_cases hd : y ∈ D <;> simp [hd]

theorem realL2_support_mass_on_domain {D : Set X} (hD : MeasurableSet D) (f : E)
    (hf : f ≠ 0) (hCut : ∀ᵐ x ∂m, x ∉ D → f x = 0) :
    0 < m.restrict D (Function.support (f : X → ℝ)) := by
  apply pos_iff_ne_zero.mpr
  intro hz
  apply hf
  apply Lp.ext
  have hzD : (f : X → ℝ) =ᵐ[m.restrict D] (0 : X → ℝ) := by
    apply ae_iff.mpr
    simpa only [Pi.zero_apply,Function.support] using hz
  filter_upwards [(ae_restrict_iff' hD).mp hzD,hCut,Lp.coeFn_zero ℝ 2 m] with y hy hc h0
  rw [h0]
  by_cases h : y ∈ D
  · exact hy h
  · exact hc h

theorem realL2_positive_inner_on_domain {D : Set X} (hD : MeasurableSet D) {f g : E}
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hfPos : ∀ᵐ x ∂m.restrict D, 0 < f x)
    (hgMass : 0 < m.restrict D (Function.support (g : X → ℝ))) :
    0 < ⟪f,g⟫_ℝ := by
  have hI : Integrable (fun x ↦ f x*g x) m := (Lp.memLp f).integrable_mul (Lp.memLp g)
  have hN : 0 ≤ᵐ[m] (fun x ↦ f x*g x) := by
    filter_upwards [(Lp.coeFn_nonneg f).mpr hf,(Lp.coeFn_nonneg g).mpr hg] with x hx hy
    exact mul_nonneg hx hy
  have hSupport : Function.support (fun x ↦ f x*g x) =ᵐ[m.restrict D]
      Function.support (g : X → ℝ) := by
    filter_upwards [hfPos] with x hx
    apply propext
    exact ⟨fun h hg ↦ h (by simp [hg]),fun h ↦ mul_ne_zero hx.ne' h⟩
  have hDInt : 0 < ∫ x in D, f x*g x ∂m := by
    rw [integral_pos_iff_support_of_nonneg_ae (ae_restrict_of_ae hN) hI.restrict,measure_congr hSupport]
    exact hgMass
  have hFull := hDInt.trans_le (setIntegral_le_integral hI hN)
  rw [L2.inner_def]
  simpa only [RCLike.inner_apply',RCLike.conj_to_real] using hFull

private theorem kernel_eigenvector_supported {D : Set X} (hD : MeasurableSet D)
    (T : End) (hMask : T = (wallMaskL2 m hD).comp (T.comp (wallMaskL2 m hD)))
    {r : ℝ} (hr : 0 < r) {v : E} (hv : T v = r • v) :
    ∀ᵐ x ∂m, x ∉ D → v x = 0 := by
  let M := wallMaskL2 m hD
  have hLeft : T v = M (T (M v)) := by
    have h := congrArg (fun L : End ↦ L v) hMask
    exact h
  filter_upwards [wallMaskL2Fun_ae m hD (T (M v)),Lp.coeFn_smul r v] with y hy hrv hd
  have hy' : T v y = 0 := by rw [hLeft]; exact hy.trans (Set.indicator_of_notMem hd _)
  rw [hv,hrv,Pi.smul_apply,smul_eq_mul] at hy'
  exact (mul_eq_zero.mp hy').resolve_left hr.ne'

private theorem kernel_eigenvector_strictly_positive {D : Set X} (hD : MeasurableSet D)
    {k : X × X → ℝ} (hk : MemLp k 2 (m.prod m)) (hk₀ : ∀ z, 0 ≤ k z)
    (hkPos : ∀ᵐ z ∂(m.prod m).restrict (D ×ˢ D), 0 < k z)
    {r : ℝ} (hr : 0 < r) {v : E} (hv : realKernelOp m m (hk.toLp k) v = r • v)
    (hvNonneg : 0 ≤ v) (hvNe : v ≠ 0)
    (hvSupp : ∀ᵐ x ∂m, x ∉ D → v x = 0) :
    ∀ᵐ x ∂m.restrict D, 0 < v x := by
  have hMass := realL2_support_mass_on_domain m hD v hvNe hvSupp
  have hP := realKernelOp_strict_on_support m hD hk hk₀ hkPos v
    ((Lp.coeFn_nonneg v).mpr hvNonneg) hMass
  filter_upwards [hP,ae_restrict_of_ae (s := D) (Lp.coeFn_smul r v)] with x hx hrx
  rw [hv,hrx,Pi.smul_apply,smul_eq_mul] at hx
  exact (mul_pos_iff_of_pos_left hr).mp hx

theorem positiveKernel_exact_real_modes {D : Set X} (hD : MeasurableSet D)
    {k : X × X → ℝ} (hk : MemLp k 2 (m.prod m)) (hk₀ : ∀ z, 0 ≤ k z)
    (hkPos : ∀ᵐ z ∂(m.prod m).restrict (D ×ˢ D), 0 < k z)
    (T : End) (hT : T = realKernelOp m m (hk.toLp k))
    (hMask : T = (wallMaskL2 m hD).comp (T.comp (wallMaskL2 m hD)))
    (hr : 0 < positivePowerGrowth T) :
    ∃ ψ ψ' : E, 0 ≤ ψ ∧ 0 ≤ ψ' ∧
      (∀ᵐ x ∂m.restrict D, 0 < ψ x) ∧ (∀ᵐ x ∂m.restrict D, 0 < ψ' x) ∧
      (∀ᵐ x ∂m, x ∉ D → ψ x = 0) ∧ (∀ᵐ x ∂m, x ∉ D → ψ' x = 0) ∧
      T ψ = positivePowerGrowth T • ψ ∧
      T.adjoint ψ' = positivePowerGrowth T • ψ' ∧ ⟪ψ',ψ⟫_ℝ = 1 := by
  let C := realL2PositiveCone m
  let M := wallMaskL2 m hD
  let r := positivePowerGrowth T
  have hTpos : ConePreserving C T := by
    intro f hf
    apply (mem_realL2PositiveCone m _).2
    rw [hT]
    exact (Lp.coeFn_nonneg _).mp (realKernelOp_nonnegative m hk hk₀ f
      ((Lp.coeFn_nonneg f).mpr ((mem_realL2PositiveCone m _).1 hf)))
  have hKilledComp : IsCompactOperator T := hT.symm ▸ realKernelOp_compact m m (hk.toLp k)
  let hkSwap := kernel_swap_memLp m hk
  have hTk : T.adjoint = realKernelOp m m (hkSwap.toLp (k ∘ Prod.swap)) := by
    rw [hT,realKernelOp_adjoint_eq_swap]
  have hAdjPos : ConePreserving C T.adjoint := by
    intro f hf
    apply (mem_realL2PositiveCone m _).2
    rw [hTk]
    exact (Lp.coeFn_nonneg _).mp (realKernelOp_nonnegative m hkSwap (fun z ↦ hk₀ z.swap) f
      ((Lp.coeFn_nonneg f).mpr ((mem_realL2PositiveCone m _).1 hf)))
  have hAdjCompact : IsCompactOperator T.adjoint :=
    hTk.symm ▸ realKernelOp_compact m m (hkSwap.toLp (k ∘ Prod.swap))
  have hMAdj : M.adjoint = M := negativeWallMask_adjoint m hD
  have hMaskAdj : T.adjoint = M.comp (T.adjoint.comp M) := by
    have h := congrArg ContinuousLinearMap.adjoint hMask
    simpa only [ContinuousLinearMap.adjoint_comp,negativeWallMask_adjoint m hD,
      ContinuousLinearMap.comp_assoc,M] using h
  have hAdjr : 0 < positivePowerGrowth T.adjoint := by simpa [positivePowerGrowth_adjoint] using hr
  obtain ⟨u,hu,huN,huT⟩ := positiveCompact_growth_eigenvector (realL2_cone_normControl m)
    hTpos hKilledComp hr
  obtain ⟨v,hv,hvN,hvT₀⟩ := positiveCompact_growth_eigenvector (realL2_cone_normControl m)
    hAdjPos hAdjCompact hAdjr
  have hvT : T.adjoint v = r • v := by simpa only [positivePowerGrowth_adjoint,r] using hvT₀
  have hu₀ : 0 ≤ u := (mem_realL2PositiveCone m _).1 hu
  have hv₀ : 0 ≤ v := (mem_realL2PositiveCone m _).1 hv
  have huNe : u ≠ 0 := by intro he; simp [he] at huN
  have hvNe : v ≠ 0 := by intro he; simp [he] at hvN
  have huSupp := kernel_eigenvector_supported m hD T hMask hr huT
  have hvSupp := kernel_eigenvector_supported m hD T.adjoint hMaskAdj hr hvT
  have huP : ∀ᵐ x ∂m.restrict D, 0 < u x := by
    have he : realKernelOp m m (hk.toLp k) u = r • u := calc
      _ = T u := congrArg (fun U : End ↦ U u) hT.symm
      _ = _ := huT
    exact kernel_eigenvector_strictly_positive m hD hk hk₀ hkPos hr he hu₀ huNe huSupp
  have hvP : ∀ᵐ x ∂m.restrict D, 0 < v x := by
    have he := hvT
    rw [hTk] at he
    exact kernel_eigenvector_strictly_positive m hD hkSwap (fun z ↦ hk₀ z.swap)
      (kernel_swap_positive_on_domain m hkPos) hr he hv₀ hvNe hvSupp
  let d := ⟪v,u⟫_ℝ
  have hd : 0 < d := realL2_positive_inner_on_domain m hD hv₀ hu₀ hvP
    (realL2_support_mass_on_domain m hD u huNe huSupp)
  let ψ := d⁻¹ • u
  have hψ : 0 ≤ ψ := (mem_realL2PositiveCone m ψ).1
    ((realL2PositiveCone m).smul_mem (inv_nonneg.mpr hd.le) hu)
  have hψP : ∀ᵐ x ∂m.restrict D, 0 < ψ x := by
    filter_upwards [ae_restrict_of_ae (s := D) (Lp.coeFn_smul d⁻¹ u),huP]
      with x hx hy
    change 0 < (d⁻¹ • u : E) x
    rw [hx,Pi.smul_apply,smul_eq_mul]
    exact mul_pos (inv_pos.mpr hd) hy
  have hψS : ∀ᵐ x ∂m, x ∉ D → ψ x = 0 := by
    filter_upwards [Lp.coeFn_smul d⁻¹ u,huSupp] with x hx hy hxD
    change (d⁻¹ • u : E) x = 0
    rw [hx,Pi.smul_apply,hy hxD,smul_zero]
  have hψT : T ψ = r • ψ := by rw [show ψ = d⁻¹ • u from rfl,map_smul,huT,smul_comm]
  refine ⟨ψ,v,hψ,hv₀,hψP,hvP,hψS,hvSupp,hψT,hvT,?_⟩
  change ⟪v,d⁻¹ • u⟫_ℝ = 1
  rw [real_inner_smul_right,inv_mul_cancel₀ hd.ne']

#print axioms negativeWallMask_adjoint
#print axioms positiveKernel_exact_real_modes

end PositiveHurstFBM
