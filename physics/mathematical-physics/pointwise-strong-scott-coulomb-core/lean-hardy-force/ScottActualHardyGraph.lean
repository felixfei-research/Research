import ScottActualHardyBound

namespace ScottFourier
noncomputable section
open ScottActual MeasureTheory Set Filter Metric
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology BigOperators NNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable {Ω : Type*} [MeasurableSpace Ω]
variable (μ : Measure Ω) [SFinite μ]

def actualHardyWeight (τ:ℝ)(c:Ω→Space)(z:Ω×Space):ℝ:=1/coulombR τ (c z.1) z.2

theorem actualHardyWeight_measurable (τ:ℝ)(c:Ω→Space)(hc:Measurable c):
    Measurable (actualHardyWeight τ c) :=by
  unfold actualHardyWeight coulombR
  have hm:Measurable (fun z:Ω×Space=>c z.1):=hc.comp measurable_fst
  fun_prop

theorem actualHardyWeight_bound {τ:ℝ}(hτ:0<τ)(c:Ω→Space)(z:Ω×Space):
    |actualHardyWeight τ c z|≤1/τ :=by
  have hp:=coulombR_pos hτ (c z.1) z.2
  have hR:=coulombR_sq τ (c z.1) z.2
  have ht:τ≤coulombR τ (c z.1) z.2:=by
    by_contra! h
    nlinarith [sq_nonneg ‖z.2-c z.1‖,mul_pos (sub_pos.mpr h) (show 0<τ+coulombR τ (c z.1) z.2 by positivity)]
  unfold actualHardyWeight
  rw [abs_of_nonneg (one_div_nonneg.mpr hp.le)]
  exact one_div_le_one_div_of_le hτ ht

theorem actual_smooth_hardy_pair (G:Space→V)(hG:ContDiff ℝ 2 G)(hS:HasCompactSupport G)
    (τ:ℝ)(hτ:0<τ)(c:Space):
    (∫ x:Space,‖(1/coulombR τ c x) • G x‖^2)≤4*(∫ x:Space,⟪G x,realNegLap G x⟫_ℝ) :=by
  have h:=smooth_pairing_three_directions G (fun _=>(1:ℝ)) hG hS contDiff_const
  have hd:∀ i:Fin 3, realDirDeriv (fun _:Space=>(1:ℝ)) (tagBasis i) = (fun _=>0):=by
    intro i;funext x;simp [realDirDeriv]
  simp [tagLaplacian,hd,realDirDeriv] at h
  have h1:=actual_translated_smooth_hardy G (hG.of_le (by norm_num)) hS τ hτ c
  rw [h]
  refine le_trans ?_ h1
  apply le_of_eq
  apply integral_congr_ae
  apply ae_of_all
  intro x
  dsimp only
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (one_div_nonneg.mpr (coulombR_pos hτ c x).le)]
  ring

theorem product_smooth_hardy_pair (G:Ω→Space→V)
    (hC:∀ᵐ y ∂μ,ContDiff ℝ 2 (G y) ∧ HasCompactSupport (G y))
    (hGL:MemLp (fun z:Ω×Space=>G z.1 z.2) 2 (μ.prod volume))
    (hTL:MemLp (fun z:Ω×Space=>realNegLap (G z.1) z.2) 2 (μ.prod volume))
    (τ:ℝ)(hτ:0<τ)(c:Ω→Space)(hc:Measurable c):
    (∫ z:Ω×Space,‖actualHardyWeight τ c z • G z.1 z.2‖^2 ∂μ.prod volume)≤
      4*(∫ z:Ω×Space,⟪G z.1 z.2,realNegLap (G z.1) z.2⟫_ℝ ∂μ.prod volume) :=by
  have hW:=bounded_real_weight_memLp (actualHardyWeight τ c)
    (actualHardyWeight_measurable τ c hc).aestronglyMeasurable (one_div_nonneg.mpr hτ.le)
    (ae_of_all _ (actualHardyWeight_bound hτ c)) _ hGL
  have hi1:Integrable (fun z:Ω×Space=>‖actualHardyWeight τ c z • G z.1 z.2‖^2) (μ.prod volume):=
    (memLp_two_iff_integrable_sq_norm hW.1).mp hW
  have hi2:=actual_l2_real_pair_integrable hGL hTL
  rw [←integral_const_mul]
  rw [integral_prod _ hi1,integral_prod _ (hi2.const_mul 4)]
  apply integral_mono_ae hi1.integral_prod_left (hi2.const_mul 4).integral_prod_left
  filter_upwards [hC] with y hy
  rw [integral_const_mul]
  exact actual_smooth_hardy_pair (G y) hy.1 hy.2 τ hτ (c y)


theorem actual_smoothed_hardy_graph (G T:Ω×Space→V)(seq:ℕ→Ω→Space→V)
    (hG:MemLp G 2 (μ.prod volume))(hT:MemLp T 2 (μ.prod volume))
    (hC:∀ n,∀ᵐ y ∂μ,ContDiff ℝ 2 (seq n y) ∧ HasCompactSupport (seq n y))
    (hSeq:∀ n,MemLp (fun z:Ω×Space=>seq n z.1 z.2) 2 (μ.prod volume))
    (hSeqT:∀ n,MemLp (fun z:Ω×Space=>realNegLap (seq n z.1) z.2) 2 (μ.prod volume))
    (hErr:Tendsto (fun n=>∫ z:Ω×Space,‖seq n z.1 z.2-G z‖^2 ∂μ.prod volume) atTop (𝓝 0))
    (hTErr:Tendsto (fun n=>∫ z:Ω×Space,‖realNegLap (seq n z.1) z.2-T z‖^2 ∂μ.prod volume) atTop (𝓝 0))
    (τ:ℝ)(hτ:0<τ)(c:Ω→Space)(hc:Measurable c):
    (∫ z:Ω×Space,‖actualHardyWeight τ c z • G z‖^2 ∂μ.prod volume)≤
      4*(∫ z:Ω×Space,⟪G z,T z⟫_ℝ ∂μ.prod volume) :=by
  let ν:Measure (Ω×Space):=μ.prod volume
  let w:=actualHardyWeight τ c
  have hw:= (actualHardyWeight_measurable τ c hc).aestronglyMeasurable (μ:=ν)
  have hC0:0≤1/τ:=one_div_nonneg.mpr hτ.le
  have hb:∀ᵐ z ∂ν,|w z|≤1/τ:=ae_of_all _ (actualHardyWeight_bound hτ c)
  have hWG:=bounded_real_weight_memLp w hw hC0 hb G hG
  have hWS (n:ℕ):MemLp (fun z=>w z • seq n z.1 z.2) 2 ν:=
    bounded_real_weight_memLp w hw hC0 hb _ (hSeq n)
  have hWE:=bounded_real_weight_graph_convergence w hw hC0 hb G
    (fun n z=>seq n z.1 z.2) hG hSeq hErr
  have hWconv:=actual_real_l2_convergence _ _ hWG hWS hWE
  have hL:=hWconv.norm.pow 2
  simp only [real_l2_norm_sq_physical] at hL
  have hGconv:=actual_real_l2_convergence _ _ hG hSeq hErr
  have hTconv:=actual_real_l2_convergence _ _ hT hSeqT hTErr
  have hR:=hGconv.inner hTconv (𝕜:=ℝ)
  simp only [real_l2_inner_physical] at hR
  apply le_of_tendsto_of_tendsto hL ((tendsto_const_nhds (x:=(4:ℝ))).mul hR)
  apply Eventually.of_forall
  intro n
  exact product_smooth_hardy_pair μ (seq n) (hC n) (hSeq n) (hSeqT n) τ hτ c hc

end
end ScottFourier
#print axioms ScottFourier.actual_smoothed_hardy_graph
#print axioms ScottFourier.product_smooth_hardy_pair
