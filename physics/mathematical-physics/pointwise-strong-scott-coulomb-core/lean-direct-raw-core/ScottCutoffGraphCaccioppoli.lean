import ScottNuclearWeightedHardy

namespace ScottFourier
noncomputable section
open ScottActual MeasureTheory Set Filter Metric
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology BigOperators NNReal

variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

def cutoffSlope (a:Space→ℝ)(x:Space):ℝ:=Real.sqrt (realGradientSq a x)

theorem cutoffSlope_nonneg (a:Space→ℝ)(x:Space):0≤cutoffSlope a x:=Real.sqrt_nonneg _

theorem cutoffSlope_sq (a:Space→ℝ)(x:Space):cutoffSlope a x ^ 2=realGradientSq a x:=by
  unfold cutoffSlope realGradientSq
  exact Real.sq_sqrt (Finset.sum_nonneg fun i _=>sq_nonneg _)

theorem cutoffSlope_continuous (a:Space→ℝ)(ha:ContDiff ℝ 2 a):Continuous (cutoffSlope a):=by
  apply Real.continuous_sqrt.comp
  apply continuous_finset_sum _ _
  intro i _
  exact ((smooth_realDirDeriv_contDiff a ha (tagBasis i)).continuous.norm.pow 2)

structure TagGraphApprox (U T:Space→V) (seq:ℕ→Space→V) : Prop where
  hU:MemLp U 2 volume
  hT:MemLp T 2 volume
  smooth:∀ n,ContDiff ℝ 2 (seq n) ∧ HasCompactSupport (seq n)
  mem:∀ n,MemLp (seq n) 2 volume
  memT:∀ n,MemLp (realNegLap (seq n)) 2 volume
  err:Tendsto (fun n=>∫ x:Space,‖seq n x-U x‖^2) atTop (𝓝 0)
  errT:Tendsto (fun n=>∫ x:Space,‖realNegLap (seq n) x-T x‖^2) atTop (𝓝 0)

theorem actual_tag_graph_energy_nonneg (U T:Space→V)(seq:ℕ→Space→V)
    (h:TagGraphApprox U T seq):0≤∫ x:Space,⟪U x,T x⟫_ℝ :=by
  apply real_l2_pair_nonneg_of_graph_limit U T seq (fun n=>realNegLap (seq n))
    h.hU h.hT h.mem h.memT h.err h.errT
  intro n
  have hh:=smooth_pairing_three_directions (seq n) (fun _=>(1:ℝ)) (h.smooth n).1 (h.smooth n).2 contDiff_const
  have hd:∀ i:Fin 3, realDirDeriv (fun _:Space=>(1:ℝ)) (tagBasis i) = (fun _=>0):=by
    intro i;funext x;simp [realDirDeriv]
  simp [tagLaplacian,hd,realDirDeriv] at hh
  rw [hh]
  exact integral_nonneg (fun x=>Finset.sum_nonneg (fun i _=>sq_nonneg _))

theorem bounded_tag_pair_convergence (G T:Space→V)(seqG seqT:ℕ→Space→V)
    (hG:MemLp G 2 volume)(hT:MemLp T 2 volume)
    (hGs:∀ n,MemLp (seqG n) 2 volume)(hTs:∀ n,MemLp (seqT n) 2 volume)
    (hGe:Tendsto (fun n=>∫ x:Space,‖seqG n x-G x‖^2) atTop (𝓝 0))
    (hTe:Tendsto (fun n=>∫ x:Space,‖seqT n x-T x‖^2) atTop (𝓝 0)):
    Tendsto (fun n=>∫ x:Space,⟪seqG n x,seqT n x⟫_ℝ) atTop (𝓝 (∫ x:Space,⟪G x,T x⟫_ℝ)) :=by
  have h1:=actual_real_l2_convergence G seqG hG hGs hGe
  have h2:=actual_real_l2_convergence T seqT hT hTs hTe
  simpa only [real_l2_inner_physical] using h1.inner h2 (𝕜:=ℝ)

theorem bounded_tag_normsq_convergence (G:Space→V)(seqG:ℕ→Space→V)
    (hG:MemLp G 2 volume)(hGs:∀ n,MemLp (seqG n) 2 volume)
    (hGe:Tendsto (fun n=>∫ x:Space,‖seqG n x-G x‖^2) atTop (𝓝 0)):
    Tendsto (fun n=>∫ x:Space,‖seqG n x‖^2) atTop (𝓝 (∫ x:Space,‖G x‖^2)) :=by
  have h1:=actual_real_l2_convergence G seqG hG hGs hGe
  simpa only [real_l2_norm_sq_physical] using h1.norm.pow 2

/-- Actual cutoff identity for a strong physical tag graph limit. The same
smooth graph approximants are used for the original tag and its cutoff.
The compatibility is a domain/approximation hypothesis, not an energy bound. -/
theorem actual_cutoff_graph_caccioppoli (U T Tc:Space→V)(seq:ℕ→Space→V)
    (a:Space→ℝ)(ha:ContDiff ℝ 2 a)(hab:∀ x,|a x|≤1)
    {D:ℝ}(hD:0≤D)(hDb:∀ x,cutoffSlope a x≤D)
    (h:TagGraphApprox U T seq)
    (hc:TagGraphApprox (fun x=>a x • U x) Tc (fun n x=>a x • seq n x)):
    (∫ x:Space,⟪a x • U x,Tc x⟫_ℝ)=
      (∫ x:Space,⟪(a x*a x) • U x,T x⟫_ℝ)+
      ∫ x:Space,realGradientSq a x * ‖U x‖^2 :=by
  let w:=fun x=>a x*a x
  let v:=cutoffSlope a
  have hw:AEStronglyMeasurable w volume:=(ha.continuous.mul ha.continuous).aestronglyMeasurable
  have hv:AEStronglyMeasurable v volume:=(cutoffSlope_continuous a ha).aestronglyMeasurable
  have hwb:∀ᵐ x ∂volume,|w x|≤1:=ae_of_all _ (fun x=>by
    dsimp [w]
    rw [abs_mul]
    exact (mul_le_mul (hab x) (hab x) (abs_nonneg _) zero_le_one).trans (by norm_num))
  have hvb:∀ᵐ x ∂volume,|v x|≤D:=ae_of_all _ (fun x=>by
    rw [abs_of_nonneg (cutoffSlope_nonneg a x)]
    exact hDb x)
  have hwU:=bounded_real_weight_memLp w hw zero_le_one hwb _ h.hU
  have hws (n:ℕ):MemLp (fun x=>w x • seq n x) 2 volume:=
    bounded_real_weight_memLp w hw zero_le_one hwb _ (h.mem n)
  have hvU:=bounded_real_weight_memLp v hv hD hvb _ h.hU
  have hvs (n:ℕ):MemLp (fun x=>v x • seq n x) 2 volume:=
    bounded_real_weight_memLp v hv hD hvb _ (h.mem n)
  have hwE:=bounded_real_weight_graph_convergence w hw zero_le_one hwb _ _ h.hU h.mem h.err
  have hvE:=bounded_real_weight_graph_convergence v hv hD hvb _ _ h.hU h.mem h.err
  have hL:=bounded_tag_pair_convergence _ Tc (fun n x=>a x • seq n x)
    (fun n=>realNegLap (fun x=>a x • seq n x))
    hc.hU hc.hT hc.mem hc.memT hc.err hc.errT
  have hR1:=bounded_tag_pair_convergence _ T (fun n x=>w x • seq n x)
    (fun n=>realNegLap (seq n)) hwU h.hT hws h.memT hwE h.errT
  have hR2:=bounded_tag_normsq_convergence _ (fun n x=>v x • seq n x) hvU hvs hvE
  have hR:=hR1.add hR2
  have heq (n:ℕ):
      ((∫ x:Space,⟪w x • seq n x,realNegLap (seq n) x⟫_ℝ)+∫ x:Space,‖v x • seq n x‖^2)=
        ∫ x:Space,⟪a x • seq n x,realNegLap (fun y=>a y • seq n y) x⟫_ℝ :=by
    rw [smooth_cutoff_caccioppoli (seq n) a (h.smooth n).1 (h.smooth n).2 ha]
    congr 1
    apply integral_congr_ae
    apply ae_of_all
    intro x
    change ‖cutoffSlope a x • seq n x‖^2 = realGradientSq a x * ‖seq n x‖^2
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,cutoffSlope_sq]
  have hRt:=hR.congr heq
  have hh:=tendsto_nhds_unique hL hRt
  rw [hh]
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro x
  change ‖cutoffSlope a x • U x‖^2 = realGradientSq a x * ‖U x‖^2
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,cutoffSlope_sq]

end
end ScottFourier
#print axioms ScottFourier.actual_cutoff_graph_caccioppoli
