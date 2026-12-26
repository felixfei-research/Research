import ScottLocalCaccioppoliEnergy

namespace ScottFourier
noncomputable section
open ScottActual MeasureTheory Set Filter Metric
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology BigOperators NNReal

variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Actual first derivative rows obtained by strong L² approximation.
No bound on any gradient norm is included. -/
structure TagGradientApprox (D:Fin 3→Space→V) (seq:ℕ→Space→V) : Prop where
  mem:∀ i,MemLp (D i) 2 volume
  memSeq:∀ i n,MemLp (realDirDeriv (seq n) (tagBasis i)) 2 volume
  err:∀ i,Tendsto (fun n=>∫ x:Space,‖realDirDeriv (seq n) (tagBasis i) x-D i x‖^2) atTop (𝓝 0)

theorem actual_graph_gradient_energy (U T:Space→V)(seq:ℕ→Space→V)(D:Fin 3→Space→V)
    (h:TagGraphApprox U T seq)(hD:TagGradientApprox D seq):
    (∫ x:Space,⟪U x,T x⟫_ℝ)=∑ i:Fin 3,∫ x:Space,‖D i x‖^2 :=by
  have hp:=bounded_tag_pair_convergence U T seq (fun n=>realNegLap (seq n))
    h.hU h.hT h.mem h.memT h.err h.errT
  have hq (i:Fin 3):Tendsto (fun n=>∫ x:Space,‖realDirDeriv (seq n) (tagBasis i) x‖^2) atTop
      (𝓝 (∫ x:Space,‖D i x‖^2)) :=
    bounded_tag_normsq_convergence _ _ (hD.mem i) (hD.memSeq i) (hD.err i)
  have hs:=tendsto_finset_sum Finset.univ (fun i _=>hq i)
  have hEq (n:ℕ):
    (∑ i:Fin 3,∫ x:Space,‖realDirDeriv (seq n) (tagBasis i) x‖^2)=
      ∫ x:Space,⟪seq n x,realNegLap (seq n) x⟫_ℝ :=by
    have hh:=smooth_pairing_three_directions (seq n) (fun _=>(1:ℝ)) (h.smooth n).1 (h.smooth n).2 contDiff_const
    have hd:∀ i:Fin 3, realDirDeriv (fun _:Space=>(1:ℝ)) (tagBasis i) = (fun _=>0):=by
      intro i;funext x;simp [realDirDeriv]
    simp [tagLaplacian,hd,realDirDeriv] at hh
    rw [hh]
    unfold realGradientSq
    rw [integral_finset_sum _ (fun i _=>(memLp_two_iff_integrable_sq_norm (hD.memSeq i n).1).mp (hD.memSeq i n))]
  exact tendsto_nhds_unique hp (hs.congr hEq)

theorem cutoff_dir_bound (a:Space→ℝ){D:ℝ}(ha:TagCutoff a D)(i:Fin 3)(x:Space):
    |realDirDeriv a (tagBasis i) x|≤D :=by
  have hi:‖realDirDeriv a (tagBasis i) x‖^2≤realGradientSq a x:=by
    unfold realGradientSq
    exact Finset.single_le_sum (f:=fun j:Fin 3=>‖realDirDeriv a (tagBasis j) x‖^2) (fun j _=>sq_nonneg _) (Finset.mem_univ i)
  rw [Real.norm_eq_abs,sq_abs,←cutoffSlope_sq] at hi
  have hsq:cutoffSlope a x ^ 2≤D^2:=pow_le_pow_left₀ (cutoffSlope_nonneg a x) (ha.slopeBound x) 2
  simpa [abs_of_nonneg ha.nonnegBound] using (sq_le_sq.mp (hi.trans hsq))

theorem cutoff_dir_continuous (a:Space→ℝ)(ha:ContDiff ℝ 2 a)(i:Fin 3):
    Continuous (realDirDeriv a (tagBasis i)):=(smooth_realDirDeriv_contDiff a ha (tagBasis i)).continuous

/-- Weak graph derivative product rule and L² convergence of the product
derivative, with the actual scalar cutoff and approximating tagged row.
The result is derived from bounded multiplication and smooth product
rules. -/
theorem actual_cutoff_gradient_approx (U T:Space→V)(seq:ℕ→Space→V)(P:Fin 3→Space→V)
    (a:Space→ℝ){D:ℝ}(ha:TagCutoff a D)
    (h:TagGraphApprox U T seq)(hP:TagGradientApprox P seq):
    TagGradientApprox (fun i x=>realDirDeriv a (tagBasis i) x • U x+a x • P i x)
      (fun n x=>a x • seq n x) :=by
  have haM:AEStronglyMeasurable a volume:=ha.smooth.continuous.aestronglyMeasurable
  have hab:∀ᵐ x ∂volume,|a x|≤1:=ae_of_all _ ha.valueBound
  have hDaM (i:Fin 3):AEStronglyMeasurable (realDirDeriv a (tagBasis i)) volume:=
    (cutoff_dir_continuous a ha.smooth i).aestronglyMeasurable
  have hDab (i:Fin 3):∀ᵐ x ∂volume,|realDirDeriv a (tagBasis i) x|≤D:=ae_of_all _ (cutoff_dir_bound a ha i)
  have h1 (i:Fin 3):MemLp (fun x=>realDirDeriv a (tagBasis i) x • U x) 2 volume:=
    bounded_real_weight_memLp _ (hDaM i) ha.nonnegBound (hDab i) _ h.hU
  have h2 (i:Fin 3):MemLp (fun x=>a x • P i x) 2 volume:=
    bounded_real_weight_memLp a haM zero_le_one hab _ (hP.mem i)
  have h1s (i:Fin 3)(n:ℕ):MemLp (fun x=>realDirDeriv a (tagBasis i) x • seq n x) 2 volume:=
    bounded_real_weight_memLp _ (hDaM i) ha.nonnegBound (hDab i) _ (h.mem n)
  have h2s (i:Fin 3)(n:ℕ):MemLp (fun x=>a x • realDirDeriv (seq n) (tagBasis i) x) 2 volume:=
    bounded_real_weight_memLp a haM zero_le_one hab _ (hP.memSeq i n)
  have hderiv (i:Fin 3)(n:ℕ):
    realDirDeriv (fun x=>a x • seq n x) (tagBasis i)=
      (fun x=>realDirDeriv a (tagBasis i) x • seq n x+a x • realDirDeriv (seq n) (tagBasis i) x):=by
    funext x
    exact realDirDeriv_smul_rule a (seq n) (ha.smooth.of_le (by norm_num))
      ((h.smooth n).1.of_le (by norm_num)) (tagBasis i) x
  have hsum (i:Fin 3):MemLp (fun x=>realDirDeriv a (tagBasis i) x • U x+a x • P i x) 2 volume:=(h1 i).add (h2 i)
  have hsums (i:Fin 3)(n:ℕ):MemLp (realDirDeriv (fun x=>a x • seq n x) (tagBasis i)) 2 volume:=by
    rw [hderiv i n]
    exact (h1s i n).add (h2s i n)
  refine ⟨hsum,hsums,?_⟩
  intro i
  have h1e:=bounded_real_weight_graph_convergence _ (hDaM i) ha.nonnegBound (hDab i) _ _ h.hU h.mem h.err
  have h2e:=bounded_real_weight_graph_convergence a haM zero_le_one hab _ _ (hP.mem i) (hP.memSeq i) (hP.err i)
  have hl1:=actual_real_l2_convergence _ _ (h1 i) (h1s i) h1e
  have hl2:=actual_real_l2_convergence _ _ (h2 i) (h2s i) h2e
  have ht:=hl1.add hl2
  have hh:Tendsto (fun n=>(hsums i n).toLp (realDirDeriv (fun x=>a x • seq n x) (tagBasis i))) atTop
      (𝓝 ((hsum i).toLp (fun x=>realDirDeriv a (tagBasis i) x • U x+a x • P i x))) :=by
    rw [show (hsum i).toLp (fun x=>realDirDeriv a (tagBasis i) x • U x+a x • P i x) =
          (h1 i).toLp _+(h2 i).toLp _ from MemLp.toLp_add (h1 i) (h2 i)]
    refine ht.congr ?_
    intro n
    have hder:realDirDeriv (fun x=>a x • seq n x) (tagBasis i)=
        (fun x=>realDirDeriv a (tagBasis i) x • seq n x)+(fun x=>a x • realDirDeriv (seq n) (tagBasis i) x):=hderiv i n
    rw [←MemLp.toLp_add]
    exact ((h1s i n).add (h2s i n)).toLp_congr (hsums i n) (ae_of_all _ (congrFun hder.symm))
  rw [tendsto_iff_norm_sub_tendsto_zero] at hh
  have hh2:=hh.pow 2
  have hh3:=hh2.congr (fun n=>by
    rw [←MemLp.toLp_sub,real_l2_norm_sq_physical])
  simpa using hh3

end
end ScottFourier
#print axioms ScottFourier.actual_graph_gradient_energy
#print axioms ScottFourier.actual_cutoff_gradient_approx
