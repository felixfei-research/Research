import LondonActualCanonicalC6Orientation
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 25000000
set_option linter.unusedSectionVars false
universe v w
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

/-- Uniform actual C6 trace, with thresholds chosen *before* all
site counts, geometry, and heterogeneous Galerkin dimensions. The
same physically chosen local ground at each site is used in every
pair, so there is no pairwise inconsistency of vacuum modes. -/
theorem actual_london_uniform_dependent_dipole_trace (hDim:Module.finrank ℝ E=3)
    (b:OrthonormalBasis (Fin 3) ℝ E)(e₀:E)(he₀:‖e₀‖=1)(ε:ℝ)(hε:0<ε):
    ∃L₀ β:ℝ,0<L₀ ∧ 0<β ∧
      ∀(S:Type v) [Fintype S] [DecidableEq S],∀(I:S→Type w) [∀s,Fintype (I s)] [∀s,DecidableEq (I s)],
      ∀(y:S→E)(ell:S→ℝ),∀hEll:∀s,L₀≤ell s,∀hEllPos:∀s,0<ell s,
      (∀s t:S,s≠t→0<dist (y s) (y t))→
      ∀(u:(s:S)→Option (I s)→LondonAtomicH1Graph μ),
      (∀s i,u s i∈londonAtomicDirichlet μ (ell s))→
      (∀s,londonAtomicReflection μ (u s none)=u s none)→
      (∀s i,londonAtomicReflection μ (u s (some i))=u s (some i) ∨ londonAtomicReflection μ (u s (some i))= -(u s (some i)))→
      (∀s,londonWeightedSecondMoment μ (fun x:E=>(u s none).1 x-(londonAtomicGroundL2 μ hDim) x)≤β)→
      ∀(a:(s:S)→I s→ℝ),(∀s i,0<a s i)→
      (∀s i j,⟪(u s i).1,(u s j).1⟫_ℝ=if i=j then 1 else 0)→
      ∀(W:S→E→ℝ),∀hW:∀s,Measurable (W s),∀d:S→ℝ,∀hd:∀s,0≤d s,
      (∀s,d s≤β)→∀hWB:∀s x,0≤W s x ∧ W s x≤d s,
      ∀e:S→ℝ,(∀s,|e s|≤β)→
      (∀s i j,londonNeutralBilinear μ (W s) (hW s) (hd s) (hWB s) (u s i) (u s j)-
        e s*⟪(u s i).1,(u s j).1⟫_ℝ=if i=j then i.elim 0 (a s) else 0)→
      let χ:=londonLocalCoordinate b ell
      let D:=fun a:S×Fin 3=>londonPhysicalCoordinateMatrix μ (fun t=>(u a.1 t).1)
        (χ a) (london_local_coordinate_measurable b ell a) (hEllPos a.1).le
        (london_local_coordinate_bound b ell (fun s=>(hEllPos s).le) a)
      let T:=londonHessianTensor (fun x k=>⟪b k,x⟫_ℝ) y
      let K:=londonModeDipoleKernel (fun i:Σs:S,I s=>i.1) T (fun i k=>D (i.1,k) (some i.2) none)
      (∑i:Σs:S,I s,∑j:Σs:S,I s,(K i j)^2/(a i.1 i.2+a j.1 j.2))≤
        (londonActualCanonicalC6 μ hDim b e₀ he₀+ε)*(∑s:S,∑t:S,if s=t then 0 else (dist (y s) (y t)^6)⁻¹):=by
  obtain ⟨L₀,η,hL₀,hη,hResponse⟩:=actual_london_uniform_local_C6_response μ hDim b ε hε
  let β:=min (η/4) (min (1/64:ℝ) (η^2/1024))
  have hβ:0<β:=lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hβ1:β≤η/4:=min_le_left _ _
  have hβ2:β≤1/64:=(min_le_right _ _).trans (min_le_left _ _)
  have hβ3:β≤η^2/1024:=(min_le_right _ _).trans (min_le_right _ _)
  refine ⟨L₀,β,hL₀,hβ,?_⟩
  intro S _ _ I _ _ y ell hEll hEllPos hSep u hSupp hEven hParity hMoment a ha hOrtho W hW d hd hdB hWB e he hDiag χ D T K
  let C6:=londonActualCanonicalC6 μ hDim b e₀ he₀
  have hE:∀s,0<ell s:=fun s=>hL₀.trans_le (hEll s)
  have hPair(s t:S)(hst:s≠t):(∑i:I s,∑j:I t,(K ⟨s,i⟩ ⟨t,j⟩)^2/(a s i+a t j))≤
    (C6+ε)*(dist (y s) (y t)^6)⁻¹:=by
    let dir:=‖y s-y t‖⁻¹•(y s-y t)
    have hdist:0<‖y s-y t‖:=by simpa [dist_eq_norm] using hSep s t hst
    have hdir:‖dir‖=1:=by
      unfold dir
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hdist.le),inv_mul_cancel₀ hdist.ne']
    obtain ⟨hY,hYdiff⟩:=actual_london_local_pair_source_L2 μ hDim dir hdir (u s none) (u t none)
      (hE s).le (hE t).le (hSupp s none) (hSupp t none) hβ.le (hMoment s) (hMoment t)
    let Y:=hY.toLp (londonLocalPairDipoleSource μ dir (u s none) (u t none))
    have hYClose:‖Y-londonC6SourceLp μ hDim dir hdir‖≤η:=by
      have H:32*β*(2*β+9)≤η^2:=by
        have H1:=mul_le_mul_of_nonneg_left (show 2*β+9≤11 by linarith) (show 0≤32*β by positivity)
        linarith only [H1,hβ3,sq_nonneg η]
      have HH:=hYdiff.trans H
      nlinarith only [HH,norm_nonneg (Y-londonC6SourceLp μ hDim dir hdir),hη.le]
    let Wpair:=fun p:E×E=>W s p.1+W t p.2+e s+e t
    have hWpair:Measurable Wpair:=((hW s).comp measurable_fst).add ((hW t).comp measurable_snd) |>.add measurable_const |>.add measurable_const
    let δ:=4*β
    have hδ:0≤δ:=by unfold δ;positivity
    have hδs:δ<1/4:=by unfold δ;linarith
    have hδη:δ≤η:=by unfold δ;linarith
    have hWM(p:E×E):|Wpair p|≤δ:=by
      unfold Wpair δ
      have Hs:=hWB s p.1;have Ht:=hWB t p.2
      have Hes:=abs_le.mp (he s);have Het:=abs_le.mp (he t)
      exact abs_le.mpr ⟨by linarith [Hs.1,Ht.1,Hes.1,Het.1,hβ.le],by linarith [Hs.2,Ht.2,Hes.2,Het.2,hdB s,hdB t]⟩
    obtain ⟨X,hX,hEq,hResp⟩:=hResponse (ell s) (ell t) (hEll s) (hEll t) dir hdir Wpair hWpair δ hδ hδη hWM Y hYClose
    have H:=actual_london_dependent_dipole_pair_trace μ I hDim b y ell hE u hSupp hEven hParity a ha hOrtho W hW d hd hWB e hDiag
      s t hst (hSep s t hst) hδ hδs hWM hY X hX hEq
    have hC:=actual_london_canonical_C6_orientation μ hDim b dir e₀ hdir he₀
    change |⟪Y,londonEnergyL2Embedding X⟫_ℝ-londonActualCanonicalC6 μ hDim b dir hdir|<ε at hResp
    rw [hC] at hResp
    have Hresp:⟪Y,londonEnergyL2Embedding X⟫_ℝ≤C6+ε:=by unfold C6;linarith only [abs_lt.mp hResp]
    exact H.trans ((mul_le_mul_of_nonneg_left Hresp (inv_nonneg.mpr (by positivity))).trans_eq (mul_comm _ _))
  have hZero(s:S)(i j:I s):K ⟨s,i⟩ ⟨s,j⟩=0:=by
    unfold K londonModeDipoleKernel T londonHessianTensor
    simp
  rw [Fintype.sum_sigma]
  simp_rw [Fintype.sum_sigma]
  have H(s:S):(∑i:I s,∑t:S,∑j:I t,(K ⟨s,i⟩ ⟨t,j⟩)^2/(a s i+a t j))≤
      (C6+ε)*(∑t:S,if s=t then 0 else (dist (y s) (y t)^6)⁻¹):=by
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_le_sum;intro t _
    by_cases h:s=t
    · subst t
      simp [hZero]
    · rw [if_neg h]
      exact hPair s t h
  change _≤(C6+ε)*_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum;intro s _
  exact H s

#print axioms actual_london_uniform_dependent_dipole_trace
end
end LondonLower
