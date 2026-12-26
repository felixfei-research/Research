import LondonActualDipoleModeSourceIdentity
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 25000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*} [Fintype S] [DecidableEq S]
variable (I:S→Type*) [∀s,Fintype (I s)] [∀s,DecidableEq (I s)]

/-- The actual dependent physical Fock kernel trace on a pair of
local Galerkin populations is bounded by the true localized C6 inverse
response. Even excited modes vanish exactly; all odd modes are
genuine shifted form eigenmodes from their actual one-body forms. -/
theorem actual_london_dependent_dipole_pair_trace (hDim:Module.finrank ℝ E=3)
    (b:OrthonormalBasis (Fin 3) ℝ E)(y:S→E)(ell:S→ℝ)(hEll:∀s,0<ell s)
    (u:(s:S)→Option (I s)→LondonAtomicH1Graph μ)
    (hSupp:∀s i,u s i∈londonAtomicDirichlet μ (ell s))
    (hEven:∀s,londonAtomicReflection μ (u s none)=u s none)
    (hParity:∀s i,londonAtomicReflection μ (u s (some i))=u s (some i) ∨
      londonAtomicReflection μ (u s (some i))= -(u s (some i)))
    (a:(s:S)→I s→ℝ)(ha:∀s i,0<a s i)
    (hOrtho:∀s i j,⟪(u s i).1,(u s j).1⟫_ℝ=if i=j then 1 else 0)
    (W:S→E→ℝ)(hW:∀s,Measurable (W s))(d:S→ℝ)(hd:∀s,0≤d s)
    (hWB:∀s x,0≤W s x ∧ W s x≤d s)
    (e:S→ℝ)
    (hDiag:∀s i j,londonNeutralBilinear μ (W s) (hW s) (hd s) (hWB s) (u s i) (u s j)-
      e s*⟪(u s i).1,(u s j).1⟫_ℝ=if i=j then i.elim 0 (a s) else 0)
    (s t:S)(hst:s≠t)(hr:0<dist (y s) (y t))
    {δ:ℝ}(hδ:0≤δ)(hSmall:δ<1/4)(hWM:∀p:E×E,|W s p.1+W t p.2+e s+e t|≤δ)
    (hD:MemLp (londonLocalPairDipoleSource μ (‖y s-y t‖⁻¹•(y s-y t)) (u s none) (u t none)) 2 (μ.prod μ))
    (x:LondonOddH μ hDim b)(hx:x∈londonOddDirichletSubspace μ hDim b (ell s) (ell t))
    (hEq:∀z:LondonOddH μ hDim b,z∈londonOddDirichletSubspace μ hDim b (ell s) (ell t)→
      ⟪x,z⟫_ℝ-(∫p:E×E,(W s p.1+W t p.2+e s+e t)*(londonEnergyL2Embedding x) p*(londonEnergyL2Embedding z) p ∂μ.prod μ)=
        ⟪hD.toLp _,londonEnergyL2Embedding z⟫_ℝ):
    let χ:=londonLocalCoordinate b ell
    let D:=fun a:S×Fin 3=>londonPhysicalCoordinateMatrix μ (fun t=>(u a.1 t).1)
      (χ a) (london_local_coordinate_measurable b ell a) (hEll a.1).le (london_local_coordinate_bound b ell (fun s=>(hEll s).le) a)
    let T:=londonHessianTensor (fun x k=>⟪b k,x⟫_ℝ) y
    let K:=londonModeDipoleKernel (fun i:Σs:S,I s=>i.1) T (fun i k=>D (i.1,k) (some i.2) none)
    (∑i:I s,∑j:I t,(K ⟨s,i⟩ ⟨t,j⟩)^2/(a s i+a t j))≤
      (dist (y s) (y t)^6)⁻¹*⟪hD.toLp _,londonEnergyL2Embedding x⟫_ℝ:=by
  classical
  intro χ D T K
  let P:=fun s:S=>{i:I s // londonAtomicReflection μ (u s (some i))= -(u s (some i))}
  letI (s:S):Fintype (P s):=Fintype.ofFinite _
  let dK:=fun (i:I s) (j:I t)=>(K ⟨s,i⟩ ⟨t,j⟩)^2/(a s i+a t j)
  have hD0(s:S)(i:I s)(hi:londonAtomicReflection μ (u s (some i))=u s (some i))(k:Fin 3):
      D (s,k) (some i) none=0:=by
    unfold D londonPhysicalCoordinateMatrix
    rw [real_inner_comm]
    exact actual_london_local_dipole_even_vanish μ b ell (fun s=>(hEll s).le) (s,k) (u s none) (u s (some i)) (hEven s) hi
  have hKs(i:I s)(hi:¬londonAtomicReflection μ (u s (some i))= -(u s (some i)))(j:I t):K ⟨s,i⟩ ⟨t,j⟩=0:=by
    have H:∀k,D (s,k) (some i) none=0:=hD0 s i ((hParity s i).resolve_right hi)
    unfold K londonModeDipoleKernel
    simp only [H,zero_mul,Finset.sum_const_zero]
  have hKt(i:I s)(j:I t)(hj:¬londonAtomicReflection μ (u t (some j))= -(u t (some j))):K ⟨s,i⟩ ⟨t,j⟩=0:=by
    have H:∀k,D (t,k) (some j) none=0:=hD0 t j ((hParity t j).resolve_right hj)
    unfold K londonModeDipoleKernel
    simp only [H,mul_zero,Finset.sum_const_zero]
  have hS:(∑i:I s,∑j:I t,dK i j)=∑i:P s,∑j:P t,dK i.val j.val:=by
    calc
      _=∑i∈Finset.univ.filter (fun i:I s=>londonAtomicReflection μ (u s (some i))= -(u s (some i))),∑j:I t,dK i j:=by
        symm
        apply Finset.sum_filter_of_ne;intro i _ hi
        by_contra h
        apply hi
        unfold dK
        simp only [hKs i h,zero_pow (by norm_num:2≠0),zero_div,Finset.sum_const_zero]
      _=∑i:P s,∑j:I t,dK i.val j:=Finset.sum_subtype _ (fun i=>by simp [P]) _
      _=_:=by
        apply Finset.sum_congr rfl;intro i _
        calc
          _=∑j∈Finset.univ.filter (fun j:I t=>londonAtomicReflection μ (u t (some j))= -(u t (some j))),dK i.val j:=by
            symm
            apply Finset.sum_filter_of_ne;intro j _ hj
            by_contra h
            apply hj
            unfold dK
            simp [hKt i.val j h]
          _=_:=Finset.sum_subtype _ (fun j=>by simp [P]) _
  have hOrS(i j:P s):⟪(u s (some i.val)).1,(u s (some j.val)).1⟫_ℝ=if i=j then 1 else 0:=by
    rw [hOrtho]
    by_cases H:i=j
    · subst j;simp
    · have H':i.val≠j.val:=fun h=>H (Subtype.ext h)
      simp [H,H']
  have hOrT(i j:P t):⟪(u t (some i.val)).1,(u t (some j.val)).1⟫_ℝ=if i=j then 1 else 0:=by
    rw [hOrtho]
    by_cases H:i=j
    · subst j;simp
    · have H':i.val≠j.val:=fun h=>H (Subtype.ext h)
      simp [H,H']
  have hQS(i j:P s):londonNeutralBilinear μ (W s) (hW s) (hd s) (hWB s) (u s (some i.val)) (u s (some j.val))-
      e s*⟪(u s (some i.val)).1,(u s (some j.val)).1⟫_ℝ=if i=j then a s i.val else 0:=by
    rw [hDiag]
    by_cases H:i=j
    · subst j;simp
    · have H':i.val≠j.val:=fun h=>H (Subtype.ext h)
      simp [H,H']
  have hQT(i j:P t):londonNeutralBilinear μ (W t) (hW t) (hd t) (hWB t) (u t (some i.val)) (u t (some j.val))-
      e t*⟪(u t (some i.val)).1,(u t (some j.val)).1⟫_ℝ=if i=j then a t i.val else 0:=by
    rw [hDiag]
    by_cases H:i=j
    · subst j;simp
    · have H':i.val≠j.val:=fun h=>H (Subtype.ext h)
      simp [H,H']
  have hTrace:=actual_london_odd_galerkin_dipole_trace μ hDim b (ell s) (ell t) (hEll s) (hEll t)
    (W s) (W t) (hW s) (hW t) (hd s) (hd t) (hWB s) (hWB t) (e s) (e t)
    (fun i:P s=>u s (some i.val)) (fun j:P t=>u t (some j.val))
    (fun i=>⟨hSupp s _,i.property⟩) (fun j=>⟨hSupp t _,j.property⟩)
    (fun i:P s=>a s i.val) (fun j:P t=>a t j.val) (fun i=>ha s _) (fun j=>ha t _)
    hOrS hOrT hQS hQT hδ hSmall hWM (hD.toLp _) x hx hEq
  have hId(i:I s)(j:I t):K ⟨s,i⟩ ⟨t,j⟩=(dist (y s) (y t)^3)⁻¹*
    ⟪hD.toLp _,londonL2Tensor μ (u s (some i)).1 (u t (some j)).1⟫_ℝ:=
    actual_london_dipole_mode_source_identity μ I b y ell (fun s=>(hEll s).le) u (fun s=>hSupp s none) s t hst hr i j hD
  change (∑i:I s,∑j:I t,dK i j)≤_
  rw [hS]
  unfold dK
  simp_rw [hId,mul_pow,show ((dist (y s) (y t)^3)⁻¹)^2=(dist (y s) (y t)^6)⁻¹ by rw [←inv_pow,←inv_pow,←pow_mul],
    mul_div_assoc,←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hTrace (inv_nonneg.mpr (by positivity))

#print axioms actual_london_dependent_dipole_pair_trace
end
end LondonLower
