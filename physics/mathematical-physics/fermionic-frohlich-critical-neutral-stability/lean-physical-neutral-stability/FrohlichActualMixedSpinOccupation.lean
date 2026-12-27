import FrohlichActualPauliOccupation

noncomputable section
set_option maxHeartbeats 1100000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {κ E : Type*} [Fintype κ] [DecidableEq κ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def actualOrbitalMarginal (i:κ)(g:PhysSpace→ℝ)(u:(κ→PhysSpace)→E)(t:{j:κ//j≠i}→PhysSpace):E :=
  ∫ y, g y • u ((splitOne i).symm (y,t))

theorem actual_orbital_marginal_continuous (i:κ)(g:PhysSpace→ℝ)(u:(κ→PhysSpace)→E)
    (hg:Continuous g)(hgc:HasCompactSupport g)(hu:Continuous u)(huc:HasCompactSupport u):
    Continuous (actualOrbitalMarginal i g u):=by
  have hchart:Continuous (fun t:{j:κ//j≠i}→PhysSpace=>((0:PhysSpace),t)):=continuous_const.prodMk continuous_id
  have H:= (actual_orbital_amplitude_continuous i g u hg hgc hu huc).comp
    ((coordinate_split_inv_continuous i).comp hchart)
  have he:(actualOrbitalAmplitude i g u ∘ (splitOne i).symm ∘
      fun t:{j:κ//j≠i}→PhysSpace=>((0:PhysSpace),t))=actualOrbitalMarginal i g u:=by
    funext t
    exact coordinate_orbital_amplitude_split i g u (0,t)
  rwa [he] at H

theorem actual_orbital_marginal_compact (i:κ)(g:PhysSpace→ℝ)(u:(κ→PhysSpace)→E)
    (huc:HasCompactSupport u):
    HasCompactSupport (actualOrbitalMarginal i g u):=by
  apply HasCompactSupport.of_support_subset_isCompact
    (huc.isCompact.image (continuous_snd.comp (coordinate_split_continuous i)))
  intro t ht
  by_contra hn
  have hzero(y:PhysSpace):u ((splitOne i).symm (y,t))=0:=by
    by_contra h
    exact hn ⟨_,subset_tsupport u h,by simp⟩
  exact ht (by simp [actualOrbitalMarginal,hzero])

theorem actual_orbital_projection_mass (i:κ)(g:PhysSpace→ℝ)(u:(κ→PhysSpace)→E)
    (hg:Continuous g)(hgc:HasCompactSupport g)(hu:Continuous u)(huc:HasCompactSupport u):
    (∫ X,‖actualOrbitalProjection i g u X‖^2 ∂particleVolume κ)=
    (∫ y,g y^2)*(∫ t,‖actualOrbitalMarginal i g u t‖^2 ∂particleVolume {j:κ//j≠i}):=by
  let f:=fun X=>‖actualOrbitalProjection i g u X‖^2
  let hs:= (splitOne_volume i).symm (splitOne i)
  have H:=hs.integral_comp (splitOne i).symm.measurableEmbedding f
  rw [←H]
  have he(p:PhysSpace×({j:κ//j≠i}→PhysSpace)):
      f ((splitOne i).symm p)=g p.1^2*‖actualOrbitalMarginal i g u p.2‖^2:=by
    simp [f,actualOrbitalProjection,splitOne_symm_first,coordinate_orbital_amplitude_split,actualOrbitalMarginal,
      norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  simp_rw [he]
  exact integral_prod_mul (fun y:PhysSpace=>g y^2) (fun t:{j:κ//j≠i}→PhysSpace=>‖actualOrbitalMarginal i g u t‖^2)

theorem actual_orbital_marginal_scale (i:κ)(g:PhysSpace→ℝ)(u:(κ→PhysSpace)→E)
    (c:ℝ)(t:{j:κ//j≠i}→PhysSpace):
    actualOrbitalMarginal i (fun y=>c*g y) u t=c•actualOrbitalMarginal i g u t:=by
  unfold actualOrbitalMarginal
  simp_rw [mul_smul,integral_smul]

theorem actual_pauli_orbital_marginal_bound (s:Finset κ)(g:PhysSpace→ℝ)(u:(κ→PhysSpace)→E)
    (hg:Continuous g)(hgc:HasCompactSupport g)(hn:0<∫ y,g y^2)
    (hu:Continuous u)(huc:HasCompactSupport u)
    (hanti:∀ i∈s,∀ j∈s,i≠j→∀ X,u (X∘Equiv.swap i j)=-u X):
    (∑ i∈s,∫ t,‖actualOrbitalMarginal i g u t‖^2 ∂particleVolume {j:κ//j≠i})
      ≤ (∫ y,g y^2)*(∫ X,‖u X‖^2 ∂particleVolume κ) := by
  let c:ℝ:=(√(∫ y,g y^2))⁻¹
  let v:=fun y=>c*g y
  have hvc:HasCompactSupport v:=by
    change HasCompactSupport (c • g)
    exact hgc.smul_left
  have hV:Continuous v:=continuous_const.mul hg
  have hcn:c^2=(∫ y,g y^2)⁻¹:=by unfold c;rw [inv_pow,Real.sq_sqrt hn.le]
  have hv:∫ y,v y^2=1:=by
    simp_rw [v,mul_pow,integral_const_mul,hcn,inv_mul_cancel₀ hn.ne']
  have H:=actual_pauli_one_orbital s v u hV hvc hv hu huc hanti
  simp_rw [actual_orbital_projection_mass _ v u hV hvc hu huc,hv,one_mul] at H
  simp_rw [v,actual_orbital_marginal_scale,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,integral_const_mul,←Finset.mul_sum,hcn] at H
  have H2:=mul_le_mul_of_nonneg_left H hn.le
  rwa [←mul_assoc,mul_inv_cancel₀ hn.ne',one_mul] at H2

/-! Now read all real spin components in the actual ancillary L² space.
The bound sums over q physical colours, not over ancillary components. -/
variable {S:Type*}[Fintype S]

theorem actual_spin_readout_mass {n:ℕ}(a:Lp (EuclideanSpace ℝ S) 2 (ν n)):
    ‖a‖^2=∑ s:S,‖spinComponentCLM s a‖^2:=by
  have ha:(Lp.memLp a).toLp (fun t=>a t)=a:=by
    apply Lp.ext;exact (Lp.memLp a).coeFn_toLp
  have h0:‖a‖^2=∫ t,‖a t‖^2 ∂ν n:=by
    have H:=lp_sq_norm_actual_integral (fun t=>a t) (Lp.memLp a)
    rwa [ha] at H
  have h1(s:S):‖spinComponentCLM s a‖^2=∫ t,‖a t s‖^2 ∂ν n:=by
    let v:=spinComponentCLM s a
    have hv:(Lp.memLp v).toLp (fun t=>v t)=v:=by apply Lp.ext;exact (Lp.memLp v).coeFn_toLp
    calc
      _=∫ t,‖v t‖^2 ∂ν n:=by
        have H:=lp_sq_norm_actual_integral (fun t=>v t) (Lp.memLp v)
        rwa [hv] at H
      _=_:=by
        apply integral_congr_ae
        filter_upwards [ContinuousLinearMap.coeFn_compLpL (EuclideanSpace.proj s : EuclideanSpace ℝ S→L[ℝ]ℝ) a] with t ht
        change v t=a t s at ht
        rw [ht]
  rw [h0]
  simp_rw [h1,EuclideanSpace.norm_sq_eq]
  rw [integral_finset_sum]
  intro s _
  have hs: MemLp (fun t=>(a t) s) 2 (ν n):=by
    apply (Lp.memLp (spinComponentCLM s a)).ae_eq
    exact ContinuousLinearMap.coeFn_compLpL (EuclideanSpace.proj s : EuclideanSpace ℝ S→L[ℝ]ℝ) a
  exact hs.integrable_norm_pow (by norm_num)

theorem actual_spin_component_marginal {n:ℕ}(s:S)(i:κ)(g:PhysSpace→ℝ)
    (u:(κ→PhysSpace)→Lp (EuclideanSpace ℝ S) 2 (ν n))
    (hg:Continuous g)(hgc:HasCompactSupport g)(hu:Continuous u)
    (t:{j:κ//j≠i}→PhysSpace):
    spinComponentCLM s (actualOrbitalMarginal i g u t)=
      actualOrbitalMarginal i g (fun X=>spinComponentCLM s (u X)) t:=by
  let L:=spinComponentCLM (n:=n) s
  have H:=actual_orbital_integrand_integrable i g u hg hgc hu ((splitOne i).symm (0,t))
  have hU:Integrable (fun y=>g y • u ((splitOne i).symm (y,t))) volume:=by
    simpa only [coordinate_update_split,MeasurableEquiv.apply_symm_apply] using H
  unfold actualOrbitalMarginal
  rw [←L.integral_comp_comm hU]
  simp only [map_smul]
  rfl

theorem actual_mixed_spin_orbital_bound {n q:ℕ}(labels:S→κ→Fin q)
    (u:(κ→PhysSpace)→Lp (EuclideanSpace ℝ S) 2 (ν n))
    (g:PhysSpace→ℝ)(hg:Continuous g)(hgc:HasCompactSupport g)(hn:0<∫ y,g y^2)
    (hu:Continuous u)(huc:HasCompactSupport u)(hf:MixedSpeciesFermionic labels u):
    (∑ i:κ,∫ t,‖actualOrbitalMarginal i g u t‖^2 ∂particleVolume {j:κ//j≠i})
      ≤ (q:ℝ)*(∫ y,g y^2)*(∫ X,‖u X‖^2 ∂particleVolume κ):=by
  let us:=fun s:S=>fun X:κ→PhysSpace=>spinComponentCLM s (u X)
  let M:=∫ y,g y^2
  have hc(s:S):Continuous (us s):=(spinComponentCLM s).continuous.comp hu
  have hk(s:S):HasCompactSupport (us s):=huc.comp_left (g:=spinComponentCLM s) (map_zero _)
  have hi(i:κ)(s:S):Integrable (fun t=>‖actualOrbitalMarginal i g (us s) t‖^2) (particleVolume {j:κ//j≠i}):=
    ((actual_orbital_marginal_continuous i g (us s) hg hgc (hc s) (hk s)).norm.pow 2).integrable_of_hasCompactSupport
      ((actual_orbital_marginal_compact i g (us s) (hk s)).norm.comp_left (g:=fun x:ℝ=>x^2) (by norm_num))
  have huI(s:S):Integrable (fun X=>‖us s X‖^2) (particleVolume κ):=
    ((hc s).norm.pow 2).integrable_of_hasCompactSupport
      ((hk s).norm.comp_left (g:=fun x:ℝ=>x^2) (by norm_num))
  have hmass:(∑ s:S,∫ X,‖us s X‖^2 ∂particleVolume κ)=∫ X,‖u X‖^2 ∂particleVolume κ:=by
    rw [←integral_finset_sum _ (fun s _=>huI s)]
    simp_rw [actual_spin_readout_mass (u _)]
    rfl
  have hsplit(i:κ):
      (∫ t,‖actualOrbitalMarginal i g u t‖^2 ∂particleVolume {j:κ//j≠i})=
      ∑ s:S,∫ t,‖actualOrbitalMarginal i g (us s) t‖^2 ∂particleVolume {j:κ//j≠i}:=by
    simp_rw [actual_spin_readout_mass,actual_spin_component_marginal _ _ _ _ hg hgc hu]
    change (∫ t,∑ s:S,‖actualOrbitalMarginal i g (us s) t‖^2 ∂particleVolume {j:κ//j≠i})=_
    exact integral_finset_sum _ (fun s _=>hi i s)
  simp_rw [hsplit]
  rw [Finset.sum_comm]
  have H(s:S): (∑ i:κ,∫ t,‖actualOrbitalMarginal i g (us s) t‖^2 ∂particleVolume {j:κ//j≠i})
      ≤ (q:ℝ)*M*(∫ X,‖us s X‖^2 ∂particleVolume κ):=by
    rw [←Finset.sum_fiberwise Finset.univ (labels s)]
    calc
      _≤∑ a:Fin q,M*(∫ X,‖us s X‖^2 ∂particleVolume κ):=by
        apply Finset.sum_le_sum
        intro a _
        apply actual_pauli_orbital_marginal_bound _ g (us s) hg hgc hn (hc s) (hk s)
        intro i hi j hj hij X
        have hi' := (Finset.mem_filter.mp hi).2
        have hj' := (Finset.mem_filter.mp hj).2
        exact hf s X i j hij (hi'.trans hj'.symm)
      _=_:=by simp [mul_assoc]
  calc
    _≤∑ s:S,(q:ℝ)*M*(∫ X,‖us s X‖^2 ∂particleVolume κ):=Finset.sum_le_sum (fun s _=>H s)
    _=_:=by rw [←Finset.mul_sum,hmass]

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_pauli_orbital_marginal_bound
#print axioms NeutralFrohlichFock.actual_mixed_spin_orbital_bound
