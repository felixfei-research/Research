import FrohlichActualScaledOccupation
noncomputable section
set_option maxHeartbeats 650000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace Interval
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {κ E:Type*}[Fintype κ][DecidableEq κ]
  [NormedAddCommGroup E][InnerProductSpace ℝ E][CompleteSpace E]

def actualSlice (u:(κ→PhysSpace)→E)(i:κ)(x:PhysSpace)(t:{j:κ//j≠i}→PhysSpace):E:=
  u ((splitOne i).symm (x,t))

theorem actual_slice_continuous (u:(κ→PhysSpace)→E)(hu:Continuous u)(i:κ)(x:PhysSpace):
    Continuous (actualSlice u i x):=
  hu.comp ((coordinate_split_inv_continuous i).comp (continuous_const.prodMk continuous_id))

theorem actual_slice_compact (u:(κ→PhysSpace)→E)(hc:HasCompactSupport u)(i:κ)(x:PhysSpace):
    HasCompactSupport (actualSlice u i x):=by
  let K:=(fun X:κ→PhysSpace=>(splitOne i X).2) '' tsupport u
  have hK:IsCompact K:=hc.isCompact.image (continuous_snd.comp (coordinate_split_continuous i))
  apply HasCompactSupport.of_support_subset_isCompact hK
  intro t ht
  exact ⟨(splitOne i).symm (x,t),subset_tsupport _ ht,by simp⟩

def actualSliceMass (u:(κ→PhysSpace)→E)(i:κ)(x:PhysSpace):ℝ:=
  ∫ t,‖actualSlice u i x t‖^2 ∂particleVolume {j:κ//j≠i}

theorem actual_slice_mass_nonneg (u:(κ→PhysSpace)→E)(i:κ)(x:PhysSpace):0≤actualSliceMass u i x:=
  integral_nonneg (fun _=>sq_nonneg _)

theorem actual_slice_mass_triangle (u v:(κ→PhysSpace)→E)(hu:Continuous u)(hv:Continuous v)
    (huc:HasCompactSupport u)(hvc:HasCompactSupport v)(i:κ)(x:PhysSpace):
    Real.sqrt (actualSliceMass (u+v) i x)≤Real.sqrt (actualSliceMass u i x)+Real.sqrt (actualSliceMass v i x):=by
  let μ:=particleVolume {j:κ//j≠i}
  let f:=actualSlice u i x
  let g:=actualSlice v i x
  have hf:MemLp f 2 μ:=(actual_slice_continuous u hu i x).memLp_of_hasCompactSupport (actual_slice_compact u huc i x)
  have hg:MemLp g 2 μ:=(actual_slice_continuous v hv i x).memLp_of_hasCompactSupport (actual_slice_compact v hvc i x)
  let U:Lp E 2 μ:=hf.toLp f
  let V:Lp E 2 μ:=hg.toLp g
  have hUV:(hf.add hg).toLp (f+g)=U+V:=by
    apply Lp.ext
    filter_upwards [ (hf.add hg).coeFn_toLp,hf.coeFn_toLp,hg.coeFn_toLp,Lp.coeFn_add U V] with t h0 h1 h2 h3
    rw [h0,h3]
    change U t=f t at h1
    change V t=g t at h2
    simp only [Pi.add_apply,h1,h2]
  have hs:‖U‖^2=actualSliceMass u i x:=lp_sq_norm_actual_integral f hf
  have ht:‖V‖^2=actualSliceMass v i x:=lp_sq_norm_actual_integral g hg
  have hst:‖U+V‖^2=actualSliceMass (u+v) i x:=by
    have H:=lp_sq_norm_actual_integral (f+g) (hf.add hg)
    rw [hUV] at H
    exact H
  rw [←hs,←ht,←hst,Real.sqrt_sq_eq_abs,Real.sqrt_sq_eq_abs,Real.sqrt_sq_eq_abs,
    abs_of_nonneg (norm_nonneg _),abs_of_nonneg (norm_nonneg _),abs_of_nonneg (norm_nonneg _)]
  exact norm_add_le U V

def actualLTLowDensity (u:(κ→PhysSpace)→E)(r:ℝ)(x:PhysSpace):ℝ:=
  ∑ i:κ,actualSliceMass (actualLTAverage u i r) i x

def actualLTHighDensity (u:(κ→PhysSpace)→E)(r:ℝ)(x:PhysSpace):ℝ:=
  ∑ i:κ,actualSliceMass (actualLTHigh u i r) i x

theorem actual_density_triangle (u:(κ→PhysSpace)→E)(hu:Continuous u)(hc:HasCompactSupport u)
    (r:ℝ)(x:PhysSpace):
    Real.sqrt (ordinaryParticleDensity u x)≤
      Real.sqrt (actualLTLowDensity u r x)+Real.sqrt (actualLTHighDensity u r x):=by
  let a:=fun i:κ=>actualSliceMass (actualLTAverage u i r) i x
  let b:=fun i:κ=>actualSliceMass (actualLTHigh u i r) i x
  let c:=fun i:κ=>actualSliceMass u i x
  have ha(i:κ):0≤a i:=actual_slice_mass_nonneg _ _ _
  have hb(i:κ):0≤b i:=actual_slice_mass_nonneg _ _ _
  have hh(i:κ):Real.sqrt (c i)≤Real.sqrt (a i)+Real.sqrt (b i):=by
    have hA:Continuous (actualLTAverage u i r):=
      (actual_average_joint_continuous u hu hc i).comp (continuous_const.prodMk continuous_id)
    have hH:Continuous (actualLTHigh u i r):=
      (actual_high_joint_continuous u hu hc i).comp (continuous_const.prodMk continuous_id)
    have H:=actual_slice_mass_triangle _ _ hA hH (actual_average_compact u hc i r) (actual_high_compact u hc i r) i x
    have he:actualLTAverage u i r+actualLTHigh u i r=u:=by funext X; simp [actualLTHigh]
    rw [he] at H
    exact H
  have h1:(∑ i,c i)≤(∑ i,a i)+(∑ i,b i)+2*∑ i,Real.sqrt (a i)*Real.sqrt (b i):=by
    have H(i:κ):c i≤a i+b i+2*Real.sqrt (a i)*Real.sqrt (b i):=by
      have J:=pow_le_pow_left₀ (Real.sqrt_nonneg _) (hh i) 2
      rw [Real.sq_sqrt (actual_slice_mass_nonneg _ _ _)] at J
      nlinarith only [J,Real.sq_sqrt (ha i),Real.sq_sqrt (hb i)]
    have Hsum:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>H i)
    simp_rw [Finset.sum_add_distrib] at Hsum
    have he:(∑ i:κ,2 * Real.sqrt (a i) * Real.sqrt (b i))=2*∑ i,Real.sqrt (a i)*Real.sqrt (b i):=by simp_rw [mul_assoc,Finset.mul_sum]
    rw [he] at Hsum
    exact Hsum
  have h2:=Real.sum_sqrt_mul_sqrt_le Finset.univ ha hb
  have hA:0≤∑ i,a i:=Finset.sum_nonneg (fun i _=>ha i)
  have hB:0≤∑ i,b i:=Finset.sum_nonneg (fun i _=>hb i)
  have h3:(∑ i,c i)≤(Real.sqrt (∑ i,a i)+Real.sqrt (∑ i,b i))^2:=by
    nlinarith only [h1,h2,Real.sq_sqrt hA,Real.sq_sqrt hB]
  have H:=Real.sqrt_le_sqrt h3
  rw [Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at H
  exact H

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_slice_mass_triangle
#print axioms NeutralFrohlichFock.actual_density_triangle
