import ASEP1DWeakEndpointFactorAny
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 5000000
theorem lineWeakEndpoint_strongGradient {ι:Type*} (l:Filter ι) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (b:LineL2 ρ hρ hρ1)
    (F:ℕ→ℕ→LineCylinderSpace) (U V:ℕ→LineL2 ρ hρ hρ1) (J:ℕ→LineJumpL2 ρ hρ hρ1 S)
    (j₀:LineJumpL2 ρ hρ hρ1 S) (χ:NNReal→LinePathL2 S ρ hρ hρ1 p hp)
    (hF:∀n,Tendsto (fun k=>(lineCylinderToLp ρ hρ hρ1 (F n k),lineCylinderToLp ρ hρ hρ1 (lineGeneratorLinear true S hS p hp L hL hZ (F n k)))) atTop (𝓝 (U n,V n)))
    (hG:∀n,Tendsto (fun k=>lineJumpVector true ρ hρ hρ1 S hS p L hZ (F n k)) atTop (𝓝 (J n)))
    (hV:∀w,Tendsto (fun n=>inner ℝ w (V n)) atTop (𝓝 (inner ℝ w (-b))))
    (hJ:∀w,Tendsto (fun n=>inner ℝ w (J n)) atTop (𝓝 (inner ℝ w j₀)))
    (hχ:∀T:NNReal,∀w,Tendsto (fun n=>inner ℝ w
      (lineObservedPullback true S hS ρ hρ hρ1 p hp hpos T (U n)-lineObservedPullback true S hS ρ hρ hρ1 p hp hpos 0 (U n))) atTop (𝓝 (inner ℝ w (χ T))))
    (hSub:Tendsto (fun T:NNReal=>‖χ T‖/Real.sqrt (T:ℝ)) atTop (𝓝 0))
    (lam:ι→ℝ) (u:ι→LineL2 ρ hρ hρ1) (j:ι→LineJumpL2 ρ hρ hρ1 S) (G:ι→ℕ→LineCylinderSpace)
    (hLam:∀i,0<lam i) (hLam0:Tendsto lam l (𝓝 0)) (hMass:Tendsto (fun i=>Real.sqrt (lam i)*‖u i‖) l (𝓝 0))
    (hGF:∀i,Tendsto (fun k=>(lineCylinderToLp ρ hρ hρ1 (G i k),lineCylinderToLp ρ hρ hρ1 (lineGeneratorLinear true S hS p hp L hL hZ (G i k)))) atTop (𝓝 (u i,lam i•u i-b)))
    (hGJ:∀i,Tendsto (fun k=>lineJumpVector true ρ hρ hρ1 S hS p L hZ (G i k)) atTop (𝓝 (j i))):
    Tendsto j l (𝓝 j₀):=by
  let A:=lineJumpLinear true ρ hρ hρ1 S hS p L hZ
  let Q:=(LinearMap.range A).topologicalClosure
  have hQ:IsClosed (Q:Set (LineJumpL2 ρ hρ hρ1 S)):=(LinearMap.range A).isClosed_topologicalClosure
  have hJQ(n:ℕ):J n∈Q:=hQ.mem_of_tendsto (hG n) (Eventually.of_forall (fun k=>(LinearMap.range A).le_topologicalClosure (LinearMap.mem_range.mpr ⟨F n k,rfl⟩)))
  have hj₀:j₀∈Q:=hilbertWeakLimit_memClosed Q hQ J j₀ hJQ hJ
  have hjQ(i:ι):j i∈Q:=hQ.mem_of_tendsto (hGJ i) (Eventually.of_forall (fun k=>(LinearMap.range A).le_topologicalClosure (LinearMap.mem_range.mpr ⟨G i k,rfl⟩)))
  let T:=fun i=>((lam i)⁻¹).toNNReal
  have hT(i:ι):0<(T i:ℝ):=by change 0<(((lam i)⁻¹).toNNReal:ℝ);rw [Real.coe_toNNReal _ (inv_nonneg.mpr (hLam i).le)];exact inv_pos.mpr (hLam i)
  have hT0:Tendsto T l atTop:=by
    have H:Tendsto (fun i=>(lam i)⁻¹) l atTop:=tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hLam0,Eventually.of_forall (fun i=>hLam i)⟩)
    apply tendsto_atTop.2
    intro a
    filter_upwards [(tendsto_atTop.1 H) (a:ℝ)] with i hi
    change a≤((lam i)⁻¹).toNNReal
    exact_mod_cast (show (a:ℝ)≤(((lam i)⁻¹).toNNReal:ℝ) by rw [Real.coe_toNNReal _ (inv_nonneg.mpr (hLam i).le)];exact hi)
  have hD(i:ι):‖j i-j₀‖≤3*(Real.sqrt (lam i)*‖u i‖)+‖χ (T i)‖/Real.sqrt (T i:ℝ):=by
    let t:=T i
    let P:=lineObservedPullback true S hS ρ hρ hρ1 p hp hpos t
    let P0:=lineObservedPullback true S hS ρ hρ hρ1 p hp hpos 0
    obtain ⟨K,I,hKB,hIB,hK,hI,hE⟩:=lineGraphEndpoint_boundedFactorizationExactBoth true S hS ρ hρ hρ1 p hp hpos L hL hZ t
    have hE₀:χ t=K j₀+I (-b):=lineWeakEndpoint_factorAny true S hS ρ hρ hρ1 p hp hpos L hL hZ t F U V J (-b) j₀ (χ t) hF hG hV hJ (hχ t) K I hE
    have hE₁:P (u i)-P0 (u i)=K (j i)+I (lam i•u i-b):=hE (G i) (u i) _ (j i) (hGF i) (hGJ i)
    rw [map_neg] at hE₀
    rw [map_sub,map_smul] at hE₁
    have he:K (j i-j₀)=(P (u i)-P0 (u i))-lam i•I (u i)-χ t:=by rw [map_sub,hE₁,hE₀];abel
    have hP:‖P (u i)-P0 (u i)‖≤2*‖u i‖:=by
      refine (norm_sub_le _ _).trans ?_
      rw [LinearIsometry.norm_map,LinearIsometry.norm_map,two_mul]
    have hIu:‖lam i•I (u i)‖≤‖u i‖:=by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hLam i)]
      refine (mul_le_mul_of_nonneg_left (hIB (u i)) (hLam i).le).trans ?_
      change lam i*((t:ℝ)*‖u i‖)≤_
      have ht':(t:ℝ)=(lam i)⁻¹:=Real.coe_toNNReal _ (inv_nonneg.mpr (hLam i).le)
      rw [ht',←mul_assoc,mul_inv_cancel₀ (hLam i).ne',one_mul]
    have hK' := lineJumpRange_isometry true S hS ρ hρ hρ1 p hp hpos L hL hZ t K hK (j i-j₀) (Q.sub_mem (hjQ i) hj₀)
    have hBound:Real.sqrt (t:ℝ)*‖j i-j₀‖≤3*‖u i‖+‖χ t‖:=by
      rw [←hK',he]
      exact (norm_sub_le _ _).trans (add_le_add_right ((norm_sub_le _ _).trans (by linarith only [hP,hIu])) _)
    have ht':(t:ℝ)=(lam i)⁻¹:=Real.coe_toNNReal _ (inv_nonneg.mpr (hLam i).le)
    have hInv:Real.sqrt (t:ℝ)*Real.sqrt (lam i)=1:=by
      rw [ht',←Real.sqrt_mul (inv_nonneg.mpr (hLam i).le),inv_mul_cancel₀ (hLam i).ne',Real.sqrt_one]
    have hSqrt:0<Real.sqrt (t:ℝ):=Real.sqrt_pos.2 (hT i)
    have H:‖j i-j₀‖≤(3*‖u i‖+‖χ t‖)/Real.sqrt (t:ℝ):=(le_div_iff₀ hSqrt).mpr (by rwa [mul_comm])
    refine H.trans ?_
    rw [add_div]
    have eq:(Real.sqrt (t:ℝ))⁻¹=Real.sqrt (lam i):=(inv_eq_of_mul_eq_one_right hInv)
    rw [div_eq_mul_inv (3*‖u i‖),eq]
    ring_nf
    exact le_rfl
  have hR:Tendsto (fun i=>3*(Real.sqrt (lam i)*‖u i‖)+‖χ (T i)‖/Real.sqrt (T i:ℝ)) l (𝓝 0):=by
    simpa using ((tendsto_const_nhds (x:=(3:ℝ))).mul hMass).add (hSub.comp hT0)
  have hNorm:Tendsto (fun i=>‖j i-j₀‖) l (𝓝 0):=squeeze_zero (fun i=>norm_nonneg _) hD hR
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hNorm
#print axioms lineWeakEndpoint_strongGradient
end
end ASEP1D
