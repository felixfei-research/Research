import LondonActualL2TensorContinuity
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 25000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

def londonRawAtomicOdd (f:E→ℝ):E→ℝ:=(1/2:ℝ)•(f+(-1:ℝ)•(f∘(LinearIsometryEquiv.neg ℝ:E≃ₗᵢ[ℝ] E)))

lemma london_raw_atomic_odd_smooth (f:E→ℝ)(hf:ContDiff ℝ 1 f):ContDiff ℝ 1 (londonRawAtomicOdd f):=
  contDiff_const.smul (hf.add (contDiff_const.smul (hf.comp ((LinearIsometryEquiv.neg ℝ:E≃ₗᵢ[ℝ] E).contDiff))))

lemma london_raw_atomic_odd_odd (f:E→ℝ)(x:E):londonRawAtomicOdd f (-x)= -londonRawAtomicOdd f x:=by
  unfold londonRawAtomicOdd
  change (1/2:ℝ)*(f (-x)+(-1)*f (-(-x)))= -((1/2:ℝ)*(f x+(-1)*f (-x)))
  rw [neg_neg];ring

lemma london_raw_atomic_odd_support (f:E→ℝ)(r:ℝ)(hSupp:∀x:E,r≤‖x‖→f x=0):
    ∀x:E,r≤‖x‖→londonRawAtomicOdd f x=0:=by
  intro x hx
  unfold londonRawAtomicOdd
  change (1/2:ℝ)*(f x+(-1)*f (-x))=0
  rw [hSupp x hx,hSupp (-x) (by simpa using hx)]
  ring

lemma london_atomic_literal_reflection (f:E→ℝ)(hf:ContDiff ℝ 1 f)(hS:HasCompactSupport f)
    (hT:HasCompactSupport (f ∘ (LinearIsometryEquiv.neg ℝ:E≃ₗᵢ[ℝ] E))):
    londonAtomicReflection μ (londonAtomicLiteralGraph μ f hf hS)=
      londonAtomicLiteralGraph μ (f ∘ (LinearIsometryEquiv.neg ℝ:E≃ₗᵢ[ℝ] E)) (hf.comp (LinearIsometryEquiv.neg ℝ).contDiff) hT:=by
  let A:E≃ₗᵢ[ℝ] E:=LinearIsometryEquiv.neg ℝ
  let g:=f∘A
  have hg:ContDiff ℝ 1 g:=hf.comp A.contDiff
  have H:=london_atomic_rotate_graph_ae μ A (londonAtomicLiteralGraph μ f hf hS)
  have hFM:MemLp f 2 μ:=hf.continuous.memLp_of_hasCompactSupport hS
  have hFae:∀ᵐx:E ∂μ,(hFM.toLp f) (A x)=f (A x):=
    (london_orthogonal_haar_preserves μ A).quasiMeasurePreserving.ae hFM.coeFn_toLp
  have hGae:∀ᵐx:E ∂μ,((london_atomic_grad_memLp μ f hf hS).toLp _) (A x)=londonAtomicGradient f (A x):=
    (london_orthogonal_haar_preserves μ A).quasiMeasurePreserving.ae (london_atomic_grad_memLp μ f hf hS).coeFn_toLp
  apply Prod.ext
  · apply Lp.ext
    filter_upwards [H.1,hFae,(hg.continuous.memLp_of_hasCompactSupport hT).coeFn_toLp] with x hx hy hz
    change (londonAtomicRotateGraph μ A (londonAtomicLiteralGraph μ f hf hS)).1 x=((hg.continuous.memLp_of_hasCompactSupport hT).toLp _) x
    rw [hx,hz]
    exact hy
  · apply Lp.ext
    filter_upwards [H.2,hGae,(london_atomic_grad_memLp μ g hg hT).coeFn_toLp] with x hx hy hz
    change (londonAtomicRotateGraph μ A (londonAtomicLiteralGraph μ f hf hS)).2 x=((london_atomic_grad_memLp μ g hg hT).toLp _) x
    rw [hx,hz,london_atomic_gradient_rotation A f hf x]
    exact congrArg A.symm hy

lemma london_atomic_literal_odd_projection (f:E→ℝ)(hf:ContDiff ℝ 1 f)(hS:HasCompactSupport f)
    (hT:HasCompactSupport (f ∘ (LinearIsometryEquiv.neg ℝ:E≃ₗᵢ[ℝ] E)))
    (hO:HasCompactSupport (londonRawAtomicOdd f)):
      londonAtomicParityProjection μ true (londonAtomicLiteralGraph μ f hf hS)=
        londonAtomicLiteralGraph μ (londonRawAtomicOdd f) (london_raw_atomic_odd_smooth f hf) hO:=by
  let A:E≃ₗᵢ[ℝ] E:=LinearIsometryEquiv.neg ℝ
  let g:=f∘A
  have hg:ContDiff ℝ 1 g:=hf.comp A.contDiff
  have H:=london_atomic_literal_reflection μ f hf hS hT
  have hG:=london_atomic_literal_graph_smul μ (-1) g hg hT
  have hadd:=london_atomic_literal_graph_add μ f ((-1:ℝ)•g) hf (contDiff_const.smul hg) hS (hT.smul_left)
  have hfin:=london_atomic_literal_graph_smul μ (1/2) (f+(-1:ℝ)•g) (hf.add (contDiff_const.smul hg)) (hS.add (hT.smul_left))
  rw [london_atomic_parity_projection_apply,if_pos rfl,H,←hG,←hadd,←hfin]
  rfl

/-- Every odd element of the actual closed Dirichlet H¹ graph is
approximated by literal smooth inversion-odd functions supported
strictly inside the same physical ball, in the *graph* norm. -/
theorem actual_london_odd_atomic_core_density (ℓ:ℝ)(hℓ:0<ℓ)(u:LondonAtomicH1Graph μ)
    (hu:u∈londonAtomicDirichlet μ ℓ)(hOdd:londonAtomicReflection μ u= -u):
    ∃(f:ℕ→E→ℝ)(hf:∀n,ContDiff ℝ 1 (f n))(hS:∀n,HasCompactSupport (f n))(r:ℕ→ℝ),
      (∀n,0≤r n ∧ r n<ℓ) ∧
      (∀n x,f n (-x)= -f n x) ∧
      (∀n x,r n≤‖x‖→f n x=0) ∧
      Tendsto (fun n=>londonAtomicLiteralGraph μ (f n) (hf n) (hS n)) atTop (𝓝 u):=by
  classical
  obtain ⟨k,hk,hkLim⟩:=mem_closure_iff_seq_limit.mp (show u∈closure (londonAtomicDirichletCore μ ℓ:Set (LondonAtomicH1Graph μ)) from hu)
  have H(n:ℕ):∃(f:E→ℝ)(hf:ContDiff ℝ 1 f)(hS:HasCompactSupport f)(r:ℝ),
      0≤r ∧ r<ℓ ∧ (∀x:E,r≤‖x‖→f x=0) ∧ k n=londonAtomicLiteralGraph μ f hf hS:=by
    obtain ⟨f,hf,hS,⟨r,hr,hR⟩,he⟩:=hk n
    exact ⟨f,hf,hS,max r 0,le_max_right _ _,max_lt hr hℓ,fun x h=>hR x ((le_max_left _ _).trans h),he⟩
  choose f hf hS r hr0 hr1 hs he using H
  let fO:=fun n=>londonRawAtomicOdd (f n)
  let A:E≃ₗᵢ[ℝ] E:=LinearIsometryEquiv.neg ℝ
  have hR(n:ℕ):HasCompactSupport (f n ∘ A):=HasCompactSupport.intro (isCompact_closedBall (0:E) (r n)) (fun x hx=>hs n (A x) (by simpa [mem_closedBall,dist_zero_right] using le_of_not_ge (show ¬‖x‖≤r n by simpa [mem_closedBall,dist_zero_right] using hx)))
  have hOF(n:ℕ):HasCompactSupport (fO n):=HasCompactSupport.intro (isCompact_closedBall (0:E) (r n)) (fun x hx=>
    london_raw_atomic_odd_support (f n) (r n) (hs n) x (le_of_not_ge (show ¬‖x‖≤r n by simpa [mem_closedBall,dist_zero_right] using hx)))
  have hOD(n:ℕ):ContDiff ℝ 1 (fO n):=london_raw_atomic_odd_smooth (f n) (hf n)
  refine ⟨fO,hOD,hOF,r,fun n=>⟨hr0 n,hr1 n⟩,fun n x=>london_raw_atomic_odd_odd (f n) x,fun n=>london_raw_atomic_odd_support (f n) (r n) (hs n),?_⟩
  have hProj:=((londonAtomicParityProjection μ true).continuous.tendsto u).comp hkLim
  have hP:londonAtomicParityProjection μ true u=u:=by
    rw [london_atomic_parity_projection_apply,if_pos rfl,hOdd,neg_one_smul,neg_neg,←two_smul ℝ u,smul_smul]
    norm_num
  rw [hP] at hProj
  have HH:(fun n=>londonAtomicLiteralGraph μ (fO n) (hOD n) (hOF n))=
      (fun n=>londonAtomicParityProjection μ true (k n)):=by
    funext n
    rw [he n,london_atomic_literal_odd_projection μ (f n) (hf n) (hS n) (hR n) (hOF n)]
  rw [HH]
  exact hProj
#print axioms actual_london_odd_atomic_core_density
end
end LondonLower
