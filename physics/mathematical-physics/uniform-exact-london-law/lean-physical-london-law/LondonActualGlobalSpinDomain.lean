import LondonActualGlobalSpinfulSmoothing
import LondonActualGlobalCoulombH1Limit
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace Convolution
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 30000
set_option linter.unusedSectionVars false
variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][MeasurableSpace E][BorelSpace E][FiniteDimensional ℝ E]
variable (μ:Measure E)[IsAddHaarMeasure μ]
variable {S I:Type*}[Fintype S][DecidableEq S][Fintype I][DecidableEq I]

/-- The literal closed weak H¹ form-domain data. Unlike the trial-specific
londonGroupWeakH1, the weak Cartesian derivatives are arbitrary L²
representatives satisfying the distributional identities, not assumed
to be classical slopes of the input representative. -/
structure LondonPhysicalWeakSpinData (b:I→E) where
  wave : (S→E)→(S→Fin 2)→ℂ
  slopes : (S→E)→(S→Fin 2)→S→I→ℂ
  wave_measurable : ∀σ,Measurable (fun q=>wave q σ)
  slopes_measurable : ∀σ i j,Measurable (fun q=>slopes q σ i j)
  wave_memLp : ∀σ,MemLp (fun q=>wave q σ) 2 (londonManyMeasure μ S)
  slopes_memLp : ∀σ i j,MemLp (fun q=>slopes q σ i j) 2 (londonManyMeasure μ S)
  weak_re : ∀σ i j,londonWeakDirectional (londonManyMeasure μ S) (Pi.single i (b j))
      (fun q=>(wave q σ).re) (fun q=>(slopes q σ i j).re)
  weak_im : ∀σ i j,londonWeakDirectional (londonManyMeasure μ S) (Pi.single i (b j))
      (fun q=>(wave q σ).im) (fun q=>(slopes q σ i j).im)

def londonWeakFermionic (Ψ:(S→E)→(S→Fin 2)→ℂ):Prop:=
  ∀i j:S,i≠j→∀σ:S→Fin 2,∀ᵐq:S→E ∂londonManyMeasure μ S,
    Ψ (londonSpatialPerm (Equiv.swap i j) q) (fun k=>σ (Equiv.swap i j k))= -Ψ q σ

def londonWeakSpinEigen (A:(S→Fin 2)→(S→Fin 2)→ℂ)(c:ℂ)(Ψ:(S→E)→(S→Fin 2)→ℂ):Prop:=
  ∀σ:S→Fin 2,∀ᵐq:S→E ∂londonManyMeasure μ S,londonSpinMatrixAction A (Ψ q) σ=c*Ψ q σ

def londonGlobalCutoffSeed (q:S→E):ℝ:=
  londonManyProductWave (fun _ :S=>fun x:E=>Real.smoothTransition (3-‖x‖^2)) q

lemma london_global_cutoff_seed_properties:
    ContDiff ℝ 1 (londonGlobalCutoffSeed (S:=S) (E:=E))∧
      HasCompactSupport (londonGlobalCutoffSeed (S:=S) (E:=E))∧
      londonGlobalCutoffSeed (0:S→E)=1∧
      (∀q:S→E,0≤londonGlobalCutoffSeed q∧londonGlobalCutoffSeed q≤1)∧
      (∀π:Equiv.Perm S,∀q:S→E,londonGlobalCutoffSeed (londonSpatialPerm π q)=londonGlobalCutoffSeed q):=by
  let f:=fun x:E=>Real.smoothTransition (3-‖x‖^2)
  have hF:ContDiff ℝ 1 f:=Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))
  have hFS:HasCompactSupport f:=HasCompactSupport.intro (isCompact_closedBall (0:E) 2) (fun x hx=>by
    have hN:2<‖x‖:=by simpa [mem_closedBall,dist_zero_right] using hx
    exact Real.smoothTransition.zero_of_nonpos (by nlinarith only [hN,norm_nonneg x,sq_nonneg (‖x‖-2)]))
  refine ⟨london_many_product_contDiff _ (fun _=>hF),london_many_product_compact _ (fun _=>hFS),?_ ,?_ ,?_⟩
  · unfold londonGlobalCutoffSeed londonManyProductWave
    simp [Real.smoothTransition.one_of_one_le]
  · intro q
    unfold londonGlobalCutoffSeed londonManyProductWave
    exact ⟨Finset.prod_nonneg (fun i _=>Real.smoothTransition.nonneg _),
      Finset.prod_le_one (fun i _=>Real.smoothTransition.nonneg _) (fun i _=>Real.smoothTransition.le_one _)⟩
  · exact london_product_permutation f

lemma london_trunc_global_cutoff_permutation (m:ℕ)(π:Equiv.Perm S)(q:S→E):
    londonTruncCutoff londonGlobalCutoffSeed m (londonSpatialPerm π q)=
      londonTruncCutoff londonGlobalCutoffSeed m q:=by
  unfold londonTruncCutoff
  exact (london_global_cutoff_seed_properties (S:=S) (E:=E)).2.2.2.2 π (londonTruncScale m•q)

lemma london_complex_core_of_parts {X:Type*}[NormedAddCommGroup X][NormedSpace ℝ X](g:X→ℂ)
    (hR:ContDiff ℝ 1 (fun x=>(g x).re))(hM:ContDiff ℝ 1 (fun x=>(g x).im))
    (hRS:HasCompactSupport (fun x=>(g x).re))(hMS:HasCompactSupport (fun x=>(g x).im)):
    ContDiff ℝ 1 g∧HasCompactSupport g:=by
  have he:g=(fun x=>((g x).re:ℂ)+((g x).im:ℂ)*Complex.I):=by funext x;exact (Complex.re_add_im _).symm
  rw [he]
  exact ⟨(Complex.ofRealCLM.contDiff.comp hR).add ((Complex.ofRealCLM.contDiff.comp hM).mul contDiff_const),
    (hRS.comp_left (g:=fun r:ℝ=>(r:ℂ)) (by simp)).add
      ((hMS.comp_left (g:=fun r:ℝ=>(r:ℂ)) (by simp)).mul_right)⟩

lemma london_complex_fderiv_parts {X:Type*}[NormedAddCommGroup X][NormedSpace ℝ X](g:X→ℂ)(hg:ContDiff ℝ 1 g)(x v:X):
    (fderiv ℝ g x v).re=fderiv ℝ (fun y=>(g y).re) x v ∧
      (fderiv ℝ g x v).im=fderiv ℝ (fun y=>(g y).im) x v:=by
  have H:HasFDerivAt g (fderiv ℝ g x) x:=((hg.differentiable le_rfl) x).hasFDerivAt
  have hR:=Complex.reCLM.hasFDerivAt.comp x H
  have hM:=Complex.imCLM.hasFDerivAt.comp x H
  exact ⟨(congrArg (fun A:X→L[ℝ]ℝ=>A v) hR.fderiv).symm,
    (congrArg (fun A:X→L[ℝ]ℝ=>A v) hM.fderiv).symm⟩

/-- Actual global compact C¹ fermionic core density, with an arbitrary
specified constant spin matrix eigenspace exactly preserved.  Input
only the square-integrable true weak Cartesian derivative graph. -/
theorem actual_london_global_spin_sector_H1_dense [Nonempty S][Nonempty I]
    (b:I→E)(U:LondonPhysicalWeakSpinData (S:=S) μ b)
    (A:(S→Fin 2)→(S→Fin 2)→ℂ)(c:ℂ)
    (hAnti:londonWeakFermionic μ U.wave)(hEigen:londonWeakSpinEigen μ A c U.wave)
    {ε:ℝ}(he:0<ε):
    ∃g:(S→E)→(S→Fin 2)→ℂ,
    (∀σ,ContDiff ℝ 1 (fun q=>g q σ)∧HasCompactSupport (fun q=>g q σ))∧
    (∀i j:S,i≠j→∀q σ,g (fun k=>q (Equiv.swap i j k)) (fun k=>σ (Equiv.swap i j k))= -g q σ)∧
    (∀q σ,londonSpinMatrixAction A (g q) σ=c*g q σ)∧
    (∀σ,(∫q,‖g q σ-U.wave q σ‖^2 ∂londonManyMeasure μ S)<ε)∧
    (∀σ i j,(∫q,‖fderiv ℝ (fun x=>g x σ) q (Pi.single i (b j))-U.slopes q σ i j‖^2 ∂londonManyMeasure μ S)<ε):=by
  let ν:=londonManyMeasure μ S
  let K:Type _ := (S→Fin 2)×Bool
  let J:Type _ := S×I
  let f:K→(S→E)→ℝ:=fun k q=> if k.2 then (U.wave q k.1).re else (U.wave q k.1).im
  let D:K→J→(S→E)→ℝ:=fun k ij q=>if k.2 then (U.slopes q k.1 ij.1 ij.2).re else (U.slopes q k.1 ij.1 ij.2).im
  let v:J→(S→E):=fun ij=>Pi.single ij.1 (b ij.2)
  have hF:∀k:K,MemLp (f k) 2 ν:=by
    rintro ⟨σ,z⟩;cases z <;> simp only [f,Bool.false_eq_true,if_false,if_true] <;>
      first | exact Complex.reCLM.comp_memLp' (U.wave_memLp σ) | exact Complex.imCLM.comp_memLp' (U.wave_memLp σ)
  have hD:∀k:K,∀j:J,MemLp (D k j) 2 ν:=by
    rintro ⟨σ,z⟩ ⟨i,j⟩;cases z <;> simp only [D,Bool.false_eq_true,if_false,if_true] <;>
      first | exact Complex.reCLM.comp_memLp' (U.slopes_memLp σ i j) | exact Complex.imCLM.comp_memLp' (U.slopes_memLp σ i j)
  have hFm:∀k:K,Measurable (f k):=by
    rintro ⟨σ,z⟩;cases z <;> simp only [f,Bool.false_eq_true,if_false,if_true] <;>
      first | exact Complex.measurable_re.comp (U.wave_measurable σ) | exact Complex.measurable_im.comp (U.wave_measurable σ)
  have hDm:∀k:K,∀j:J,Measurable (D k j):=by
    rintro ⟨σ,z⟩ ⟨i,j⟩;cases z <;> simp only [D,Bool.false_eq_true,if_false,if_true] <;>
      first | exact Complex.measurable_re.comp (U.slopes_measurable σ i j) | exact Complex.measurable_im.comp (U.slopes_measurable σ i j)
  have hW:∀k:K,∀j:J,londonWeakDirectional ν (v j) (f k) (D k j):=by
    rintro ⟨σ,z⟩ ⟨i,j⟩;cases z <;> simp only [f,D,v,Bool.false_eq_true,if_false,if_true] <;>
      first | exact U.weak_re σ i j | exact U.weak_im σ i j
  let χ:=londonGlobalCutoffSeed (S:=S) (E:=E)
  have hχ:=london_global_cutoff_seed_properties (S:=S) (E:=E)
  letI : ν.Regular := MeasureTheory.Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure ν
  have H:=actual_london_common_weak_H1_approx ν f D v hF hD hFm hDm hW χ hχ.1 hχ.2.1 hχ.2.2.1 hχ.2.2.2.1 (ε:=ε/2) (by positivity)
  obtain ⟨m,δ,hδ,hApprox⟩:=H
  obtain ⟨p,hp,hpS,hpR,hφ,hφS,hφp,hφMass,hφR⟩:=actual_london_many_product_mollifier (S:=S) μ (r:=δ/3) (by positivity)
  let φ:=londonManyProductWave (fun _:S=>p)
  let α:=londonTruncCutoff χ m
  let g:=londonSmoothSpinWave ν α φ U.wave
  have hα:ContDiff ℝ 1 α:=(london_trunc_cutoff_properties χ hχ.1 hχ.2.1 m).1
  have H0:=hApprox φ hφ hφS hφp hφMass (fun y hy=>hφR y (by linarith only [hy,hδ]))
  let G:=fun k=>londonScalarConvolution ν (fun x=>α x*f k x) φ
  have hGG:∀k:K,ContDiff ℝ 1 (G k)∧HasCompactSupport (G k)∧(∫x,(G k x-f k x)^2 ∂ν)<ε/2:=H0.1
  have hDG:∀k:K,∀j:J,(∫x,(fderiv ℝ (G k) x (v j)-D k j x)^2 ∂ν)<ε/2:=H0.2
  have hParts(q:S→E)(σ:S→Fin 2):
    (g q σ).re=G (σ,true) q ∧ (g q σ).im=G (σ,false) q:=
    london_smooth_spin_value_reim ν α φ U.wave hα.continuous hφ.continuous hφS U.wave_memLp q σ
  have hRS(σ:S→Fin 2):(fun q=>(g q σ).re)=G (σ,true):=funext (fun q=>(hParts q σ).1)
  have hMS(σ:S→Fin 2):(fun q=>(g q σ).im)=G (σ,false):=funext (fun q=>(hParts q σ).2)
  have hg(σ:S→Fin 2):ContDiff ℝ 1 (fun q=>g q σ)∧HasCompactSupport (fun q=>g q σ):=
    london_complex_core_of_parts _ (hRS σ ▸ (hGG (σ,true)).1) (hMS σ ▸ (hGG (σ,false)).1)
      (hRS σ ▸ (hGG (σ,true)).2.1) (hMS σ ▸ (hGG (σ,false)).2.1)
  refine ⟨g,hg,?_ ,?_ ,?_ ,?_⟩
  · intro i j hij q σ
    exact actual_london_smoothing_preserves_fermion μ α φ U.wave hα.continuous hφ.continuous hφS U.wave_memLp
      (Equiv.swap i j) (london_trunc_global_cutoff_permutation m _) (london_product_permutation p _)
      (hAnti i j hij) q σ
  · exact actual_london_smoothing_preserves_spin_eigen ν α φ U.wave hα.continuous hφ.continuous hφS U.wave_memLp A c hEigen
  · intro σ
    have hR:MemLp (G (σ,true)) 2 ν:=(hGG (σ,true)).1.continuous.memLp_of_hasCompactSupport (hGG (σ,true)).2.1
    have hM:MemLp (G (σ,false)) 2 ν:=(hGG (σ,false)).1.continuous.memLp_of_hasCompactSupport (hGG (σ,false)).2.1
    simp_rw [london_complex_norm_sq_real_imag,Complex.sub_re,Complex.sub_im,hParts,←show ∀x,f (σ,true) x=(U.wave x σ).re from fun _=>rfl,
      ←show ∀x,f (σ,false) x=(U.wave x σ).im from fun _=>rfl]
    have hRi:Integrable (fun q=>(G (σ,true) q-f (σ,true) q)^2) ν:=(hR.sub (hF (σ,true))).integrable_sq
    have hMi:Integrable (fun q=>(G (σ,false) q-f (σ,false) q)^2) ν:=(hM.sub (hF (σ,false))).integrable_sq
    change (∫q,(G (σ,true) q-f (σ,true) q)^2+(G (σ,false) q-f (σ,false) q)^2 ∂ν)<ε
    rw [integral_add hRi hMi]
    linarith only [(hGG (σ,true)).2.2,(hGG (σ,false)).2.2]
  · intro σ i j
    have hR:MemLp (fun q=>fderiv ℝ (G (σ,true)) q (v (i,j))) 2 ν:=by
      have H:=london_directional_fderiv_compact _ (hGG (σ,true)).1 (hGG (σ,true)).2.1 (v (i,j))
      exact H.1.memLp_of_hasCompactSupport H.2
    have hM:MemLp (fun q=>fderiv ℝ (G (σ,false)) q (v (i,j))) 2 ν:=by
      have H:=london_directional_fderiv_compact _ (hGG (σ,false)).1 (hGG (σ,false)).2.1 (v (i,j))
      exact H.1.memLp_of_hasCompactSupport H.2
    have hDer(q:S→E):=
      london_complex_fderiv_parts (fun x=>g x σ) (hg σ).1 q (v (i,j))
    have hRRead(q:S→E):(fderiv ℝ (fun x=>g x σ) q (v (i,j))).re=fderiv ℝ (G (σ,true)) q (v (i,j)):=by rw [←hRS σ];exact (hDer q).1
    have hMRead(q:S→E):(fderiv ℝ (fun x=>g x σ) q (v (i,j))).im=fderiv ℝ (G (σ,false)) q (v (i,j)):=by rw [←hMS σ];exact (hDer q).2
    change (∫q,‖fderiv ℝ (fun x=>g x σ) q (v (i,j))-U.slopes q σ i j‖^2 ∂ν)<ε
    simp_rw [london_complex_norm_sq_real_imag,Complex.sub_re,Complex.sub_im,hRRead,hMRead,
      ←show ∀x,D (σ,true) (i,j) x=(U.slopes x σ i j).re from fun _=>rfl,
      ←show ∀x,D (σ,false) (i,j) x=(U.slopes x σ i j).im from fun _=>rfl]
    have hRi:Integrable (fun q=>(fderiv ℝ (G (σ,true)) q (v (i,j))-D (σ,true) (i,j) q)^2) ν:=(hR.sub (hD (σ,true) (i,j))).integrable_sq
    have hMi:Integrable (fun q=>(fderiv ℝ (G (σ,false)) q (v (i,j))-D (σ,false) (i,j) q)^2) ν:=(hM.sub (hD (σ,false) (i,j))).integrable_sq
    rw [integral_add hRi hMi]
    linarith only [hDG (σ,true) (i,j),hDG (σ,false) (i,j)]

#print axioms actual_london_global_spin_sector_H1_dense
end
end LondonLower
