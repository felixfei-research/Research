import FrohlichActualRankOneProjection

noncomputable section
set_option maxHeartbeats 1100000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {κ E : Type*} [Fintype κ] [DecidableEq κ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem coordinate_update_split (i:κ) (X:κ→PhysSpace)(y:PhysSpace):
    Function.update X i y=(splitOne i).symm (y,(splitOne i X).2):=by
  funext j
  by_cases h:j=i
  · subst j
    simp [splitOne_symm_first]
  · rw [Function.update_of_ne h]
    exact (splitOne_symm_other i (y,(splitOne i X).2) ⟨j,h⟩).trans (splitOne_other i X ⟨j,h⟩) |>.symm

theorem coordinate_split_inv_continuous (i:κ):Continuous (splitOne i).symm:=by
  apply continuous_pi
  intro j
  by_cases h:j=i
  · subst j
    simpa only [splitOne_symm_first] using (continuous_fst:Continuous
      (fun p:PhysSpace×({j:κ//j≠i}→PhysSpace)=>p.1))
  · have he:(fun p:PhysSpace×({j:κ//j≠i}→PhysSpace)=>(splitOne i).symm p j)=
        fun p=>p.2 ⟨j,h⟩ := funext (fun p=>splitOne_symm_other i p ⟨j,h⟩)
    rw [he]
    exact (continuous_apply (⟨j,h⟩ : {j:κ//j≠i})).comp continuous_snd

theorem coordinate_split_continuous (i:κ):Continuous (splitOne i):=by
  apply Continuous.prodMk
  · simpa only [splitOne_first] using (continuous_apply i:Continuous (fun X:κ→PhysSpace=>X i))
  · apply continuous_pi
    intro j
    simpa only [splitOne_other] using (continuous_apply j.1:Continuous (fun X:κ→PhysSpace=>X j.1))

theorem coordinate_orbital_amplitude_split (i:κ)(g:PhysSpace→ℝ)(u:(κ→PhysSpace)→E)
    (p:PhysSpace×({j:κ//j≠i}→PhysSpace)):
    actualOrbitalAmplitude i g u ((splitOne i).symm p)=
      ∫ y,g y • u ((splitOne i).symm (y,p.2)):=by
  unfold actualOrbitalAmplitude
  simp_rw [coordinate_update_split,MeasurableEquiv.apply_symm_apply]

theorem real_inner_integral_right {α:Type*}[MeasurableSpace α]{μ:Measure α}(x:E)(f:α→E)
    (hf:Integrable f μ):
    inner ℝ x (∫ a,f a ∂μ)=∫ a,inner ℝ x (f a) ∂μ:=
  ((innerSL ℝ x).integral_comp_comm hf).symm

theorem actual_orbital_pairing_integrable (i:κ)(g:PhysSpace→ℝ)(u v:(κ→PhysSpace)→E)
    (hg:Continuous g)(hgc:HasCompactSupport g)(hu:Continuous u)(huc:HasCompactSupport u)
    (hv:Continuous v):
    Integrable (fun X=>inner ℝ (actualOrbitalProjection i g u X) (v X)) (particleVolume κ):=by
  have hc:=actual_orbital_projection_compact i g u hgc huc
  have hcont:Continuous (fun X=>inner ℝ (actualOrbitalProjection i g u X) (v X)):=
    (actual_orbital_projection_continuous i g u hg hgc hu huc).inner hv
  apply hcont.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact hc.isCompact
  intro X hX
  apply subset_tsupport
  intro H
  exact hX (by simp [H])

/-- This is the actual self-adjointness identity on the compact continuous
physical core, with the finite product Lebesgue charts proved above. -/
theorem actual_orbital_projection_symmetric (i:κ)(g:PhysSpace→ℝ)(u v:(κ→PhysSpace)→E)
    (hg:Continuous g)(hgc:HasCompactSupport g)(hu:Continuous u)(huc:HasCompactSupport u)
    (hv:Continuous v)(hvc:HasCompactSupport v):
    (∫ X,inner ℝ (actualOrbitalProjection i g u X) (v X) ∂particleVolume κ)=
      ∫ X,inner ℝ (u X) (actualOrbitalProjection i g v X) ∂particleVolume κ:=by
  let A:=(fun t:({j:κ//j≠i}→PhysSpace)=>∫ y,g y • u ((splitOne i).symm (y,t)))
  let B:=(fun t:({j:κ//j≠i}→PhysSpace)=>∫ y,g y • v ((splitOne i).symm (y,t)))
  let f:=fun X=>inner ℝ (actualOrbitalProjection i g u X) (v X)
  let h:=fun X=>inner ℝ (u X) (actualOrbitalProjection i g v X)
  have hf:=actual_orbital_pairing_integrable i g u v hg hgc hu huc hv
  have hh:Integrable h (particleVolume κ):=by
    simpa only [h,real_inner_comm] using actual_orbital_pairing_integrable i g v u hg hgc hv hvc hu
  have hs:= (splitOne_volume i).symm (splitOne i)
  have hf' := hs.integrable_comp_of_integrable hf
  have hh' := hs.integrable_comp_of_integrable hh
  rw [←hs.integral_comp (splitOne i).symm.measurableEmbedding f,
    ←hs.integral_comp (splitOne i).symm.measurableEmbedding h]
  change (∫ p, (f ∘ (splitOne i).symm) p ∂(volume.prod (particleVolume {k:κ//k≠i}))) =
    ∫ p, (h ∘ (splitOne i).symm) p ∂(volume.prod (particleVolume {k:κ//k≠i}))
  rw [integral_prod_symm _ hf',integral_prod_symm _ hh']
  apply integral_congr_ae
  apply Eventually.of_forall
  intro t
  have hU:Integrable (fun y=>g y • u ((splitOne i).symm (y,t))) volume:=by
    have H:=actual_orbital_integrand_integrable i g u hg hgc hu ((splitOne i).symm (0,t))
    simpa only [coordinate_update_split,MeasurableEquiv.apply_symm_apply] using H
  have hV:Integrable (fun y=>g y • v ((splitOne i).symm (y,t))) volume:=by
    have H:=actual_orbital_integrand_integrable i g v hg hgc hv ((splitOne i).symm (0,t))
    simpa only [coordinate_update_split,MeasurableEquiv.apply_symm_apply] using H
  change (∫ y,inner ℝ (actualOrbitalProjection i g u ((splitOne i).symm (y,t)))
      (v ((splitOne i).symm (y,t))))=_
  have e1(y:PhysSpace):
      inner ℝ (actualOrbitalProjection i g u ((splitOne i).symm (y,t))) (v ((splitOne i).symm (y,t)))=
      inner ℝ (A t) (g y • v ((splitOne i).symm (y,t))):=by
    simp only [actualOrbitalProjection,splitOne_symm_first,coordinate_orbital_amplitude_split,
      A,real_inner_smul_left,real_inner_smul_right]
  have e2(y:PhysSpace):
      inner ℝ (u ((splitOne i).symm (y,t))) (actualOrbitalProjection i g v ((splitOne i).symm (y,t)))=
      inner ℝ (B t) (g y • u ((splitOne i).symm (y,t))):=by
    simp only [actualOrbitalProjection,splitOne_symm_first,coordinate_orbital_amplitude_split,
      B,real_inner_smul_left,real_inner_smul_right]
    rw [real_inner_comm (u _) _]
  change (∫ y,inner ℝ (actualOrbitalProjection i g u ((splitOne i).symm (y,t))) (v _))=
    ∫ y,inner ℝ (u ((splitOne i).symm (y,t))) (actualOrbitalProjection i g v _)
  simp_rw [e1,e2]
  rw [←real_inner_integral_right (A t) _ hV,←real_inner_integral_right (B t) _ hU]
  exact real_inner_comm _ _

theorem double_update_swap_eq (i j:κ)(h:i≠j)(X:κ→PhysSpace)(a b:PhysSpace):
    (Function.update (Function.update X j b) i a)∘Equiv.swap i j=
      Function.update (Function.update X j a) i b:=by
  funext k
  by_cases hi:k=i
  · subst k
    rw [Function.comp_apply,Equiv.swap_apply_left,Function.update_of_ne h.symm]
    simp
  · by_cases hj:k=j
    · subst k
      rw [Function.comp_apply,Equiv.swap_apply_right,Function.update_self,Function.update_of_ne h.symm,Function.update_self]
    · rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne hi hj]
      simp only [Function.update_of_ne hi,Function.update_of_ne hj]

/-- Anti-symmetry in equal species makes simultaneous rank-one occupancy
vanish. The double integral is over the actual finite product fiber. -/
theorem actual_orbital_double_projection_zero (i j:κ)(hij:i≠j)
    (g:PhysSpace→ℝ)(u:(κ→PhysSpace)→E)
    (hg:Continuous g)(hgc:HasCompactSupport g)(hu:Continuous u)
    (hanti:∀ X,u (X∘Equiv.swap i j)=-u X)(X:κ→PhysSpace):
    actualOrbitalProjection j g (actualOrbitalProjection i g u) X=0:=by
  let F:=fun a b:PhysSpace=> (g a*g b) • u (Function.update (Function.update X j b) i a)
  have hFcont:Continuous (Function.uncurry F):=by
    have hF1:Continuous (fun p:PhysSpace×PhysSpace=>Function.update (Function.update X j p.2) i p.1):=
      (continuous_coordinate_update i).comp
        (((continuous_coordinate_update j).comp (continuous_const.prodMk continuous_snd)).prodMk continuous_fst)
    exact ((hg.comp continuous_fst).mul (hg.comp continuous_snd)).smul (hu.comp hF1)
  have hFcmp:HasCompactSupport (Function.uncurry F):=by
    refine HasCompactSupport.of_support_subset_isCompact (hgc.isCompact.prod hgc.isCompact) ?_
    intro p hp
    constructor
    · apply subset_tsupport
      intro h;exact hp (by simp [F,Function.uncurry,h])
    · apply subset_tsupport
      intro h;exact hp (by simp [F,Function.uncurry,h])
  have hFi:=hFcont.integrable_of_hasCompactSupport (μ:=(volume:Measure PhysSpace).prod volume) hFcmp
  have hsign (a b:PhysSpace):F b a= -F a b:=by
    unfold F
    rw [←double_update_swap_eq i j hij X a b,hanti,mul_comm (g b) (g a),smul_neg]
  have hz:(∫ b:PhysSpace,∫ a:PhysSpace,F a b)=0:=by
    have H:=integral_integral_swap hFi
    have H2:(∫ a:PhysSpace,∫ b:PhysSpace,F a b)= -(∫ b:PhysSpace,∫ a:PhysSpace,F a b):=by
      calc
        _ = ∫ a:PhysSpace, ∫ b:PhysSpace,-F b a := by
          apply integral_congr_ae; apply Eventually.of_forall; intro a
          apply integral_congr_ae; apply Eventually.of_forall; intro b
          exact hsign b a
        _ = _ := by simp only [integral_neg]
    have hh:(∫ b:PhysSpace,∫ a:PhysSpace,F a b)= -(∫ b:PhysSpace,∫ a:PhysSpace,F a b):=H.symm.trans H2
    have h2:(2:ℝ) • (∫ b:PhysSpace,∫ a:PhysSpace,F a b)=0:=by
      rw [two_smul,←eq_neg_iff_add_eq_zero];exact hh
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  unfold actualOrbitalProjection actualOrbitalAmplitude
  simp only [Function.update_of_ne hij]
  have he(b:PhysSpace):
      g b • (g (X i) • (∫ a:PhysSpace,g a • u (Function.update (Function.update X j b) i a)))=
      g (X i) • (∫ a:PhysSpace,F a b):=by
    simp only [←integral_smul]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro a
    unfold F
    simp only [smul_smul]
    rw [show g b*(g (X i)*g a) = g (X i)*(g a*g b) by ring]
  simp_rw [he,integral_smul,hz,smul_zero]

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_orbital_projection_symmetric
#print axioms NeutralFrohlichFock.actual_orbital_double_projection_zero
