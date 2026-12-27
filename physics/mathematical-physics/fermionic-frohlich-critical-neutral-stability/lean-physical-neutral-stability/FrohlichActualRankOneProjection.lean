import NativeFockR203

/-! The one-orbital occupation estimate starts from the literal coordinate
projection on finite-particle continuous compactly supported waves. -/
noncomputable section
set_option maxHeartbeats 800000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {κ E : Type*} [Fintype κ] [DecidableEq κ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def actualOrbitalAmplitude (i:κ) (g:PhysSpace→ℝ) (u:(κ→PhysSpace)→E) (X:κ→PhysSpace) : E :=
  ∫ y, g y • u (Function.update X i y)

def actualOrbitalProjection (i:κ) (g:PhysSpace→ℝ) (u:(κ→PhysSpace)→E) (X:κ→PhysSpace) : E :=
  g (X i) • actualOrbitalAmplitude i g u X

theorem orbital_amplitude_update (i:κ) (g:PhysSpace→ℝ) (u:(κ→PhysSpace)→E)
    (X:κ→PhysSpace) (x:PhysSpace):
    actualOrbitalAmplitude i g u (Function.update X i x)=actualOrbitalAmplitude i g u X := by
  unfold actualOrbitalAmplitude
  simp only [Function.update_idem]

theorem continuous_coordinate_update (i:κ) : Continuous (fun z:((κ→PhysSpace)×PhysSpace)=>Function.update z.1 i z.2):= by
  apply continuous_pi
  intro j
  by_cases hij:j=i
  · subst j
    simpa using (continuous_snd:Continuous (fun z:((κ→PhysSpace)×PhysSpace)=>z.2))
  · have he:(fun z:((κ→PhysSpace)×PhysSpace)=>Function.update z.1 i z.2 j)=fun z=>z.1 j:=by
      funext z
      exact Function.update_of_ne hij _ _
    rw [he]
    exact (continuous_apply j).comp continuous_fst

theorem actual_orbital_integrand_integrable (i:κ)(g:PhysSpace→ℝ)(u:(κ→PhysSpace)→E)
    (hg:Continuous g)(hgc:HasCompactSupport g)(hu:Continuous u)(X:κ→PhysSpace):
    Integrable (fun y=>g y • u (Function.update X i y)) volume := by
  have H:Continuous (fun y:PhysSpace=>Function.update X i y):=
    (continuous_coordinate_update i).comp (continuous_const.prodMk continuous_id)
  exact (hg.smul (hu.comp H)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hgc.isCompact (fun y hy=>by
      apply subset_tsupport
      intro h0
      exact hy (by simp [h0])))

theorem actual_orbital_amplitude_continuous (i:κ)(g:PhysSpace→ℝ)(u:(κ→PhysSpace)→E)
    (hg:Continuous g)(hgc:HasCompactSupport g)(hu:Continuous u)(huc:HasCompactSupport u):
    Continuous (actualOrbitalAmplitude i g u) := by
  obtain ⟨C,hC⟩ : BddAbove ((fun z=>‖u z‖) '' tsupport u) := huc.isCompact.bddAbove_image hu.norm.continuousOn
  let D:=max C 0
  have hD:0≤D:=le_max_right _ _
  have hDu(z:κ→PhysSpace):‖u z‖≤D:=by
    by_cases hz:z∈tsupport u
    · exact (hC ⟨z,hz,rfl⟩).trans (le_max_left _ _)
    · have h0:u z=0:=by by_contra H;exact hz (subset_tsupport _ H)
      simp [h0,hD]
  have hF:∀ X:κ→PhysSpace,AEStronglyMeasurable (fun y=>g y • u (Function.update X i y)) volume :=
    fun X=>(actual_orbital_integrand_integrable i g u hg hgc hu X).aestronglyMeasurable
  have hdom:∀ X:κ→PhysSpace, ∀ᵐ y ∂(volume:Measure PhysSpace),‖g y • u (Function.update X i y)‖≤D*‖g y‖:=by
    intro X
    apply Eventually.of_forall
    intro y
    rw [norm_smul,mul_comm D]
    exact mul_le_mul_of_nonneg_left (hDu _) (norm_nonneg _)
  have hcont:∀ᵐ y ∂(volume:Measure PhysSpace),Continuous (fun X:κ→PhysSpace=>g y • u (Function.update X i y)):=by
    apply Eventually.of_forall
    intro y
    exact continuous_const.smul (hu.comp ((continuous_coordinate_update i).comp
      (continuous_id.prodMk continuous_const)))
  exact continuous_of_dominated hF hdom ((hg.integrable_of_hasCompactSupport hgc).norm.const_mul D) hcont

theorem actual_orbital_projection_continuous (i:κ)(g:PhysSpace→ℝ)(u:(κ→PhysSpace)→E)
    (hg:Continuous g)(hgc:HasCompactSupport g)(hu:Continuous u)(huc:HasCompactSupport u):
    Continuous (actualOrbitalProjection i g u) :=
  (hg.comp (continuous_apply i)).smul (actual_orbital_amplitude_continuous i g u hg hgc hu huc)

theorem actual_orbital_projection_compact (i:κ)(g:PhysSpace→ℝ)(u:(κ→PhysSpace)→E)
    (hgc:HasCompactSupport g)(huc:HasCompactSupport u):
    HasCompactSupport (actualOrbitalProjection i g u) := by
  let K:κ→Set PhysSpace := fun j=> if j=i then tsupport g else (fun X:κ→PhysSpace=>X j) '' tsupport u
  have hK:IsCompact (Set.univ.pi K):=by
    apply isCompact_univ_pi
    intro j
    by_cases h:j=i
    · simp [K,h,hgc.isCompact]
    · simp [K,h,huc.isCompact.image (continuous_apply j)]
  apply HasCompactSupport.of_support_subset_isCompact hK
  intro X hX
  simp only [Set.mem_pi,Set.mem_univ,true_implies]
  have hgi:g (X i)≠0:=by
    intro h
    exact hX (by simp [actualOrbitalProjection,h])
  intro j
  by_cases h:j=i
  · subst j
    simpa [K] using (subset_tsupport g hgi)
  · have H:X j∈(fun Y:κ→PhysSpace=>Y j) '' tsupport u:=by
      by_contra hn
      have hz(y:PhysSpace):u (Function.update X i y)=0:=by
        by_contra hy
        apply hn
        exact ⟨_,subset_tsupport u hy,Function.update_of_ne h _ _⟩
      exact hX (by simp [actualOrbitalProjection,actualOrbitalAmplitude,hz])
    simpa [K,h] using H

theorem actual_orbital_projection_idempotent (i:κ)(g:PhysSpace→ℝ)(u:(κ→PhysSpace)→E)
    (hg:∫ y,g y^2=1)(X:κ→PhysSpace):
    actualOrbitalProjection i g (actualOrbitalProjection i g u) X=
      actualOrbitalProjection i g u X:=by
  unfold actualOrbitalProjection at *
  change g (X i) • (∫ y, g y • (g ((Function.update X i y) i) •
      actualOrbitalAmplitude i g u (Function.update X i y)))=_
  simp_rw [Function.update_self,orbital_amplitude_update,smul_smul,←pow_two]
  rw [integral_smul_const,hg,one_smul]

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_orbital_projection_compact
#print axioms NeutralFrohlichFock.actual_orbital_projection_continuous
#print axioms NeutralFrohlichFock.actual_orbital_projection_idempotent
