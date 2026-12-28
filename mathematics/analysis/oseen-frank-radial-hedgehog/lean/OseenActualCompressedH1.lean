import OseenActualScaleIntegral
open Set Real MeasureTheory Filter
noncomputable section
namespace OseenRecovery

def compressedField (T γ l0 l r r0 N s:ℝ) (y:Vec3) := cartField T γ l0 l r r0 N (s • y)
def compressedGradient (T γ l0 l r r0 N s:ℝ) (y:Vec3) := linearMatrix (fderiv ℝ (compressedField T γ l0 l r r0 N s) y)
def gradSqDifference (T γ l0 l r r0 N:ℝ) (y:Vec3) :=
    frobSq (Jcart T γ l0 l r r0 N y)-frobSq (radialGradient y)

theorem scaleFrobSq (s:ℝ) (J:Fin 3→Fin 3→ℝ) : frobSq (fun i j=>s*J i j)=s^2*frobSq J := by unfold frobSq vdot; ring

theorem compressedGradientAE (T γ l0 l r r0 N s:ℝ)
    (hs:0<s) (hT:32<T) (hγ:0<γ) (h1:l0<l) (h2:l<r) (h3:r<r0) (hN:2≤N) :
    ∀ᵐ y∂volume,compressedGradient T γ l0 l r r0 N s y=fun i j=>s*Jcart T γ l0 l r r0 N (s • y) i j := by
  filter_upwards [scaleAE s hs (cartFieldGlobalDiffAE T γ l0 l r r0 N hT hγ h1 h2 h3 hN)] with y hy
  have hscale:HasFDerivAt (fun z:Vec3=>s • z) (s • ContinuousLinearMap.id ℝ Vec3) y := (hasFDerivAt_id (𝕜:=ℝ) y).const_smul s
  have h:= (hy.hasFDerivAt.comp y hscale).fderiv
  change fderiv ℝ (compressedField T γ l0 l r r0 N s) y=_ at h
  unfold compressedGradient Jcart
  rw [h]
  funext i j
  simp [linearMatrix,ContinuousLinearMap.comp_apply]

theorem gradSqDifferenceSupported (T γ l0 l r r0 N:ℝ) :
    ∀ᵐ y∂volume,y∉euclideanUnitBall→gradSqDifference T γ l0 l r r0 N y=0 := by
  filter_upwards [aeRadiusNotOne] with y hy
  intro hn; rw [memBallRadius] at hn
  have hh:1<radius y:=lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm hy)
  simp [gradSqDifference,cartExteriorDerivative T γ l0 l r r0 N y hh]

theorem compressedGradientDifferenceAE (T γ l0 l r r0 N s:ℝ)
    (hs:0<s) (hT:32<T) (hγ:0<γ) (h1:l0<l) (h2:l<r) (h3:r<r0) (hN:2≤N) :
    ∀ᵐ y∂volume,frobSq (compressedGradient T γ l0 l r r0 N s y)-frobSq (radialGradient y)=
      s^2*gradSqDifference T γ l0 l r r0 N (s • y) := by
  filter_upwards [compressedGradientAE T γ l0 l r r0 N s hs hT hγ h1 h2 h3 hN,nonzeroAE] with y hy h0
  rw [hy,radialGradientScale s y hs h0,scaleFrobSq,scaleFrobSq]
  unfold gradSqDifference; ring

theorem compressedGradientSquareIntegrable (T γ l0 l r r0 N s:ℝ)
    (hs:0<s) (hT:32<T) (hγ:0<γ) (hp0:0<l0) (h1:l0<l) (h2:l<r) (h3:r<r0) (hp1:r0<Real.pi) (hN:2≤N) :
    IntegrableOn (fun y=>frobSq (compressedGradient T γ l0 l r r0 N s y)) euclideanUnitBall volume := by
  have hd:IntegrableOn (gradSqDifference T γ l0 l r r0 N) euclideanUnitBall volume :=
    (actualGradientSquareIntegrable T γ l0 l r r0 N hT hγ hp0 h1 h2 h3 hp1 hN).sub radialGradientSquareIntegrable
  have hdw:=supportedWholeIntegrable _ hd (gradSqDifferenceSupported T γ l0 l r r0 N)
  have hscaled:IntegrableOn (fun y=>s^2*gradSqDifference T γ l0 l r r0 N (s • y)) euclideanUnitBall volume := ((scaleIntegrable s hs hdw).const_mul (s^2)).integrableOn
  apply (hscaled.add radialGradientSquareIntegrable).congr
  filter_upwards [ae_mono Measure.restrict_le_self (compressedGradientDifferenceAE T γ l0 l r r0 N s hs hT hγ h1 h2 h3 hN)] with y hy
  change s^2*gradSqDifference T γ l0 l r r0 N (s • y)+frobSq (radialGradient y)=_
  linarith only [hy]

theorem compressedFieldUnitAE (T γ l0 l r r0 N s:ℝ)
    (hs:0<s) (hT:32<T) (hγ:0<γ) (h1:l0<l) (h2:l<r) (h3:r<r0) (hN:2≤N) :
    ∀ᵐ y ∂volume.restrict euclideanUnitBall,vdot (compressedField T γ l0 l r r0 N s y) (compressedField T γ l0 l r r0 N s y)=1 :=
  ae_mono Measure.restrict_le_self (scaleAE s hs (cartFieldGlobalUnitAE T γ l0 l r r0 N hT hγ h1 h2 h3 hN))

theorem compressedH1 (T γ l0 l r r0 N s:ℝ)
    (hs:0<s) (hT:32<T) (hγ:0<γ) (hp0:0<l0) (h1:l0<l) (h2:l<r) (h3:r<r0) (hp1:r0<Real.pi) (hN:2≤N) :
    H1Data (compressedField T γ l0 l r r0 N s) (compressedGradient T γ l0 l r r0 N s) := by
  have hunit:=compressedFieldUnitAE T γ l0 l r r0 N s hs hT hγ h1 h2 h3 hN
  have hsq:IntegrableOn (fun y=>vdot (compressedField T γ l0 l r r0 N s y) (compressedField T γ l0 l r r0 N s y)) euclideanUnitBall volume := by
    apply (integrableOn_const (C:=(1:ℝ)) ballFinite).congr
    filter_upwards [hunit] with y hy
    exact hy.symm
  have hJ:=compressedGradientSquareIntegrable T γ l0 l r r0 N s hs hT hγ hp0 h1 h2 h3 hp1 hN
  refine ⟨hsq,hJ,globalWeakGradientFromPunctured _ ?_ ?_ hunit ?_ hJ⟩
  · intro y _ hy
    have hne:s • y≠0:=smul_ne_zero hs.ne' hy
    exact localLipComp (localLipAtContDiff (by fun_prop : ContDiffAt ℝ 1 (fun z:Vec3=>s • z) y))
      (cartFieldAllLocalLip T γ l0 l r r0 N (s • y) hT hγ hp0 h1 h2 h3 hp1 hN hne)
  · filter_upwards [ae_mono Measure.restrict_le_self (scaleAE s hs (cartFieldGlobalDiffAE T γ l0 l r r0 N hT hγ h1 h2 h3 hN))] with y hy
    exact hy.comp y (by fun_prop)
  · intro i
    exact (cartComponentMeasurable T γ l0 l r r0 N hT hγ h1 h2 h3 i).comp (by fun_prop)

theorem compressedTrace (T γ l0 l r r0 N s:ℝ) (hs:1≤s) :
    ∀ y:Vec3,radius y=1→compressedField T γ l0 l r r0 N s y=y := by
  intro y hy
  have hs0:0<s:=by linarith
  unfold compressedField
  rw [cartExteriorRadial T γ l0 l r r0 N _ (by rwa [radiusScale s y hs0,hy,mul_one]),radialScale s y hs0]
  funext i; simp [radialCartesian,hy]

#print axioms compressedGradientAE
#print axioms compressedH1
#print axioms compressedTrace
end OseenRecovery
