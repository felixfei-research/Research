import RobinLocalizedTrialAxial
import RobinFiniteSupportStrong
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1500000
def stripTrialMass (J:Set ℝ) (a b k:ℝ) (g:ℝ→ℝ) :=
  (limitStrip J a b).indicator (fun z=>g (euclideanX z)*stripMode a b k z)
def stripTrialAxial (J:Set ℝ) (a b k:ℝ) (g:ℝ→ℝ) :=
  (limitStrip J a b).indicator (fun z=>deriv g (euclideanX z)*stripMode a b k z+
    a*k*g (euclideanX z)*sin (k*(euclideanY z-(a*euclideanX z+b+1/2))))
theorem strip_trial_pointwise (K:ℕ→DiameterAlignedBody) (β:ℕ→ℝ) (hβ:∀ n,0<β n)
    (J:Set ℝ) (a b k:ℝ) {l t:ℝ} (hI:Ioo l t⊆J)
    {g:ℝ→ℝ} (hSupp:tsupport g⊆Ioo l t)
    (hS:∀ x∈J,∀ᶠ n in atTop,localizedAxial (K n) (β n) (hβ n) x∈Ioo (0:ℝ) 1)
    (hR:∀ x∈J,Tendsto (fun n=>localizedRoof (K n) (β n) (hβ n) x) atTop (𝓝 (a*x+b+1)))
    (hF:∀ x∈J,Tendsto (fun n=>localizedFloor (K n) (β n) (hβ n) x) atTop (𝓝 (a*x+b)))
    (hK:∀ x∈J,Tendsto (fun n=>localizedModeFrequency (K n) (β n) (hβ n) x) atTop (𝓝 k))
    (hD:∀ᵐ x ∂(volume:Measure ℝ),x∈Ioo l t→
      Tendsto (fun n=>deriv (localizedModeFrequency (K n) (β n) (hβ n)) x) atTop (𝓝 0) ∧
      Tendsto (fun n=>deriv (localizedModeMidline (K n) (β n) (hβ n)) x) atTop (𝓝 a)) :
    ∀ᵐ z ∂(volume:Measure (Point 2)),
      Tendsto (fun n=>(localizedRegion (K n) (β n) (hβ n)).carrier.indicator (localizedModeTrial (K n) (β n) (hβ n) g) z)
        atTop (𝓝 (stripTrialMass J a b k g z)) ∧
      Tendsto (fun n=>(localizedRegion (K n) (β n) (hβ n)).carrier.indicator (localizedModeAxial (K n) (β n) (hβ n) g) z)
        atTop (𝓝 (stripTrialAxial J a b k g z)) := by
  filter_upwards [plane_x_ae hD,limit_strip_indicator_ae K β hβ J a b hS hR hF] with z hDz hZ
  let x:=euclideanX z
  let y:=euclideanY z
  by_cases hx:x∈Ioo l t
  · have hxJ:=hI hx
    have hM:Tendsto (fun n=>localizedModeMidline (K n) (β n) (hβ n) x) atTop (𝓝 (a*x+b+1/2)):=by
      convert ((hR x hxJ).add (hF x hxJ)).div_const 2 using 1
      ring
    have hp: Tendsto (fun n=>localizedModeFrequency (K n) (β n) (hβ n) x*
        (y-localizedModeMidline (K n) (β n) (hβ n) x)) atTop (𝓝 (k*(y-(a*x+b+1/2)))):=
      (hK x hxJ).mul ((tendsto_const_nhds (x:=y)).sub hM)
    have hCos:=continuous_cos.continuousAt.tendsto.comp hp
    have hSin:=continuous_sin.continuousAt.tendsto.comp hp
    have hMass:Tendsto (fun n=>localizedModeTrial (K n) (β n) (hβ n) g z) atTop (𝓝 (g x*stripMode a b k z)):=hCos.const_mul (g x)
    have hAx:= (hCos.const_mul (deriv g x)).sub ((hSin.const_mul (g x)).mul
      (((hDz hx).1.mul ((tendsto_const_nhds (x:=y)).sub hM)).sub ((hK x hxJ).mul (hDz hx).2)))
    have hAx':Tendsto (fun n=>localizedModeAxial (K n) (β n) (hβ n) g z) atTop
      (𝓝 (deriv g x*stripMode a b k z+a*k*g x*sin (k*(y-(a*x+b+1/2))))) :=by
      convert hAx using 1 <;> simp [localizedModeAxial,stripMode,x,y] <;> ring
    by_cases hz:z∈limitStrip J a b
    · have hMem:∀ᶠ n in atTop,z∈(localizedRegion (K n) (β n) (hβ n)).carrier:=(hZ hxJ).mono fun n hn=>hn.mpr hz
      constructor
      · rw [stripTrialMass,indicator_of_mem hz]
        exact hMass.congr' (hMem.mono fun n hn=>(indicator_of_mem hn _).symm)
      · rw [stripTrialAxial,indicator_of_mem hz]
        exact hAx'.congr' (hMem.mono fun n hn=>(indicator_of_mem hn _).symm)
    · have hNot:∀ᶠ n in atTop,z∉(localizedRegion (K n) (β n) (hβ n)).carrier:=(hZ hxJ).mono fun n hn=>fun H=>hz (hn.mp H)
      constructor
      · rw [stripTrialMass,indicator_of_notMem hz]
        exact tendsto_const_nhds.congr' (hNot.mono fun n hn=>(indicator_of_notMem hn _).symm)
      · rw [stripTrialAxial,indicator_of_notMem hz]
        exact tendsto_const_nhds.congr' (hNot.mono fun n hn=>(indicator_of_notMem hn _).symm)
  · have hg0:g x=0:=Function.notMem_support.mp (fun h=>hx (hSupp (subset_tsupport _ h)))
    have hd0:deriv g x=0:=Function.notMem_support.mp (fun h=>hx (hSupp (support_deriv_subset h)))
    have h1 (n:ℕ):localizedModeTrial (K n) (β n) (hβ n) g z=0:=by simp [localizedModeTrial,show g (euclideanX z)=0 from hg0]
    have h2 (n:ℕ):localizedModeAxial (K n) (β n) (hβ n) g z=0:=by simp [localizedModeAxial,show g (euclideanX z)=0 from hg0,show deriv g (euclideanX z)=0 from hd0]
    have h3:stripTrialMass J a b k g z=0:=by by_cases hz:z∈limitStrip J a b <;> simp [stripTrialMass,hz,show g (euclideanX z)=0 from hg0]
    have h4:stripTrialAxial J a b k g z=0:=by by_cases hz:z∈limitStrip J a b <;> simp [stripTrialAxial,hz,show g (euclideanX z)=0 from hg0,show deriv g (euclideanX z)=0 from hd0]
    rw [h3,h4]
    constructor <;> apply tendsto_const_nhds.congr <;> intro n
    · by_cases hz:z∈(localizedRegion (K n) (β n) (hβ n)).carrier <;> simp [hz,h1]
    · by_cases hz:z∈(localizedRegion (K n) (β n) (hβ n)).carrier <;> simp [hz,h2]
#print axioms strip_trial_pointwise
end RobinFull
