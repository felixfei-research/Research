import RobinLocalizedFrequencyLimit
import RobinLocalizedRemainder
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1300000
def limitStrip (J:Set ℝ) (a b:ℝ):Set (Point 2):={z|euclideanX z∈J ∧
  euclideanY z∈Ioo (a*euclideanX z+b) (a*euclideanX z+b+1)}
def stripMode (a b k:ℝ) (z:Point 2):=Real.cos (k*(euclideanY z-(a*euclideanX z+b+1/2)))
theorem limit_strip_open {J:Set ℝ} (hJ:IsOpen J) (a b:ℝ) :IsOpen (limitStrip J a b) := by
  have hx:=euclideanX_lipschitz.continuous
  have hy:=euclideanY_lipschitz.continuous
  have hL:Continuous (fun z:Point 2=>a*euclideanX z+b):=continuous_const.mul hx |>.add continuous_const
  exact (hJ.preimage hx).inter ((isOpen_lt hL hy).inter (isOpen_lt hy (hL.add continuous_const)))
theorem localized_strip_pointwise (K:ℕ→DiameterAlignedBody) (β:ℕ→ℝ) (hβ:∀ n,0<β n)
    (J:Set ℝ) (a b:ℝ)
    (hS:∀ x∈J,∀ᶠ n in atTop,localizedAxial (K n) (β n) (hβ n) x∈Ioo (0:ℝ) 1)
    (hR:∀ x∈J,Tendsto (fun n=>localizedRoof (K n) (β n) (hβ n) x) atTop (𝓝 (a*x+b+1)))
    (hF:∀ x∈J,Tendsto (fun n=>localizedFloor (K n) (β n) (hβ n) x) atTop (𝓝 (a*x+b))) :
    (∀ z∈limitStrip J a b,∀ᶠ n in atTop,z∈(localizedRegion (K n) (β n) (hβ n)).carrier) ∧
    (∀ z:Point 2,euclideanX z∈J→(euclideanY z<a*euclideanX z+b ∨ a*euclideanX z+b+1<euclideanY z)→
      ∀ᶠ n in atTop,z∉(localizedRegion (K n) (β n) (hβ n)).carrier) := by
  constructor
  · intro z hz
    have hx:=hz.1
    filter_upwards [hS _ hx,(hR _ hx).eventually_const_lt hz.2.2,(hF _ hx).eventually_lt_const hz.2.1] with n h1 h2 h3
    rw [←planeCart_reconstruct z,localized_region_mem (K n) (hβ n)]
    exact ⟨h1,h3,h2⟩
  · intro z hx hy
    rcases hy with h|h
    · filter_upwards [(hF _ hx).eventually_const_lt h] with n hn
      intro hZ
      rw [←planeCart_reconstruct z,localized_region_mem (K n) (hβ n)] at hZ
      exact (not_lt_of_ge hn.le) hZ.2.1
    · filter_upwards [(hR _ hx).eventually_lt_const h] with n hn
      intro hZ
      rw [←planeCart_reconstruct z,localized_region_mem (K n) (hβ n)] at hZ
      exact (not_lt_of_ge hn.le) hZ.2.2
theorem localized_mode_limit (K:ℕ→DiameterAlignedBody) (β:ℕ→ℝ) (hβ:∀ n,0<β n)
    (J:Set ℝ) (a b k:ℝ)
    (hR:∀ x∈J,Tendsto (fun n=>localizedRoof (K n) (β n) (hβ n) x) atTop (𝓝 (a*x+b+1)))
    (hF:∀ x∈J,Tendsto (fun n=>localizedFloor (K n) (β n) (hβ n) x) atTop (𝓝 (a*x+b)))
    (hK:∀ x∈J,Tendsto (fun n=>movingFrequency (β n*alignedThickness (K n)) (localizedWidth (K n) (β n) (hβ n) x)) atTop (𝓝 k)) :
    ∀ z:Point 2,euclideanX z∈J→Tendsto (fun n=>localizedMode (K n) (β n) (hβ n) z) atTop (𝓝 (stripMode a b k z)) := by
  intro z hz
  have hCenter:=((hR _ hz).add (hF _ hz)).div_const 2
  have h:=Real.continuous_cos.continuousAt.tendsto.comp ((hK _ hz).mul ((tendsto_const_nhds (x:=euclideanY z)).sub hCenter))
  convert h using 1
  unfold stripMode
  congr 3
  ring
#print axioms limit_strip_open
#print axioms localized_strip_pointwise
#print axioms localized_mode_limit
end RobinFull
