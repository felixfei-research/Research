import MZFilteredContourWeightDraft
open MeasureTheory Set
open scoped FourierTransform ENNReal
noncomputable section
namespace MZResidue
variable {I : Type*} [Fintype I]
local notation "E" => EuclideanSpace ℂ I
local notation "L2" => MeasureTheory.Lp E 2 MeasureTheory.volume

theorem actual_weighted_contour_inverse 
    (V : ℂ → E) (a b A R : ℝ) (hab : b<a) (hA : 0≤A)
    (h : ∀ z,b≤z.re → R≤‖z‖ → ‖V z‖≤A/‖z‖^4)
    (hV : ∀ z,b≤z.re → AnalyticAt ℂ V z)
    (hF₂ : MemLp (fun ξ : ℝ => V (linePoint a ξ)) 2 volume) :
    ∃ (r : ℝ → E) (p : L2), Continuous r ∧ (∀ t≤0, r t=0) ∧
      (∀ᵐ t : ℝ ∂volume, p t = weightedHalf a r t) ∧
      (∀ᵐ ξ : ℝ ∂volume, (MZVectorLine.FourierL2 p) ξ = V (linePoint a ξ)) ∧
      (∀ z,b<z.re → vectorLaplace r z=V z) := by
  let r := inverseContour V b
  obtain ⟨hc,hlt,⟨B,hB,hb⟩,hL⟩ := actual_contour_inverse_basic hA h hV
  have h0 : r 0=0 := by
    have hclosed : IsClosed {t : ℝ | r t=0} := isClosed_eq hc continuous_const
    have hs : Iio (0:ℝ) ⊆ {t : ℝ | r t=0} := fun t ht => hlt t ht
    have h0m : (0:ℝ) ∈ closure (Iio (0:ℝ)) := by simp [closure_Iio]
    exact (closure_minimal hs hclosed) h0m
  have hle t (ht : t≤0) : r t=0 := ht.lt_or_eq.elim (hlt t) (fun e => e.symm ▸ h0)
  obtain ⟨hi,hp⟩ := weightedHalf_integrable a b B hab r hc hb
  have hFourier : 𝓕 (weightedHalf a r) = fun ξ : ℝ => V (linePoint a ξ) := by
    funext ξ
    rw [weightedHalf_fourier_eq_vectorLaplace]
    apply hL
    simpa using hab
  have hm : MemLp (𝓕 (weightedHalf a r)) 2 volume := hFourier.symm ▸ hF₂
  refine ⟨r,hp.toLp _,hc,hle,hp.coeFn_toLp,?_,hL⟩
  rw [MZVectorLine.fourierL2_eq_fourier_of_integrable _ hi hp hm]
  filter_upwards [hm.coeFn_toLp] with ξ hξ
  exact hξ.trans (congrFun hFourier ξ)

#print axioms actual_weighted_contour_inverse
end MZResidue
