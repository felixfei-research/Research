import RobinAmbientProductLimit
import RobinBoundedThinFluxScale
import RobinBoundedThinCoeffLimit
noncomputable section
open Set Filter MeasureTheory Metric ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace ContDiff
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1500000
theorem bounded_thin_limit_flux_zero (D : ℕ→DiameterAlignedBody) (K A : Region 2)
    (hDA : ∀ n,(boundedThinRegion (D n)).carrier⊆A.carrier) (hKA : K.carrier⊆A.carrier)
    (hHaus : Tendsto (fun n=>hausdorffDist (closure (boundedThinRegion (D n)).carrier) (closure K.carrier)) atTop (𝓝 0))
    (β : ℕ→ℝ) (E : ℕ→Fin 2→ℝ)
    (hGap : Tendsto (fun n=>E n 1-E n 0) atTop (𝓝 0))
    (u : ∀ n,Fin 2→H1 (alignedRobinRegion (D n)))
    (hu : ∀ n i,WeakRobinEigen (alignedRobinCentered (D n)) (β n) (E n i) (u n i))
    (hm : ∀ n i,‖H1Mass (alignedRobinRegion (D n)) (u n i)‖=1)
    (w : Fin 2→H1 K) (v : Fin 2→BulkGraph A.carrier) (hW : ∀ i,ambientRestrictGraph K A hKA (v i)=(w i).val)
    {C₀ : ℝ} (hC₀ : 0≤C₀) (hN : ∀ n i,‖boundedThinLift (D n) (u n i)‖≤C₀)
    (hWeak : ∀ i (L : BulkGraph A.carrier→L[ℝ]ℝ),Tendsto
      (fun n=>L (ambientGraph (boundedThinRegion (D n)) A (boundedThinLift (D n) (u n i)))) atTop (𝓝 (L (v i))))
    (hStrong : ∀ i,Tendsto (fun n=>ambientEmbed (boundedThinRegion (D n)) A
        (H1Mass (boundedThinRegion (D n)) (boundedThinLift (D n) (u n i)))) atTop (𝓝 (ambientEmbed K A (H1Mass K (w i)))))
    {g : ℝ→ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ∫ z,g (euclideanX z)*planarFluxField K (w 0) (w 1) z ∂BulkMeasure K.carrier=0 := by
  let J:=fun n=>boundedThinRegion (D n)
  let U (n : ℕ) (i : Fin 2):=boundedThinLift (D n) (u n i)
  obtain ⟨C,hC,hCb⟩:=continuous_compact_abs_bound hg.continuous hc
  have hPart (i : Fin 2) := ambient_partial_limit_exact A J K hDA hKA
    (region_hausdorff_indicator A J K hHaus) (fun n=>U n i) (w i) (v i) (hW i) C₀ hC₀ (fun n=>hN n i) (hWeak i) 0
  have H (i j : Fin 2) := ambient_weighted_product_limit A J K hDA hKA
    (fun n=>H1Mass (J n) (U n i)) (fun n=>partialMap (J n).carrier 0 (U n j).val)
    (H1Mass K (w i)) (partialMap K.carrier 0 (w j).val) (hStrong i) (hPart j).2 C₀ hC₀
    (fun n=>(ambient_embed_norm_le _ _ _).trans ((H1_partial_norm_le (J n) (U n j) 0).trans (hN n j)))
    ((hg.continuous.comp euclideanX_lipschitz.continuous).aestronglyMeasurable) C hC
    (ae_of_all _ fun z=>hCb (euclideanX z))
  have hF (R : Region 2) (a b : H1 R) :
      (∫ z,g (euclideanX z)*planarFluxField R a b z ∂BulkMeasure R.carrier)=
        (∫ z,g (euclideanX z)*H1Mass R a z*partialMap R.carrier 0 b.val z ∂BulkMeasure R.carrier)-
        ∫ z,g (euclideanX z)*H1Mass R b z*partialMap R.carrier 0 a.val z ∂BulkMeasure R.carrier := by
    have hI (a b : H1 R) : Integrable (fun z=>g (euclideanX z)*H1Mass R a z*partialMap R.carrier 0 b.val z) (BulkMeasure R.carrier) := by
      have hI' : Integrable (fun z=>g (euclideanX z)*(H1Mass R a z*partialMap R.carrier 0 b.val z)) (BulkMeasure R.carrier):=
        ((Lp.memLp (H1Mass R a)).integrable_mul (Lp.memLp (partialMap R.carrier 0 b.val))).bdd_mul'
          (hg.continuous.comp euclideanX_lipschitz.continuous).aestronglyMeasurable (Eventually.of_forall fun z=>hCb (euclideanX z))
      apply hI'.congr
      exact ae_of_all _ fun z=>by ring
    rw [←integral_sub (hI a b) (hI b a)]
    apply integral_congr_ae
    exact ae_of_all _ fun z=>by unfold planarFluxField;ring
  have hL := (H 0 1).sub (H 1 0)
  change Tendsto (fun n=>(∫ z,g (euclideanX z)*H1Mass (J n) (U n 0) z*partialMap (J n).carrier 0 (U n 1).val z ∂BulkMeasure (J n).carrier)-
    (∫ z,g (euclideanX z)*H1Mass (J n) (U n 1) z*partialMap (J n).carrier 0 (U n 0).val z ∂BulkMeasure (J n).carrier)) atTop
    (𝓝 ((∫ z,g (euclideanX z)*H1Mass K (w 0) z*partialMap K.carrier 0 (w 1).val z ∂BulkMeasure K.carrier)-
      (∫ z,g (euclideanX z)*H1Mass K (w 1) z*partialMap K.carrier 0 (w 0).val z ∂BulkMeasure K.carrier))) at hL
  simp_rw [←hF] at hL
  have h0 : Tendsto (fun n=>∫ z,g (euclideanX z)*planarFluxField (J n) (U n 0) (U n 1) z ∂BulkMeasure (J n).carrier) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _=>norm_nonneg _) _ (by simpa using hGap.abs.mul_const (∫ x,|g x|))
    intro n
    exact bounded_thin_flux_small (D n) (hu n 0) (hu n 1) (hm n 0) (hm n 1) hg hc
  exact tendsto_nhds_unique hL h0
#print axioms bounded_thin_limit_flux_zero
end RobinFull
