import LiebActualHilbertNormWeakPair

/-! Literal distributional derivative of the multi-retained-variable
root density. Every physical compact smooth test restricts to compact
one-coordinate tests. The actual product L² fields and their jets
give scalar integration by parts on almost every slice; Fubini then
proves the whole retained domain's partial weak derivative pairing. -/
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace
namespace LiebFiniteSpinSewing
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
variable (ν : Measure Y) [SFinite ν] [IsFiniteMeasureOnCompacts ν]

theorem actual_Hilbert_coordinate_field_weak_pair
    (F : ActualHilbertCoordinateSobolevField ν V)
    (φ ψ : ℝ→ℝ) (hφD : ∀ t,HasDerivAt φ (ψ t) t) (hφ : MemLp φ 2) (hψ : MemLp ψ 2)
    (hKφ : HasCompactSupport φ) (hKψ : HasCompactSupport ψ) :
    (∫ t,ψ t*F.rootDensity t)+(∫ t,φ t*F.rootDensityJet t)=0 := by
  have hFM (n) : MemLp (F.approx n) 2 ((volume : Measure ℝ).prod ν) :=
    (F.approxContinuous n).memLp_of_hasCompactSupport (F.approxCompact n)
  have hDM (n) : MemLp (F.approxJet n) 2 ((volume : Measure ℝ).prod ν) :=
    (F.approxJetContinuous n).memLp_of_hasCompactSupport (F.approxJetCompact n)
  obtain ⟨hu,hU,hSU⟩ := actual_Hilbert_fibre_L2_strong_approximation volume ν F.approx F.value hFM F.valueMem
    (fun n=>(actual_compact_Hilbert_wavefield_fibre_continuous ν (F.approx n) (F.approxContinuous n) (F.approxCompact n)).aestronglyMeasurable) F.approxStrong
  obtain ⟨hw,hW,hSW⟩ := actual_Hilbert_fibre_L2_strong_approximation volume ν F.approxJet F.jet hDM F.jetMem
    (fun n=>(actual_compact_Hilbert_wavefield_fibre_continuous ν (F.approxJet n) (F.approxJetContinuous n) (F.approxJetCompact n)).aestronglyMeasurable) F.approxJetStrong
  have h := actual_Hilbert_Sobolev_norm_weak_pair _ _ F.fibre F.fibreJet hU hu hW hw
    (fun n t=>actual_compact_Hilbert_wavefield_fibre_derivative ν (F.approx n) (F.approxJet n)
      (F.approxContinuous n) (F.approxJetContinuous n) (F.approxCompact n) (F.approxJetCompact n) (F.approxDerivative n) t)
    hSU hSW φ ψ hφD hφ hψ hKφ hKψ
  obtain ⟨ha,hb⟩ := actual_Hilbert_coordinate_field_marginal_fibre ν F
  have hA : (∫ t,ψ t*F.rootDensity t)=∫ t,ψ t*‖F.fibre t‖ := integral_congr_ae (by
    filter_upwards [ha] with t ht; rw [ht])
  have hB : (∫ t,φ t*F.rootDensityJet t)=∫ t,φ t*inner ℝ (actualHilbertDirection (F.fibre t)) (F.fibreJet t) :=
    integral_congr_ae (by filter_upwards [hb] with t ht; rw [ht])
  exact (by rw [hA,hB]; exact h)

variable {Z : Type*} [TopologicalSpace Z] [T2Space Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
variable (μ : Measure Z) [SFinite μ] [IsFiniteMeasureOnCompacts μ] [SecondCountableTopology Z] [SecondCountableTopology Y]

theorem actual_multi_coordinate_marginal_weak_partial
    (F D : ℕ→Z×(ℝ×Y)→V) (f d : Z×(ℝ×Y)→V)
    (hF : ∀ n,Continuous (F n)) (hD : ∀ n,Continuous (D n))
    (hKF : ∀ n,HasCompactSupport (F n)) (hKD : ∀ n,HasCompactSupport (D n))
    (hDer : ∀ n z t y,HasDerivAt (fun s=>F n (z,(s,y))) (D n (z,(t,y))) t)
    (hf : MemLp f 2 (μ.prod ((volume : Measure ℝ).prod ν)))
    (hd : MemLp d 2 (μ.prod ((volume : Measure ℝ).prod ν)))
    (hS : Tendsto (fun n=>∫ p,‖F n p-f p‖^2 ∂μ.prod ((volume : Measure ℝ).prod ν)) atTop (𝓝 0))
    (hSd : Tendsto (fun n=>∫ p,‖D n p-d p‖^2 ∂μ.prod ((volume : Measure ℝ).prod ν)) atTop (𝓝 0))
    (φ ψ : Z×ℝ→ℝ) (hφ : Continuous φ) (hψ : Continuous ψ)
    (hKφ : HasCompactSupport φ) (hKψ : HasCompactSupport ψ)
    (hφD : ∀ z t,HasDerivAt (fun s=>φ (z,s)) (ψ (z,t)) t) :
    (∫ p,ψ p*actualMultiRootDensity ν f p.1 p.2 ∂μ.prod (volume : Measure ℝ))+
      (∫ p,φ p*actualMultiRootDensityJet ν f d p.1 p.2 ∂μ.prod (volume : Measure ℝ))=0 := by
  have hFM (n) : MemLp (F n) 2 (μ.prod ((volume : Measure ℝ).prod ν)) :=
    (hF n).memLp_of_hasCompactSupport (hKF n)
  have hDM (n) : MemLp (D n) 2 (μ.prod ((volume : Measure ℝ).prod ν)) :=
    (hD n).memLp_of_hasCompactSupport (hKD n)
  obtain ⟨ns,hns,hAe⟩ := actual_product_strong_two_jet_slice_subsequence μ ((volume : Measure ℝ).prod ν) F D f d hFM hDM hf hd hS hSd
  obtain ⟨haM,hbM,_,_⟩ := actual_multi_Marginal_memLp_mass_kinetic μ ν f d hf hd
  have hφM : MemLp φ 2 (μ.prod (volume : Measure ℝ)) := hφ.memLp_of_hasCompactSupport hKφ
  have hψM : MemLp ψ 2 (μ.prod (volume : Measure ℝ)) := hψ.memLp_of_hasCompactSupport hKψ
  have hI1 : Integrable (fun p=>ψ p*actualMultiRootDensity ν f p.1 p.2) (μ.prod (volume : Measure ℝ)) :=
    hψM.integrable_mul haM
  have hI2 : Integrable (fun p=>φ p*actualMultiRootDensityJet ν f d p.1 p.2) (μ.prod (volume : Measure ℝ)) :=
    hφM.integrable_mul hbM
  have hPair : ∀ᵐ z ∂μ,(∫ t,ψ (z,t)*actualMultiRootDensity ν f z t)+
      (∫ t,φ (z,t)*actualMultiRootDensityJet ν f d z t)=0 := by
    filter_upwards [hAe] with z hz
    rcases hz with ⟨hfz,hdz,hFz,hDz,hSz,hSdz⟩
    let G : ActualHilbertCoordinateSobolevField ν V := {
      value := fun p=>f (z,p)
      jet := fun p=>d (z,p)
      approx := fun n p=>F (ns n) (z,p)
      approxJet := fun n p=>D (ns n) (z,p)
      valueMem := hfz
      jetMem := hdz
      approxContinuous := fun n=>(hF (ns n)).comp (Continuous.prodMk_right z)
      approxJetContinuous := fun n=>(hD (ns n)).comp (Continuous.prodMk_right z)
      approxCompact := fun n=>actual_compact_product_field_slice (F (ns n)) (hKF (ns n)) z
      approxJetCompact := fun n=>actual_compact_product_field_slice (D (ns n)) (hKD (ns n)) z
      approxDerivative := fun n t y=>hDer (ns n) z t y
      approxStrong := hSz
      approxJetStrong := hSdz }
    have hKφz := actual_compact_product_field_slice φ hKφ z
    have hKψz := actual_compact_product_field_slice ψ hKψ z
    exact actual_Hilbert_coordinate_field_weak_pair ν G (fun t=>φ (z,t)) (fun t=>ψ (z,t)) (hφD z)
      ((hφ.comp (Continuous.prodMk_right z)).memLp_of_hasCompactSupport hKφz)
      ((hψ.comp (Continuous.prodMk_right z)).memLp_of_hasCompactSupport hKψz) hKφz hKψz
  rw [integral_prod _ hI1,integral_prod _ hI2,←integral_add hI1.integral_prod_left hI2.integral_prod_left]
  rw [integral_congr_ae hPair,integral_zero]

#print axioms actual_Hilbert_coordinate_field_weak_pair
#print axioms actual_multi_coordinate_marginal_weak_partial
end LiebFiniteSpinSewing

