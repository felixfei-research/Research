import LiebActualFullSobolevField

/-! Genuine full retained-space Hilbert fibre locality. Slice the
physical compact-smooth approximation along the chosen coordinate;
almost every scalar line has the already-proved Hilbert zero-set
locality. The product measure and measurable norm versions assemble
this to global locality for each actual coordinate jet. -/
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace
namespace LiebFiniteSpinSewing
variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] [SecondCountableTopology Y]
variable (ν : Measure Y) [SFinite ν] [IsFiniteMeasureOnCompacts ν]
local notation "E" => (Fin (n+1)→ℝ)
local notation "Z" => (Fin n→ℝ)

theorem actual_full_Sobolev_fibre_jet_locality (F : ActualFullSobolevField ν n V) (j : Fin (n+1)) :
    ∀ᵐ x ∂volume,F.fibre x=0→F.fibreJet j x=0 := by
  let e := actualRetainedCoordinateSplit j
  let eF := actualFullCoordinateSplit (Y:=Y) j
  let F' (k : ℕ) := F.approx k ∘ eF
  let D' (k : ℕ) := F.approxJet j k ∘ eF
  let f' := F.value ∘ eF
  let d' := F.jet j ∘ eF
  have hMP := actualFullCoordinateSplit_measure ν j
  have hMPe := actualRetainedCoordinateSplit_measure j
  have hFp (k) : Continuous (F' k) := (F.approxContinuous k).comp (actualFullCoordinateSplit_continuous j)
  have hDp (k) : Continuous (D' k) := (F.approxJetContinuous j k).comp (actualFullCoordinateSplit_continuous j)
  have hKFp (k) := actual_coordinate_pullback_hasCompactSupport eF (actualFullCoordinateSplit_symm_continuous j) (F.approx k) (F.approxCompact k)
  have hKDp (k) := actual_coordinate_pullback_hasCompactSupport eF (actualFullCoordinateSplit_symm_continuous j) (F.approxJet j k) (F.approxJetCompact j k)
  have hFM (k) : MemLp (F' k) 2 ((volume : Measure Z).prod ((volume : Measure ℝ).prod ν)) :=
    (hFp k).memLp_of_hasCompactSupport (hKFp k)
  have hDM (k) : MemLp (D' k) 2 ((volume : Measure Z).prod ((volume : Measure ℝ).prod ν)) :=
    (hDp k).memLp_of_hasCompactSupport (hKDp k)
  have hfp := F.valueMem.comp_measurePreserving hMP
  have hdp := (F.jetMem j).comp_measurePreserving hMP
  have hSp : Tendsto (fun k=>∫ p,‖F' k p-f' p‖^2 ∂(volume : Measure Z).prod ((volume : Measure ℝ).prod ν)) atTop (𝓝 0) := by
    apply F.approxStrong.congr'
    filter_upwards [] with k
    exact (hMP.integral_comp eF.measurableEmbedding (fun p=>‖F.approx k p-F.value p‖^2)).symm
  have hSdp : Tendsto (fun k=>∫ p,‖D' k p-d' p‖^2 ∂(volume : Measure Z).prod ((volume : Measure ℝ).prod ν)) atTop (𝓝 0) := by
    apply (F.approxJetStrong j).congr'
    filter_upwards [] with k
    exact (hMP.integral_comp eF.measurableEmbedding (fun p=>‖F.approxJet j k p-F.jet j p‖^2)).symm
  obtain ⟨ns,hns,hAe⟩ := actual_product_strong_two_jet_slice_subsequence (volume : Measure Z)
    ((volume : Measure ℝ).prod ν) F' D' f' d' hFM hDM hfp hdp hSp hSdp
  have hSide : ∀ᵐ z ∂(volume : Measure Z),∀ᵐ t ∂volume,
      F.fibre (e (z,t))=0→F.fibreJet j (e (z,t))=0 := by
    filter_upwards [hAe] with z hz
    rcases hz with ⟨hfz,hdz,hFz,hDz,hSz,hSdz⟩
    let G : ActualHilbertCoordinateSobolevField ν V := {
      value := fun p=>f' (z,p)
      jet := fun p=>d' (z,p)
      approx := fun k p=>F' (ns k) (z,p)
      approxJet := fun k p=>D' (ns k) (z,p)
      valueMem := hfz
      jetMem := hdz
      approxContinuous := fun k=>(hFp (ns k)).comp (Continuous.prodMk_right z)
      approxJetContinuous := fun k=>(hDp (ns k)).comp (Continuous.prodMk_right z)
      approxCompact := fun k=>actual_compact_product_field_slice (F' (ns k)) (hKFp (ns k)) z
      approxJetCompact := fun k=>actual_compact_product_field_slice (D' (ns k)) (hKDp (ns k)) z
      approxDerivative := fun k t y=>by
        simp only [F',D',Function.comp_apply,eF,actualFullCoordinateSplit_apply]
        exact F.approxDerivative j (ns k) z t y
      approxStrong := hSz
      approxJetStrong := hSdz }
    have hEqf (t : ℝ) : G.fibre t=F.fibre (e (z,t)) := by
      have he : (fun y=>G.value (t,y))=fun y=>F.value (e (z,t),y) := by
        funext y
        simp only [G,f',Function.comp_apply,eF,e,actualFullCoordinateSplit_apply,actualRetainedCoordinateSplit_apply]
      unfold ActualHilbertCoordinateSobolevField.fibre ActualFullSobolevField.fibre actualHilbertFibreL2
      rw [he]
    have hEqd (t : ℝ) : G.fibreJet t=F.fibreJet j (e (z,t)) := by
      have he : (fun y=>G.jet (t,y))=fun y=>F.jet j (e (z,t),y) := by
        funext y
        simp only [G,d',Function.comp_apply,eF,e,actualFullCoordinateSplit_apply,actualRetainedCoordinateSplit_apply]
      unfold ActualHilbertCoordinateSobolevField.fibreJet ActualFullSobolevField.fibreJet actualHilbertFibreL2
      rw [he]
    have h := (actual_Hilbert_coordinate_field_fibre_mem_locality ν G).2.2
    simpa only [hEqf,hEqd] using h
  obtain ⟨hu,hw⟩ := actual_full_Sobolev_field_fibre_mem ν F
  let a (p : Z×ℝ) := ‖F.fibre (e p)‖
  let b (p : Z×ℝ) := ‖F.fibreJet j (e p)‖
  have ha : AEMeasurable a ((volume : Measure Z).prod (volume : Measure ℝ)) :=
    (hu.aestronglyMeasurable.norm.comp_quasiMeasurePreserving hMPe.quasiMeasurePreserving).aemeasurable
  have hb : AEMeasurable b ((volume : Measure Z).prod (volume : Measure ℝ)) :=
    ((hw j).aestronglyMeasurable.norm.comp_quasiMeasurePreserving hMPe.quasiMeasurePreserving).aemeasurable
  have hNorm : ∀ᵐ z ∂(volume : Measure Z),∀ᵐ t ∂volume,a (z,t)=0→b (z,t)=0 := by
    simpa only [a,b,norm_eq_zero] using hSide
  have hAE := actual_ae_product_zero_implication (volume : Measure Z) (volume : Measure ℝ) a b ha hb hNorm
  have h := (hMPe.symm e).quasiMeasurePreserving.ae hAE
  simpa only [a,b,e.apply_symm_apply,norm_eq_zero] using h

#print axioms actual_full_Sobolev_fibre_jet_locality
end LiebFiniteSpinSewing

