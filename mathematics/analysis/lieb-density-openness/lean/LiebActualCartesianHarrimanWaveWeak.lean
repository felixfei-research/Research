import LiebActualConfigurationSlaterWeak

/-! Original Harriman normalized (real-valued after its fixed phase)
Slater wavefunction represented in the actual Cartesian configuration.
Literal changed-column weak jets and strong L² limits are obtained
from the actual compact smooth real root approximations and AC
projected marginal. No determinant weak product rule is assumed. -/
set_option maxHeartbeats 3600000
noncomputable section
open MeasureTheory Filter Set Topology Complex
open scoped ENNReal BigOperators
namespace LiebFiniteSpinSewing
variable {N d : ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "I" => (Fin (N+1)×Fin (d+1))

def actualCartesianNormalizedHarriman (a : ℝ→ℝ) (m : ℝ) (N : ℕ) (f : E→ℝ) (x : Fin (N+1)→E) :=
  harrimanSlaterScale m N*rawSlater (actualCartesianHarrimanOrbital a m (N+1) f) x

def actualCartesianNormalizedHarrimanJet (a : ℝ→ℝ) (m : ℝ) (N : ℕ) (f : E→ℝ)
    (df : Fin (d+1)→E→ℝ) (i : Fin (N+1)×Fin (d+1)) (x : Fin (N+1)→E) :=
  harrimanSlaterScale m N*actualConfigurationSlaterJet (actualCartesianHarrimanOrbital a m (N+1) f)
    (fun j k=>actualCartesianHarrimanOrbitalJet a m (N+1) f df k j) i x

theorem actual_cartesian_normalized_Harriman_matches
    (a : ℝ→ℝ) (m : ℝ) (f : E→ℝ) (x : X) :
    actualCartesianNormalizedHarriman a m N f x=
      normalizedHarrimanSlater a m N (fun p : ℝ×(Fin d→ℝ)=>f ((0:Fin (d+1)).insertNth p.1 p.2))
        (fun i=>(x i 0,(0:Fin (d+1)).removeNth (x i))) := by
  rfl

theorem actual_cartesian_normalized_Harriman_jet_matches
    (a : ℝ→ℝ) (m : ℝ) (f : E→ℝ) (df : Fin (d+1)→E→ℝ) (i : I) (x : X) :
    actualCartesianNormalizedHarrimanJet a m N f df i x=
      normalizedHarrimanColumnDerivative a m N (fun p : ℝ×(Fin d→ℝ)=>f ((0:Fin (d+1)).insertNth p.1 p.2))
        (fun p=>df i.2 ((0:Fin (d+1)).insertNth p.1 p.2)) (if i.2=0 then 1 else 0) i.1
        (fun l=>(x l 0,(0:Fin (d+1)).removeNth (x l))) := by
  unfold actualCartesianNormalizedHarrimanJet normalizedHarrimanColumnDerivative actualConfigurationSlaterJet changedColumnSlater columnSlater
  congr 1
  congr 1
  ext k l
  simp only [Matrix.of_apply]
  by_cases h : l=i.1
  · subst l
    rw [if_pos rfl,if_pos rfl]
    unfold actualCartesianHarrimanOrbitalJet
    rw [Fin.insertNth_removeNth,Function.update_eq_self]
  · rw [if_neg h,if_neg h]
    rfl

theorem actual_cartesian_Harriman_orbital_compact_jet
    (a : ℝ→ℝ) (m : ℝ) (ha : Continuous a) (hI : Integrable (fun t=>(a t)^2)) (N : ℕ)
    (f : E→ℝ) (df : Fin (d+1)→E→ℝ) (k : Fin N)
    (hf : Continuous f) (hdf : ∀ j,Continuous (df j))
    (hKf : HasCompactSupport f) (hKdf : ∀ j,HasCompactSupport (df j))
    (hDer : ∀ j z t,HasDerivAt (fun s=>f (j.insertNth s z)) (df j (j.insertNth t z)) t) :
    let A := actualCartesianHarrimanOrbital a m N f k
    let B := actualCartesianHarrimanOrbitalJet a m N f df k
    Continuous A ∧ (∀ j,Continuous (B j)) ∧ HasCompactSupport A ∧
      (∀ j,HasCompactSupport (B j)) ∧
      ∀ j z t,HasDerivAt (fun s=>A (j.insertNth s z)) (B j (j.insertNth t z)) t := by
  let b : ℝ := (k:ℕ)-(N-1:ℝ)/2
  let M := actualHarrimanPhaseMultiplier (n:=d) a m b
  let DM := actualHarrimanPhaseMultiplierJet (n:=d) a m b
  obtain ⟨hM,hDM⟩ := actual_Harriman_phase_cartesian_continuity (n:=d) a m b ha hI
  have hMD := actual_Harriman_phase_cartesian_jet (n:=d) a m b ha hI
  have hU : actualCartesianHarrimanOrbital a m N f k=(fun x=>M x*(f x:ℂ)) := by
    funext x; exact actual_Cartesian_Harriman_orbital_product a m N f k x
  have hDU : actualCartesianHarrimanOrbitalJet a m N f df k=
      actualComplexMultiplierJet M DM (fun x=>(f x:ℂ)) (fun j x=>(df j x:ℂ)) := by
    funext j x; exact actual_Cartesian_Harriman_orbital_jet_product a m N f df k j x
  simp_rw [hU,hDU]
  refine ⟨hM.mul (Complex.continuous_ofReal.comp hf),fun j=>?_,(hKf.comp_left Complex.ofReal_zero).mul_left,fun j=>?_,fun j z t=>?_⟩
  · exact (hM.mul (Complex.continuous_ofReal.comp (hdf j))).add
      ((hDM j).mul (Complex.continuous_ofReal.comp hf))
  · exact (((hKdf j).comp_left Complex.ofReal_zero).mul_left (f:=M)).add
      ((hKf.comp_left Complex.ofReal_zero).mul_left (f:=DM j))
  · convert (hMD j z t).mul ((hDer j z t).ofReal_comp) using 1
    simp [actualComplexMultiplierJet,M,DM,add_comm]

theorem actual_cartesian_Harriman_normalized_compact_approx
    (a da : ℝ→ℝ) (m : ℝ) (hm : 0<m) (ha : MemLp a 2) (hd : MemLp da 2)
    (hRep : HasACIntervalRepresentation a da)
    (F : ℕ→E→ℝ) (DF : ℕ→Fin (d+1)→E→ℝ) (f : E→ℝ) (df : Fin (d+1)→E→ℝ)
    (hF : ∀ l,Continuous (F l)) (hDF : ∀ l j,Continuous (DF l j))
    (hKF : ∀ l,HasCompactSupport (F l)) (hKDF : ∀ l j,HasCompactSupport (DF l j))
    (hDer : ∀ l j z t,HasDerivAt (fun s=>F l (j.insertNth s z)) (DF l j (j.insertNth t z)) t)
    (hfMeas : Measurable f) (hdfMeas : ∀ j,Measurable (df j)) (hf : MemLp f 2) (hdf : ∀ j,MemLp (df j) 2)
    (hS : Tendsto (fun l=>∫ x,(F l x-f x)^2) atTop (𝓝 0))
    (hSd : ∀ j,Tendsto (fun l=>∫ x,(DF l j x-df j x)^2) atTop (𝓝 0)) :
    let A := actualCartesianNormalizedHarriman a m N f
    let B := actualCartesianNormalizedHarrimanJet a m N f df
    MemLp A 2 ∧ (∀ i,MemLp (B i) 2) ∧ ActualComplexConfigurationWeakGraph A B ∧
      Tendsto (fun l=>∫ x,‖actualCartesianNormalizedHarriman a m N (F l) x-A x‖^2) atTop (𝓝 0) ∧
      (∀ i,Tendsto (fun l=>∫ x,‖actualCartesianNormalizedHarrimanJet a m N (F l) (DF l) i x-B i x‖^2) atTop (𝓝 0)) := by
  let U (l : ℕ) := actualCartesianHarrimanOrbital a m (N+1) (F l)
  let DU (l : ℕ) (j : Fin (d+1)) (k : Fin (N+1)) := actualCartesianHarrimanOrbitalJet a m (N+1) (F l) (DF l) k j
  let u := actualCartesianHarrimanOrbital a m (N+1) f
  let du (j : Fin (d+1)) (k : Fin (N+1)) := actualCartesianHarrimanOrbitalJet a m (N+1) f df k j
  have hAc := actual_AC_interval_representation_continuous a da hd hRep
  have hAI := (memLp_two_iff_integrable_sq ha.aestronglyMeasurable).mp ha
  have hApp (l k) := actual_cartesian_Harriman_orbital_compact_jet a m hAc hAI (N+1) (F l) (DF l) k (hF l) (hDF l) (hKF l) (hKDF l) (hDer l)
  have hOrb (k) := actual_Cartesian_Harriman_orbital_weak_graph a da m hm ha hd hRep (N+1) k F DF f df
    hF hDF hKF hKDF hDer hf hdf hS hSd
  have hMeas (k) : Measurable (u k) := by
    have hM := (actual_Harriman_phase_cartesian_continuity (n:=d) a m ((k:ℕ)-(((N+1:ℕ):ℝ)-1)/2) hAc hAI).1
    have he : u k=(fun x=>actualHarrimanPhaseMultiplier a m ((k:ℕ)-(((N+1:ℕ):ℝ)-1)/2) x*(f x:ℂ)) := by
      funext x; exact actual_Cartesian_Harriman_orbital_product a m (N+1) f k x
    rw [he]
    exact hM.measurable.mul (Complex.continuous_ofReal.measurable.comp hfMeas)
  have hdMeas (j k) : Measurable (du j k) := by
    let b : ℝ := (k:ℕ)-(((N+1:ℕ):ℝ)-1)/2
    let M := actualHarrimanPhaseMultiplier (n:=d) a m b
    let DM := actualHarrimanPhaseMultiplierJet (n:=d) a m b
    obtain ⟨hM,hDM⟩ := actual_Harriman_phase_cartesian_continuity (n:=d) a m b hAc hAI
    have he : du j k=(fun x=>M x*(df j x:ℂ)+DM j x*(f x:ℂ)) := by
      funext x; exact actual_Cartesian_Harriman_orbital_jet_product a m (N+1) f df k j x
    rw [he]
    exact (hM.measurable.mul (Complex.continuous_ofReal.measurable.comp (hdfMeas j))).add
      ((hDM j).measurable.mul (Complex.continuous_ofReal.measurable.comp hfMeas))
  have hRaw := actual_configuration_slater_complete_weak_graph U DU u du
    (fun l k=>(hApp l k).1) (fun l j k=>(hApp l k).2.1 j)
    (fun l k=>(hApp l k).2.2.1) (fun l j k=>(hApp l k).2.2.2.1 j)
    (fun l j k z t=>(hApp l k).2.2.2.2 j z t) hMeas hdMeas
    (fun k=>(hOrb k).1) (fun j k=>(hOrb k).2.1 j)
    (fun k=>(hOrb k).2.2.2.1) (fun j k=>(hOrb k).2.2.2.2 j)
  let c := harrimanSlaterScale m N
  let A (l : ℕ) (x : X) := c*rawSlater (U l) x
  let B (l : ℕ) (i : I) (x : X) := c*actualConfigurationSlaterJet (U l) (DU l) i x
  let v (x : X) := c*rawSlater u x
  let w (i : I) (x : X) := c*actualConfigurationSlaterJet u du i x
  have hUm (l k) : MemLp (U l k) 2 := (hApp l k).1.memLp_of_hasCompactSupport (hApp l k).2.2.1
  have hDUm (l j k) : MemLp (DU l j k) 2 := ((hApp l k).2.1 j).memLp_of_hasCompactSupport ((hApp l k).2.2.2.1 j)
  have hVal (l) := actual_configuration_slater_memLp (U l) (DU l)
    (fun k=>(hApp l k).1.measurable) (fun j k=>((hApp l k).2.1 j).measurable) (hUm l) (hDUm l)
  have hA (l) : MemLp (A l) 2 := (hVal l).1.const_mul c
  have hB (l i) : MemLp (B l i) 2 := ((hVal l).2 i).const_mul c
  have hv : MemLp v 2 := hRaw.1.const_mul c
  have hw (i) : MemLp (w i) 2 := (hRaw.2.1 i).const_mul c
  have hAS : Tendsto (fun l=>∫ x,‖A l x-v x‖^2) atTop (𝓝 0) := by
    exact actual_fixed_complex_multiplier_strong volume (fun _=>c) (fun l=>rawSlater (U l)) (rawSlater u)
      aestronglyMeasurable_const (fun l=>(hVal l).1) hRaw.1 ‖c‖ (norm_nonneg _) (fun _=>le_rfl) hRaw.2.2.2.1
  have hBS (i) : Tendsto (fun l=>∫ x,‖B l i x-w i x‖^2) atTop (𝓝 0) := by
    exact actual_fixed_complex_multiplier_strong volume (fun _=>c) (fun l=>actualConfigurationSlaterJet (U l) (DU l) i)
      (actualConfigurationSlaterJet u du i) aestronglyMeasurable_const (fun l=>(hVal l).2 i)
      (hRaw.2.1 i) ‖c‖ (norm_nonneg _) (fun _=>le_rfl) (hRaw.2.2.2.2 i)
  have hW (l) : ActualComplexConfigurationWeakGraph (A l) (B l) := by
    apply actual_compact_C1_complex_configuration_weak_graph
    · exact continuous_const.mul (actual_column_slater_continuous (fun _ k=>U l k) (fun _ k=>(hApp l k).1))
    · intro i
      apply continuous_const.mul
      unfold actualConfigurationSlaterJet changedColumnSlater
      apply actual_column_slater_continuous
      intro j k
      by_cases h:j=i.1
      · simpa [h] using (hApp l k).2.1 i.2
      · simpa [h] using (hApp l k).1
    · exact (actual_column_slater_compact_support (fun _ k=>U l k) (fun _ k=>(hApp l k).2.2.1)).mul_left
    · intro i
      apply HasCompactSupport.mul_left
      unfold actualConfigurationSlaterJet changedColumnSlater
      apply actual_column_slater_compact_support
      intro j k
      by_cases h:j=i.1
      · simpa [h] using (hApp l k).2.2.2.1 i.2
      · simpa [h] using (hApp l k).2.2.1
    · intro i Y z t
      have h := (actual_slater_any_particle_derivative i.1 (U l) (fun s=>i.2.insertNth s z) t
        (fun k=>DU l i.2 k (i.2.insertNth t z)) Y (fun k=>(hApp l k).2.2.2.2 i.2 z t)).const_mul c
      convert h using 1
      unfold B actualConfigurationSlaterJet changedColumnSlater columnSlater
      congr 1
      congr 1
      ext k j
      simp only [Matrix.of_apply]
      by_cases he : j=i.1
      · subst j; simp
      · simp [he]
  exact ⟨hv,hw,actual_complex_configuration_graph_strong_limit A B v w hA hB hv hw hAS hBS hW,hAS,hBS⟩

#print axioms actual_cartesian_normalized_Harriman_matches
#print axioms actual_cartesian_normalized_Harriman_jet_matches
#print axioms actual_cartesian_Harriman_orbital_compact_jet
#print axioms actual_cartesian_Harriman_normalized_compact_approx
end LiebFiniteSpinSewing
