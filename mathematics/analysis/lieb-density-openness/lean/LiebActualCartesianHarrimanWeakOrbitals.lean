import LiebActualCartesianHarrimanPhase

/-! Genuine Harriman orbitals in the full physical Cartesian
coordinates. A real physical compact-C1 Sobolev approximation,
together with the derived AC projected marginal, gives the literal
complex orbital weak derivatives by compact multiplier approximation. -/
set_option maxHeartbeats 2700000
noncomputable section
open MeasureTheory Filter Set Topology Complex
open scoped ENNReal RealInnerProductSpace
namespace LiebFiniteSpinSewing
variable {n : ℕ}
local notation "E" => (Fin (n+1)→ℝ)
local notation "Z" => (Fin n→ℝ)

def actualCartesianHarrimanOrbital (a : ℝ→ℝ) (m : ℝ) (N : ℕ) (f : E→ℝ) (k : Fin N) (x : E) :=
  harrimanOrbital a m N (fun p : ℝ×Z=>f ((0:Fin (n+1)).insertNth p.1 p.2)) k (x 0,(0:Fin (n+1)).removeNth x)

def actualCartesianHarrimanOrbitalJet (a : ℝ→ℝ) (m : ℝ) (N : ℕ) (f : E→ℝ) (df : Fin (n+1)→E→ℝ)
    (k : Fin N) (j : Fin (n+1)) (x : E) :=
  harrimanOrbitalDerivative a m N (fun p : ℝ×Z=>f ((0:Fin (n+1)).insertNth p.1 p.2)) k
    (x 0,(0:Fin (n+1)).removeNth x) (df j x) (if j=0 then 1 else 0)

theorem actual_Cartesian_Harriman_orbital_product (a : ℝ→ℝ) (m : ℝ) (N : ℕ) (f : E→ℝ) (k : Fin N) (x : E) :
    actualCartesianHarrimanOrbital a m N f k x=
      actualHarrimanPhaseMultiplier a m ((k:ℕ)-(N-1:ℝ)/2) x*(f x:ℂ) := by
  have hx : (0:Fin (n+1)).insertNth (x 0) ((0:Fin (n+1)).removeNth x)=x := by
    rw [Fin.insertNth_removeNth,Function.update_eq_self]
  unfold actualCartesianHarrimanOrbital actualHarrimanPhaseMultiplier harrimanOrbital
  dsimp only
  rw [hx,actual_normalized_harriman_phase_formula]
  push_cast
  ring

theorem actual_Cartesian_Harriman_orbital_jet_product
    (a : ℝ→ℝ) (m : ℝ) (N : ℕ) (f : E→ℝ) (df : Fin (n+1)→E→ℝ) (k : Fin N) (j : Fin (n+1)) (x : E) :
    actualCartesianHarrimanOrbitalJet a m N f df k j x=
      actualComplexMultiplierJet (actualHarrimanPhaseMultiplier a m ((k:ℕ)-(N-1:ℝ)/2))
        (actualHarrimanPhaseMultiplierJet a m ((k:ℕ)-(N-1:ℝ)/2)) (fun x=>(f x:ℂ)) (fun j x=>(df j x:ℂ)) j x := by
  have hx : (0:Fin (n+1)).insertNth (x 0) ((0:Fin (n+1)).removeNth x)=x := by
    rw [Fin.insertNth_removeNth,Function.update_eq_self]
  unfold actualCartesianHarrimanOrbitalJet harrimanOrbitalDerivative actualComplexMultiplierJet
    actualHarrimanPhaseMultiplier actualHarrimanPhaseMultiplierJet
  dsimp only
  rw [hx,actual_normalized_harriman_phase_formula]
  push_cast
  ring

theorem actual_real_to_complex_memLp
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X→ℝ) (hf : MemLp f 2 μ) :
    MemLp (fun x=>(f x:ℂ)) 2 μ :=
  hf.of_le (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (ae_of_all _ (fun x=>by rw [Complex.norm_real]))

theorem actual_Cartesian_Harriman_orbital_weak_graph
    (a da : ℝ→ℝ) (m : ℝ) (hm : 0<m) (ha : MemLp a 2) (hd : MemLp da 2)
    (hRep : HasACIntervalRepresentation a da) (N : ℕ) (k : Fin N)
    (F : ℕ→E→ℝ) (DF : ℕ→Fin (n+1)→E→ℝ) (f : E→ℝ) (df : Fin (n+1)→E→ℝ)
    (hF : ∀ l,Continuous (F l)) (hDF : ∀ l j,Continuous (DF l j))
    (hKF : ∀ l,HasCompactSupport (F l)) (hKDF : ∀ l j,HasCompactSupport (DF l j))
    (hDer : ∀ l j z t,HasDerivAt (fun s=>F l (j.insertNth s z)) (DF l j (j.insertNth t z)) t)
    (hf : MemLp f 2) (hdf : ∀ j,MemLp (df j) 2)
    (hS : Tendsto (fun l=>∫ x,(F l x-f x)^2) atTop (𝓝 0))
    (hSd : ∀ j,Tendsto (fun l=>∫ x,(DF l j x-df j x)^2) atTop (𝓝 0)) :
    let u := actualCartesianHarrimanOrbital a m N f k
    let du := actualCartesianHarrimanOrbitalJet a m N f df k
    MemLp u 2 ∧ (∀ j,MemLp (du j) 2) ∧ ActualComplexWeakGraph u du ∧
      Tendsto (fun l=>∫ x,‖actualCartesianHarrimanOrbital a m N (F l) k x-u x‖^2) atTop (𝓝 0) ∧
      (∀ j,Tendsto (fun l=>∫ x,‖actualCartesianHarrimanOrbitalJet a m N (F l) (DF l) k j x-du j x‖^2) atTop (𝓝 0)) := by
  let b : ℝ := (k:ℕ)-(N-1:ℝ)/2
  let M := actualHarrimanPhaseMultiplier (n:=n) a m b
  let DM := actualHarrimanPhaseMultiplierJet (n:=n) a m b
  have hAc := actual_AC_interval_representation_continuous a da hd hRep
  have hAI := (memLp_two_iff_integrable_sq ha.aestronglyMeasurable).mp ha
  obtain ⟨hM,hDM⟩ := actual_Harriman_phase_cartesian_continuity (n:=n) a m b hAc hAI
  obtain ⟨K,L,hK,hL,hBM,hBD⟩ := actual_AC_Harriman_phase_bounds (n:=n) a da m b hm ha hd hRep
  have h := actual_physical_complex_C1_multiplier M DM hM hDM (actual_Harriman_phase_cartesian_jet a m b hAc hAI)
    K L hK hL hBM hBD
    (fun l x=>(F l x:ℂ)) (fun l j x=>(DF l j x:ℂ)) (fun x=>(f x:ℂ)) (fun j x=>(df j x:ℂ))
    (fun l=>Complex.continuous_ofReal.comp (hF l)) (fun l j=>Complex.continuous_ofReal.comp (hDF l j))
    (fun l=>(hKF l).comp_left Complex.ofReal_zero) (fun l j=>(hKDF l j).comp_left Complex.ofReal_zero)
    (fun l j z t=>(hDer l j z t).ofReal_comp)
    (actual_real_to_complex_memLp volume f hf) (fun j=>actual_real_to_complex_memLp volume (df j) (hdf j))
    (by simpa only [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs] using hS)
    (fun j=>by simpa only [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs] using hSd j)
  have hU (g : E→ℝ) : actualCartesianHarrimanOrbital a m N g k=(fun x=>M x*(g x:ℂ)) := by
    funext x
    exact actual_Cartesian_Harriman_orbital_product a m N g k x
  have hDU (g : E→ℝ) (dg : Fin (n+1)→E→ℝ) :
      actualCartesianHarrimanOrbitalJet a m N g dg k=
        actualComplexMultiplierJet M DM (fun x=>(g x:ℂ)) (fun j x=>(dg j x:ℂ)) := by
    funext j x
    exact actual_Cartesian_Harriman_orbital_jet_product a m N g dg k j x
  simp_rw [hU,hDU]
  exact h

#print axioms actual_Cartesian_Harriman_orbital_product
#print axioms actual_Cartesian_Harriman_orbital_jet_product
#print axioms actual_real_to_complex_memLp
#print axioms actual_Cartesian_Harriman_orbital_weak_graph
end LiebFiniteSpinSewing

