import LiebActualFiniteSignedFillerWeak

/-! Instantiate the actual finite-headed signed pure filler with
the original real normalized Harriman determinants. The individual
wall-distance L² quotients and real weak jets are derived, not
assumed. Positive-mass roots carry literal compact-C1 approximation
and AC projected marginal data; the zero-mass component is zero. -/
set_option maxHeartbeats 3500000
noncomputable section
open MeasureTheory Filter Set Topology Complex
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d M : ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "I" => (Fin (N+1)×Fin (d+1))

structure ActualHarrimanPhysicalInput (d : ℕ) where
  a : ℝ→ℝ
  da : ℝ→ℝ
  m : ℝ
  f : (Fin (d+1)→ℝ)→ℝ
  df : Fin (d+1)→(Fin (d+1)→ℝ)→ℝ
  approx : ℕ→(Fin (d+1)→ℝ)→ℝ
  approxJet : ℕ→Fin (d+1)→(Fin (d+1)→ℝ)→ℝ
  posMass : 0<m
  aMem : MemLp a 2
  daMem : MemLp da 2
  aAC : HasACIntervalRepresentation a da
  aMass : (∫ t,(a t)^2)=m
  fMass : (∫ x,(f x)^2)=m
  fMeasure : Measurable f
  dfMeasure : ∀ j,Measurable (df j)
  fMem : MemLp f 2
  dfMem : ∀ j,MemLp (df j) 2
  approxContinuous : ∀ l,Continuous (approx l)
  approxJetContinuous : ∀ l j,Continuous (approxJet l j)
  approxCompact : ∀ l,HasCompactSupport (approx l)
  approxJetCompact : ∀ l j,HasCompactSupport (approxJet l j)
  approxDerivative : ∀ l j z t,HasDerivAt (fun s=>approx l (j.insertNth s z)) (approxJet l j (j.insertNth t z)) t
  approxStrong : Tendsto (fun l=>∫ x,(approx l x-f x)^2) atTop (𝓝 0)
  approxJetStrong : ∀ j,Tendsto (fun l=>∫ x,(approxJet l j x-df j x)^2) atTop (𝓝 0)

def ActualHarrimanPhysicalInput.config (N : ℕ) (H : ActualHarrimanPhysicalInput d) : ActualPhysicalConfigApprox N d ℝ :=
  actualRealHarrimanConfigApprox H.a H.da H.m H.posMass H.aMem H.daMem H.aAC H.approx H.approxJet H.f H.df
    H.approxContinuous H.approxJetContinuous H.approxCompact H.approxJetCompact H.approxDerivative
    H.fMeasure H.dfMeasure H.fMem H.dfMem H.approxStrong H.approxJetStrong

theorem actual_harriman_physical_config_value (H : ActualHarrimanPhysicalInput d) (x : X) :
    (H.config N).value x=(actualCartesianNormalizedHarriman H.a H.m N H.f x).re := rfl

theorem actual_harriman_physical_config_jet (H : ActualHarrimanPhysicalInput d) (i : I) (x : X) :
    (H.config N).jet i x=(actualCartesianNormalizedHarrimanJet H.a H.m N H.f H.df i x).re := rfl

theorem actual_harriman_physical_input_measurable (H : ActualHarrimanPhysicalInput d) :
    Measurable (H.config N).value ∧ ∀ i,Measurable ((H.config N).jet i) := by
  have hAc := actual_AC_interval_representation_continuous H.a H.da H.daMem H.aAC
  have hAI := (memLp_two_iff_integrable_sq H.aMem.aestronglyMeasurable).mp H.aMem
  let u := actualCartesianHarrimanOrbital H.a H.m (N+1) H.f
  let du (j : Fin (d+1)) (k : Fin (N+1)) := actualCartesianHarrimanOrbitalJet H.a H.m (N+1) H.f H.df k j
  have hU (k : Fin (N+1)) : Measurable (u k) := by
    let b : ℝ := (k:ℕ)-(((N+1:ℕ):ℝ)-1)/2
    let P := actualHarrimanPhaseMultiplier (n:=d) H.a H.m b
    have hP := (actual_Harriman_phase_cartesian_continuity (n:=d) H.a H.m b hAc hAI).1
    have he : u k=(fun x=>P x*(H.f x:ℂ)) := by
      funext x; exact actual_Cartesian_Harriman_orbital_product H.a H.m (N+1) H.f k x
    rw [he]
    exact hP.measurable.mul (Complex.continuous_ofReal.measurable.comp H.fMeasure)
  have hDU (j) (k : Fin (N+1)) : Measurable (du j k) := by
    let b : ℝ := (k:ℕ)-(((N+1:ℕ):ℝ)-1)/2
    let P := actualHarrimanPhaseMultiplier (n:=d) H.a H.m b
    let DP := actualHarrimanPhaseMultiplierJet (n:=d) H.a H.m b
    obtain ⟨hP,hDP⟩ := actual_Harriman_phase_cartesian_continuity (n:=d) H.a H.m b hAc hAI
    have he : du j k=(fun x=>P x*(H.df j x:ℂ)+DP j x*(H.f x:ℂ)) := by
      funext x; exact actual_Cartesian_Harriman_orbital_jet_product H.a H.m (N+1) H.f H.df k j x
    rw [he]
    exact (hP.measurable.mul (Complex.continuous_ofReal.measurable.comp (H.dfMeasure j))).add
      ((hDP j).measurable.mul (Complex.continuous_ofReal.measurable.comp H.fMeasure))
  constructor
  · change Measurable (fun x=>(harrimanSlaterScale H.m N*rawSlater u x).re)
    exact Complex.continuous_re.measurable.comp (measurable_const.mul (actual_column_slater_measurable (fun _ k=>u k) (fun _ k=>hU k)))
  · intro i
    change Measurable (fun x=>(harrimanSlaterScale H.m N*actualConfigurationSlaterJet u du i x).re)
    apply Complex.continuous_re.measurable.comp
    apply measurable_const.mul
    unfold actualConfigurationSlaterJet changedColumnSlater
    apply actual_column_slater_measurable
    intro j k
    by_cases h : j=i.1
    · simp [h,hDU]
    · simp [h,hU]

theorem actual_harriman_physical_input_wall_ratio (H : ActualHarrimanPhysicalInput d)
    (i j : Fin (N+1)) (hij : i≠j) :
    Integrable (fun x=>((H.config N).value x/actualParticleWall i j x)^2) := by
  have h := actual_cartesian_Harriman_wall_ratio_energy H.a H.da H.m H.posMass H.aMass
    H.aMem H.daMem H.aAC H.f H.fMeasure
    ((memLp_two_iff_integrable_sq H.fMem.aestronglyMeasurable).mp H.fMem) H.fMass i j hij
  have he (x : X) : ((H.config N).value x/actualParticleWall i j x)^2=
      (‖actualCartesianNormalizedHarriman H.a H.m N H.f x‖/(x j 0-x i 0))^2 := by
    rw [div_pow,div_pow,actual_particle_wall_formula,actual_harriman_physical_config_value,actual_cartesian_Harriman_real_sq]
  simp_rw [he]
  exact h.1

def actualZeroPhysicalConfig (N d : ℕ) : ActualPhysicalConfigApprox N d ℝ where
  value := 0
  jet := fun _=>0
  approx := fun _=>0
  approxJet := fun _ _=>0
  valueMem := MemLp.zero
  jetMem := fun _=>MemLp.zero
  approxContinuous := fun _=>continuous_const
  approxJetContinuous := fun _ _=>continuous_const
  approxCompact := fun _=>HasCompactSupport.intro isCompact_empty (fun _ _=>rfl)
  approxJetCompact := fun _ _=>HasCompactSupport.intro isCompact_empty (fun _ _=>rfl)
  approxDerivative := fun _ _ _ _ _=>hasDerivAt_const _ _
  approxStrong := by simp
  approxJetStrong := by intro i; simp

def actualHarrimanPhysicalConfigOption (N : ℕ) :
    Option (ActualHarrimanPhysicalInput d)→ActualPhysicalConfigApprox N d ℝ
  | none=>actualZeroPhysicalConfig N d
  | some H=>H.config N

theorem actual_finite_Harriman_signed_filler_physical
    (H : Fin M→Option (ActualHarrimanPhysicalInput d))
    (ε : ℕ→ℝ) (hε : ∀ n,0<ε n) (hεL : Tendsto ε atTop (𝓝 0)) :
    let F := fun k=>actualHarrimanPhysicalConfigOption N (H k)
    let P := actualFiniteConfigApprox F
    let V (x : X) := actualParticleChamberSign N d x*P.root x
    let W (i : I) (x : X) := actualParticleChamberSign N d x*P.rootJet i x
    MemLp V 2 ∧ (∀ i,MemLp (W i) 2) ∧
    ActualConfigurationScalarPair volume (fun φ : ActualScalarSmoothTest X=>φ.value)
      (fun i φ x=>fderiv ℝ φ.value x (actualParticleCoordinateDirection i.1 i.2)) V W ∧
    (∫ x,(V x)^2)=∑ k,∫ x,((F k).value x)^2 ∧
    (∀ i,(∫ x,(W i x)^2)≤∑ k,∫ x,((F k).jet i x)^2) := by
  apply actual_finite_config_signed_filler_weak
  · intro k
    cases h:H k with
    | none => simp [actualHarrimanPhysicalConfigOption,actualZeroPhysicalConfig,h]; exact measurable_const
    | some A => simpa [actualHarrimanPhysicalConfigOption,h] using (actual_harriman_physical_input_measurable (N:=N) A).1
  · intro k i
    cases h:H k with
    | none => simp [actualHarrimanPhysicalConfigOption,actualZeroPhysicalConfig,h]; exact measurable_const
    | some A => simpa [actualHarrimanPhysicalConfigOption,h] using (actual_harriman_physical_input_measurable (N:=N) A).2 i
  · intro k i j hij
    cases h:H k with
    | none => simp [actualHarrimanPhysicalConfigOption,actualZeroPhysicalConfig,h]
    | some A => simpa [actualHarrimanPhysicalConfigOption,h] using actual_harriman_physical_input_wall_ratio A i j hij.ne
  · exact hε
  · exact hεL

#print axioms actual_harriman_physical_config_value
#print axioms actual_harriman_physical_config_jet
#print axioms actual_harriman_physical_input_measurable
#print axioms actual_harriman_physical_input_wall_ratio
#print axioms actualZeroPhysicalConfig
#print axioms actual_finite_Harriman_signed_filler_physical
end LiebFiniteSpinSewing
