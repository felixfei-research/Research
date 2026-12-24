import LiebActualCartesianHarrimanWaveWeak
import LiebActualHarrimanWallEnergy
import LiebActualFiniteChamberGluing

/-! The manuscript's wall trace mechanism on the actual full
Cartesian configuration: transfer the exact mixed-coordinate
Harriman wall-distance quotient to physical Lebesgue measure.
Every distinct particle wall is null by two actual coordinate splits. -/
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Filter Set Topology Complex
open scoped ENNReal
namespace LiebFiniteSpinSewing
variable {N d : ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "Z" => (Fin d→ℝ)
local notation "Y" => (Fin N→E)

def actualCartesianHeadTail (d : ℕ) : (Fin (d+1)→ℝ) ≃ᵐ ℝ×(Fin d→ℝ) :=
  MeasurableEquiv.piFinSuccAbove (fun _=>ℝ) 0

theorem actual_cartesian_head_tail_apply (x : E) :
    actualCartesianHeadTail d x=(x 0,(0:Fin (d+1)).removeNth x) := by
  unfold actualCartesianHeadTail
  rw [MeasurableEquiv.piFinSuccAbove_apply,Fin.insertNthEquiv_symm_apply]

theorem actual_cartesian_head_tail_measure (d : ℕ) :
    MeasurePreserving (actualCartesianHeadTail d) (volume : Measure (Fin (d+1)→ℝ))
      ((volume : Measure ℝ).prod (volume : Measure (Fin d→ℝ))) :=
  volume_preserving_piFinSuccAbove (fun _=>ℝ) 0

def actualCartesianConfigHeadTail (N d : ℕ) :
    (Fin (N+1)→Fin (d+1)→ℝ) ≃ᵐ (Fin (N+1)→ℝ×(Fin d→ℝ)) :=
  MeasurableEquiv.piCongrRight (fun _=>actualCartesianHeadTail d)

theorem actual_cartesian_config_head_tail_apply (x : X) :
    actualCartesianConfigHeadTail N d x=fun i=>(x i 0,(0:Fin (d+1)).removeNth (x i)) := by
  funext i
  exact actual_cartesian_head_tail_apply (x i)

theorem actual_cartesian_config_head_tail_measure (N d : ℕ) :
    MeasurePreserving (actualCartesianConfigHeadTail N d) (volume : Measure (Fin (N+1)→Fin (d+1)→ℝ))
      (Measure.pi (fun _ : Fin (N+1)=>(volume : Measure ℝ).prod (volume : Measure (Fin d→ℝ)))) :=
  measurePreserving_pi (fun _ : Fin (N+1)=>(volume : Measure (Fin (d+1)→ℝ))) _
    (fun _=>actual_cartesian_head_tail_measure d)

theorem actual_cartesian_coordinate_plane_null (a : ℝ) :
    (volume : Measure E) {x | x 0=a}=0 := by
  let e := actualCartesianHeadTail d
  let A : Set (ℝ×Z) := {p | p.1=a}
  have hA : MeasurableSet A := measurableSet_eq_fun measurable_fst measurable_const
  have he : {x : E | x 0=a}=e ⁻¹' A := by
    ext x
    simp [A,e,actual_cartesian_head_tail_apply]
  rw [he,(actual_cartesian_head_tail_measure d).measure_preimage hA.nullMeasurableSet]
  rw [Measure.prod_apply_symm hA]
  have hzero (z : Z) : (volume : Measure ℝ) ((fun t=>(t,z)) ⁻¹' A)=0 := by
    have he' : (fun t=>(t,z)) ⁻¹' A={a} := by ext t; simp [A]
    rw [he',measure_singleton]
  simp_rw [hzero,lintegral_zero]

theorem actual_cartesian_distinct_particle_wall_null (i j : Fin (N+1)) (hij : i≠j) :
    (volume : Measure X) {x | x j 0=x i 0}=0 := by
  obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq hij.symm
  let e := actualParticleSplit (d:=d) i
  let A : Set (Y×E) := {p | p.1 k 0=p.2 0}
  have h1 : Continuous (fun p : Y×E=>p.1 k 0) :=
    (continuous_apply (0:Fin (d+1))).comp ((continuous_apply k).comp continuous_fst)
  have h2 : Continuous (fun p : Y×E=>p.2 0) := (continuous_apply (0:Fin (d+1))).comp continuous_snd
  have hA : MeasurableSet A := measurableSet_eq_fun h1.measurable h2.measurable
  have he : e ⁻¹' {x : X | x j 0=x i 0}=A := by
    ext p
    rcases p with ⟨p,x⟩
    simp [e,A,actualParticleSplit_apply,←hk]
  have hm := (actualParticleSplit_measure (d:=d) i).measure_preimage_emb e.measurableEmbedding {x : X | x j 0=x i 0}
  rw [he] at hm
  rw [←hm,Measure.prod_apply hA]
  have hz (p : Y) : (volume : Measure E) (Prod.mk p ⁻¹' A)=0 := by
    have he' : Prod.mk p ⁻¹' A={x : E | x 0=p k 0} := by
      ext x; simp [A,eq_comm]
    rw [he']
    exact actual_cartesian_coordinate_plane_null (d:=d) _
  simp_rw [hz,lintegral_zero]

theorem actual_cartesian_Harriman_wall_ratio_energy
    (a da : ℝ→ℝ) (m : ℝ) (hm : 0<m) (hMass : (∫ z,(a z)^2)=m)
    (ha : MemLp a 2) (hd : MemLp da 2) (hRep : HasACIntervalRepresentation a da)
    (f : E→ℝ) (hf : Measurable f) (hfI : Integrable (fun x=>(f x)^2)) (hfM : (∫ x,(f x)^2)=m)
    (i j : Fin (N+1)) (hij:i≠j) :
    let F (x : X) := (‖actualCartesianNormalizedHarriman a m N f x‖/(x j 0-x i 0))^2
    Integrable F ∧ (∫ x,F x)≤
      (16*((((N+1).factorial:ℝ)*(2*Real.pi*(N+1)))^2)/
        (((N+1:ℕ):ℝ)*((N+1).factorial:ℝ)))*(∫ z,(da z)^2) := by
  let e := actualCartesianHeadTail d
  let e' := actualCartesianConfigHeadTail N d
  let f' (p : ℝ×Z) := f ((0:Fin (d+1)).insertNth p.1 p.2)
  have he (p : ℝ×Z) : e.symm p=(0:Fin (d+1)).insertNth p.1 p.2 := by
    unfold e actualCartesianHeadTail
    rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
    rfl
  have hfe : f'=f ∘ e.symm := by funext p; rw [Function.comp_apply,he]
  have hfM' : Measurable f' := hfe ▸ hf.comp e.symm.measurable
  have hp := (actual_cartesian_head_tail_measure d).symm e
  have hF' : Integrable (fun p=>(f' p)^2) ((volume : Measure ℝ).prod (volume : Measure Z)) := by
    simp_rw [hfe,Function.comp_apply]
    exact (hp.integrable_comp_emb e.symm.measurableEmbedding).mpr hfI
  have hM' : (∫ p,(f' p)^2 ∂(volume : Measure ℝ).prod (volume : Measure Z))=m := by
    simp_rw [hfe,Function.comp_apply]
    rw [hp.integral_comp e.symm.measurableEmbedding (fun x=>(f x)^2)]
    exact hfM
  have h := actual_harriman_wall_ratio_AC_energy ((volume : Measure ℝ).prod (volume : Measure Z))
    a da m hm hMass ha hd hRep N f' hfM' hF' hM' i j hij
  let G (x : Fin (N+1)→ℝ×Z) := (‖normalizedHarrimanSlater a m N f' x‖/((x j).1-(x i).1))^2
  have hG : (fun x : X=>(‖actualCartesianNormalizedHarriman a m N f x‖/(x j 0-x i 0))^2)=G ∘ e' := by
    funext x
    simp [G,e',actual_cartesian_config_head_tail_apply,actual_cartesian_normalized_Harriman_matches,f']
  dsimp only
  rw [hG]
  have hp' := actual_cartesian_config_head_tail_measure N d
  exact ⟨(hp'.integrable_comp_emb e'.measurableEmbedding).mpr h.1,
    (hp'.integral_comp e'.measurableEmbedding G).trans_le h.2⟩

#print axioms actual_cartesian_head_tail_measure
#print axioms actual_cartesian_config_head_tail_measure
#print axioms actual_cartesian_coordinate_plane_null
#print axioms actual_cartesian_distinct_particle_wall_null
#print axioms actual_cartesian_Harriman_wall_ratio_energy
end LiebFiniteSpinSewing
