import LiebActualCartesianHarrimanWallTransfer

/-! Actual signed chamber gluing on the full physical Cartesian
configuration. Distinct particle walls are Lebesgue null, so no
zero trace of gradients is imposed. The finite physical derivative
index set is exactly reindexed to apply the previously proved
smooth-test wall multiplier and quotient estimate. -/
set_option maxHeartbeats 2900000
noncomputable section
open MeasureTheory Filter Set Topology Complex
open scoped ENNReal BigOperators
namespace LiebFiniteSpinSewing
variable {N d : ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "I" => (Fin (N+1)×Fin (d+1))

def actualParticleWall (i j : Fin (N+1)) : X→L[ℝ]ℝ :=
  (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (d+1)=>ℝ) 0).comp
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (N+1)=>E) j) -
  (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (d+1)=>ℝ) 0).comp
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (N+1)=>E) i)

theorem actual_particle_wall_formula (i j : Fin (N+1)) (x : X) :
    actualParticleWall i j x=x j 0-x i 0 := rfl

theorem actual_particle_wall_ae_nonzero (i j : Fin (N+1)) (hij : i≠j) :
    ∀ᵐ x : X,actualParticleWall i j x≠0 := by
  rw [ae_iff]
  simp only [not_not,actual_particle_wall_formula,sub_eq_zero]
  exact actual_cartesian_distinct_particle_wall_null (d:=d) i j hij

def actualOrderedParticleWalls (N : ℕ) : Finset (Fin (N+1)×Fin (N+1)) :=
  Finset.univ.filter (fun p=>p.1<p.2)

def actualParticleChamberSign (N d : ℕ) (x : Fin (N+1)→Fin (d+1)→ℝ) :=
  literalWallSign (∏ p∈actualOrderedParticleWalls N,actualParticleWall p.1 p.2 x)

theorem actual_particle_chamber_sign_formula (x : X) :
    actualParticleChamberSign N d x=
      literalWallSign (∏ p∈actualOrderedParticleWalls N,(x p.2 0-x p.1 0)) := by
  simp only [actualParticleChamberSign,actual_particle_wall_formula]

theorem actual_physical_chamber_sign_gluing
    (V : X→ℝ) (W : I→X→ℝ) (hV : Measurable V) (hW : ∀ j,Measurable (W j))
    (hVI : Integrable (fun x=>(V x)^2)) (hWI : ∀ j,Integrable (fun x=>(W j x)^2))
    (hRatio : ∀ i j : Fin (N+1),i<j→Integrable (fun x=>(V x/actualParticleWall i j x)^2))
    (hWeak : ActualConfigurationScalarPair volume (fun φ : ActualScalarSmoothTest X=>φ.value)
      (fun i φ x=>fderiv ℝ φ.value x (actualParticleCoordinateDirection i.1 i.2)) V W)
    (ε : ℕ→ℝ) (hε : ∀ n,0<ε n) (hεL : Tendsto ε atTop (𝓝 0)) :
    let v (x : X) := actualParticleChamberSign N d x*V x
    let w (i : I) (x : X) := actualParticleChamberSign N d x*W i x
    MemLp v 2 ∧ (∀ i,MemLp (w i) 2) ∧
      ActualConfigurationScalarPair volume (fun φ : ActualScalarSmoothTest X=>φ.value)
        (fun i φ x=>fderiv ℝ φ.value x (actualParticleCoordinateDirection i.1 i.2)) v w ∧
      (∫ x,(v x)^2)=∫ x,(V x)^2 ∧ (∀ i,(∫ x,(w i x)^2)=∫ x,(W i x)^2) := by
  classical
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let J := {p : Fin (N+1)×Fin (N+1) // p.1<p.2}
  let A : Finset J := Finset.univ
  let L (p : J) := actualParticleWall (d:=d) p.1.1 p.1.2
  let E' (j : Fin (Fintype.card I)) := actualParticleCoordinateDirection (d:=d) (e.symm j).1 (e.symm j).2
  have hN (p : J) := actual_particle_wall_ae_nonzero (d:=d) p.1.1 p.1.2 p.2.ne
  have hZ (p : J) : ∀ᵐ x : X,L p x=0→V x=0 := by
    filter_upwards [hN p] with x h hx
    exact (h hx).elim
  have hWZ (p : J) (j : Fin (Fintype.card I)) : ∀ᵐ x : X,L p x=0→W (e.symm j) x=0 := by
    filter_upwards [hN p] with x h hx
    exact (h hx).elim
  have h := actual_finite_chamber_sign_smooth_gluing volume E' L A V (fun j=>W (e.symm j)) hV
    (fun j=>hW (e.symm j)) hVI (fun j=>hWI (e.symm j)) (fun p=>hRatio p.1.1 p.1.2 p.2)
    hZ hWZ (fun j φ=>hWeak (e.symm j) φ) ε hε hεL
  have hProd (x : X) : (∏ p∈A,L p x)=(∏ p∈actualOrderedParticleWalls N,actualParticleWall p.1 p.2 x) := by
    apply Finset.prod_bij (fun p _=>p.1)
    · intro p hp
      simp [actualOrderedParticleWalls,p.2]
    · intro p hp q hq he
      exact Subtype.ext he
    · intro p hp
      have hh : p.1<p.2 := (Finset.mem_filter.mp hp).2
      exact ⟨⟨p,hh⟩,Finset.mem_univ _,rfl⟩
    · intro p hp
      rfl
  dsimp only at h ⊢
  have hS (x : X) : literalWallSign (∏ p∈A,L p x)=actualParticleChamberSign N d x := by
    rw [hProd]
    rfl
  simp_rw [hS] at h
  refine ⟨h.1,fun i=>?_,fun i φ=>?_,h.2.2.2.1,fun i=>?_⟩
  · simpa only [Equiv.symm_apply_apply] using h.2.1 (e i)
  · have hh := h.2.2.1 (e i) φ
    simpa only [E',Equiv.symm_apply_apply] using hh
  · simpa only [Equiv.symm_apply_apply] using h.2.2.2.2 (e i)

#print axioms actual_particle_wall_formula
#print axioms actual_particle_wall_ae_nonzero
#print axioms actual_particle_chamber_sign_formula
#print axioms actual_physical_chamber_sign_gluing
end LiebFiniteSpinSewing
