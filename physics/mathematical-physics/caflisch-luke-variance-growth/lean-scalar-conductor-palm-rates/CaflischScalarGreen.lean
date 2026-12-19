import CaflischScalarMeshScales
import CaflischScalarShellSignals
open Set Finset Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace CaflischScalar

variable {Ω Ψ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ψ]

structure ScalarMarkedRows (μ : Measure Ω) (ν : Measure Ψ)
    (d : ℕ) (p : ℝ) where
  A₀ : Ω→Bool
  A : Ω→Lattice d→Bool
  L : Ω→ConditionalMarkLaw ν p (Lattice d)
  Y : Ω→Ψ→ℝ
  hRow : ∀ ω,MemLp (Y ω) 2 ν
  hCoin : ∀ ω j,MemLp (NormCoin ν (L ω) j) 2 ν
  rowInt : Integrable (fun ω=>activeWeight (A₀ ω)*(∫ z,(Y ω z)^2 ∂ν)) μ
  rowSqInt : ∀ j, Integrable (fun ω=>activeWeight (A₀ ω)*(BranchDifference ν (L ω) (Y ω) j)^2) μ
  maskedMeanInt : ∀ j, Integrable (fun ω=>bothWeight A₀ A ω j*BranchDifference ν (L ω) (Y ω) j) μ
  maskedSqInt : ∀ j, Integrable (fun ω=>bothWeight A₀ A ω j*(BranchDifference ν (L ω) (Y ω) j)^2) μ
  toggleInt : ∀ j, Integrable (actualToggle ν A₀ A L Y j) (μ.prod ν)
  branchInt : ∀ j ω, Integrable (branchInfluence (L ω) (Y ω) j) ν
  absentInt : ∀ j ω, Integrable (fun z=>Y ω ((L ω).setBit j false z)) ν
  presentInt : ∀ j ω, Integrable (fun z=>Y ω ((L ω).setBit j true z)) ν

def ScalarMarkedRows.obs {μ : Measure Ω} {ν : Measure Ψ} {d : ℕ} {p : ℝ}
    (E : ScalarMarkedRows μ ν d p) : Set (Ω×Ψ) := {z | E.A₀ z.1=true}

def ScalarMarkedRows.accepted {μ : Measure Ω} {ν : Measure Ψ} {d : ℕ} {p : ℝ}
    (E : ScalarMarkedRows μ ν d p) (z : Ω×Ψ) (j : Lattice d) :=
  E.A z.1 j && (E.L z.1).bit j z.2

noncomputable def ScalarMarkedRows.greenCharge {μ : Measure Ω} {ν : Measure Ψ} {d : ℕ} {p : ℝ}
    (E : ScalarMarkedRows μ ν d p) (G : Ω×Ψ → Position d → ℝ)
    (ghost : Ω×Ψ → Lattice d → Position d) (J : Finset (Lattice d)) :=
  E.obs.indicator (fun z=>∑ j∈J,acceptedWeight E.accepted z j * G z (ghost z j))

/-- Exact independent-binomial lower-tail input for accepted bits. The
activation/ghost split fixes their parameter; the bound is only for the
number of accepted marks in a deterministic finite list not containing the
observer, not for a random Green plateau. -/
def BinomialTail {μ : Measure Ω} {ν : Measure Ψ} {d : ℕ} {p : ℝ}
    (E : ScalarMarkedRows μ ν d p) (r c : ℝ) : Prop :=
  ∀ J : Finset (Lattice d), (0 : Lattice d)∉J →
    MeasurableSet {z | occupancy E.accepted z J < (r/2)*(J.card:ℝ)} ∧
    (μ.prod ν) {z | occupancy E.accepted z J < (r/2)*(J.card:ℝ)} ≤
      ENNReal.ofReal (Real.exp (-c*(J.card:ℝ)))

theorem physical_coarse_green_lower
    {μ : Measure Ω} {ν : Measure Ψ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {d : ℕ} (hd : 2≤d) {p r c a L δ R : ℝ}
    (E : ScalarMarkedRows μ ν d p) (hObs : MeasurableSet E.obs)
    (ha : 0<a) (hObsMass : ENNReal.ofReal a ≤ (μ.prod ν) E.obs)
    (hBin : BinomialTail E r c) (hr : 0<r) (hc : 0<c)
    (hL : 0<L) (hδ : 0<δ) (hδ' : δ≤1/8)
    (hR : 8≤R) (hδR : 2≤δ*R) (hScR : 2≤cellScale d L δ*R)
    (hSmall : (((2*(meshCeiling d L δ)+1)^d:ℕ):ℝ≥0∞) *
      ENNReal.ofReal (Real.exp (-c*((cellWidth d L δ R:ℝ)^d))) ≤ ENNReal.ofReal (a/2))
    (obs : Ω×Ψ→Position d) (ghost : Ω×Ψ→Lattice d→Position d)
    (G : Ω×Ψ → Position d → ℝ) {g : ℝ} (hg : 0<g)
    (hObserver : ∀ z∈E.obs, ‖obs z‖≤1)
    (hGhost : ∀ z j, ‖ghost z j-gridPoint L j‖≤1)
    (hAllG : ∀ z∈E.obs, ∀ x, 0≤G z x)
    (hGreen : ∀ z∈E.obs, ∃ x, (R≤‖x-obs z‖ ∧ ‖x-obs z‖≤2*R) ∧
      ∀ y, ‖y-x‖≤δ*R → g/R^(d-2)≤G z y)
    (hInt : Integrable (E.greenCharge G ghost (physicalShell d (shellCeiling L R) L R)) (μ.prod ν)) :
    (a/2*(g*(r/2)*(cellScale d L δ/2)^d))*R^2 ≤
      ∫ z, E.greenCharge G ghost (physicalShell d (shellCeiling L R) L R) z ∂μ.prod ν := by
  let m := cellWidth d L δ R
  let N := shellCeiling L R
  let M := meshCeiling d L δ
  let J := physicalShell d N L R
  let K₀ := (latticeCube d M).filter (fun k=>coarseCells m k ⊆ J)
  let n := (r/2)*(m:ℝ)^d
  let q := ENNReal.ofReal (Real.exp (-c*((m:ℝ)^d)))
  have hmG := shell_mesh_quantities (show 0<d by omega) hL hδ hR hδR hScR
  rcases hmG with ⟨hm,hN,hM,hScale,hCount,_⟩
  have hNo : (0:Lattice d)∉J := by
    intro hz
    have hh := (Finset.mem_filter.mp hz).2.1
    have hz0 : gridPoint L (0:Lattice d)=0 := by
      ext i
      change L*(((0:Lattice d) i):ℝ)=0
      simp
    rw [hz0,norm_zero] at hh
    linarith
  have hbad k (hk : k∈K₀) :=
    hBin (coarseCells m k) (fun h=>hNo ((Finset.mem_filter.mp hk).2 h))
  have hBad₁ : ∀ k∈K₀, MeasurableSet (poorMesh E.accepted (coarseCells m) k n) := by
    intro k hk
    simpa only [poorMesh,n,coarse_card,Nat.cast_pow] using (hbad k hk).1
  have hBad₂ : ∀ k∈K₀, (μ.prod ν) (poorMesh E.accepted (coarseCells m) k n) ≤ q := by
    intro k hk
    simpa only [poorMesh,n,q,coarse_card,Nat.cast_pow] using (hbad k hk).2
  let Good := E.obs \ ⋃ k∈K₀, poorMesh E.accepted (coarseCells m) k n
  have hGood : MeasurableSet Good := hObs.diff (Finset.measurableSet_biUnion K₀ hBad₁)
  have hK : K₀.card≤(2*M+1)^d :=
    (Finset.card_filter_le _ _).trans_eq (latticeCube_card d M)
  have hBadSmall : (K₀.card:ℝ≥0∞)*q ≤ ENNReal.ofReal (a/2) := by
    refine (mul_le_mul_right' (show (K₀.card:ℝ≥0∞)≤(((2*M+1)^d:ℕ):ℝ≥0∞) by exact_mod_cast hK) q).trans ?_
    exact hSmall
  have hMass0 := good_mesh_mass (μ:=μ.prod ν) E.obs K₀ _ hObsMass hBad₂
  have hMass1 : ENNReal.ofReal (a/2) ≤ (μ.prod ν) Good := by
    refine (ENNReal.le_sub_of_add_le_left (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hBadSmall) ?_).trans hMass0
    refine (add_le_add_right hBadSmall _).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  have hMass : a/2 ≤ (μ.prod ν).real Good := by
    have hfin : (μ.prod ν) Good ≠ ⊤ := measure_ne_top _ _
    have hh := ENNReal.toReal_mono hfin hMass1
    rwa [ENNReal.toReal_ofReal (by positivity)] at hh
  have hR0 : 0<R := by linarith
  have hExt : ∀ z∈E.obs, ∃ k∈K₀, coarseCells m k ⊆ J ∧
      ∀ j∈coarseCells m k, E.accepted z j=true → g/R^(d-2)≤G z (ghost z j) := by
    intro z hz
    obtain ⟨x,hRay,hHigh⟩ := hGreen z hz
    obtain ⟨k,hk,hCube,hInside⟩ := chosen_mesh_is_physical hL hm hR hδ' hN hM hScale
      x (obs z) (hObserver z hz) hRay (ghost z) (hGhost z)
    exact ⟨k,mem_filter.mpr ⟨hk,hCube⟩,hCube,fun j hj _=>hHigh _ (hInside j hj)⟩
  have hCore := common_environment_plateau_expectation E.obs E.accepted J K₀
    (coarseCells m) (fun z j=>G z (ghost z j)) (a:=g/R^(d-2)) (n:=n)
    (div_nonneg hg.le (pow_nonneg hR0.le _)) (by dsimp [n]; positivity)
    hGood hMass hInt (fun z hz _ _=>hAllG z hz _) hExt
  refine (show (a/2*(g*(r/2)*(cellScale d L δ/2)^d))*R^2≤a/2*(g/R^(d-2)*n) from ?_).trans hCore
  have hEq : d-2+2=d := by omega
  have he : R^(d-2)*R^2=R^d := by rw [←pow_add,hEq]
  have hn : (r/2)*((cellScale d L δ/2)*R)^d≤n := mul_le_mul_of_nonneg_left hCount (by positivity)
  have hp := mul_le_mul_of_nonneg_left hn (show 0≤a/2*(g/R^(d-2)) by positivity)
  have hRatio : R^d/R^(d-2)=R^2 :=
    (div_eq_iff (pow_ne_zero _ hR0.ne')).mpr (by rw [mul_comm,he])
  calc
    _ = (a/2*(g*(r/2)*(cellScale d L δ/2)^d))*(R^d/R^(d-2)) := by rw [hRatio]
    _ = a/2*(g/R^(d-2))*((r/2)*((cellScale d L δ/2)*R)^d) := by rw [mul_pow]; ring
    _ ≤ a/2*(g/R^(d-2))*n := hp
    _ = _ := by ring

end CaflischScalar
