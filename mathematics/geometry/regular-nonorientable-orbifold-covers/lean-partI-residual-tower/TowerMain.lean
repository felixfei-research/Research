import TowerNested
import Mathlib.Algebra.Group.Torsion
noncomputable section
open Function
namespace OrbifoldResidual
open Classical
variable {G C X : Type*} [Group G] [Group C] [PseudoMetricSpace X] [MulAction G X]
variable {χ : G→*C}

theorem stage_actual_primes (I : OnePrimeInput (X:=X) χ) (n : ℕ) :
    ∀ p∈(stage I n).primes,Nat.Prime (p+1) := by
  induction n with
  | zero => simp [stage,stageZero]
  | succ n ih =>
    intro p hp
    change p∈stageChoice I (stage I n)::(stage I n).primes at hp
    rcases List.mem_cons.mp hp with rfl|hp
    · exact (goodChoice I (stage I n)).isPrime
    · exact ih p hp

instance tower_normal (I : OnePrimeInput (X:=X) χ) (n : ℕ) :
    (towerSubgroup I n).Normal := inferInstanceAs ((stage I n).map.ker.Normal)

def tower_kernel_quotient (I : OnePrimeInput (X:=X) χ) (n : ℕ) :
    G ⧸ (towerSubgroup I n) ≃* Deck (stage I n).primes := by
  let f := (stage I n).map
  have hf : Surjective f := by
    intro y
    obtain ⟨x,hx⟩ := (stage I n).ontoPositive y
    exact ⟨x,hx⟩
  exact QuotientGroup.quotientKerEquivOfSurjective f hf

theorem tower_residual (I : OnePrimeInput (X:=X) χ) [Nonempty X] :
    ∀ g : G,(∀ n,g∈towerSubgroup I (n+1)) → g=1 := by
  intro g hg
  by_contra hne
  let x : X := Classical.choice inferInstance
  obtain ⟨n,hn⟩ := exists_nat_gt (dist x (g • x))
  have h := (stage I (n+1)).avoid (by omega) g (hg n) hne x
  push_cast at h
  linarith

/-- Generic hyperbolic geometry inputs: finite-order isometries fix a point;
every nontrivial closed geodesic lifts to a nonidentity deck displacement
not exceeding length. -/
structure QuotientGeometry (χ : G→*C) where
  Geodesic : Subgroup G→Type
  length : ∀ N, Geodesic N→ℝ
  finiteOrderFixed : ∀ g : G,IsOfFinOrder g → ∃ x : X,g • x=x
  closedLift : ∀ N,∀ a : Geodesic N, ∃ g∈N,g≠(1:G) ∧ ∃ x : X,
    dist x (g • x)≤length N a
  regularNonorientableCover : Subgroup G→Prop
  surfaceQuotient : ∀ N : Subgroup G, N.Normal → N.FiniteIndex →
    (∀ g∈N,IsOfFinOrder g→g=1) → (∃ g∈N,χ g≠1) → regularNonorientableCover N
  geodesicNonempty : ∀ N : Subgroup G, N.FiniteIndex →
    (∀ g∈N,IsOfFinOrder g→g=1) → Nonempty (Geodesic N)

theorem tower_torsion_free (Q : QuotientGeometry (X:=X) χ)
    (I : OnePrimeInput (X:=X) χ) (n : ℕ) :
    ∀ g∈towerSubgroup I (n+1),IsOfFinOrder g → g=1 := by
  intro g hg hfin
  by_contra hne
  obtain ⟨x,hx⟩ := Q.finiteOrderFixed g hfin
  have h := (stage I (n+1)).avoid (by omega) g hg hne x
  rw [hx,dist_self] at h
  exact (not_lt_of_ge (Nat.cast_nonneg (α:=ℝ) _)) h

theorem tower_finiteIndex (I : OnePrimeInput (X:=X) χ) (n : ℕ) :
    (towerSubgroup I n).FiniteIndex := inferInstanceAs ((stage I n).map.ker.FiniteIndex)

def quotientSystole (Q : QuotientGeometry (X:=X) χ) (N : Subgroup G) : ℝ :=
  sInf (Set.range (Q.length N))

theorem actual_quotient_systole_grows (Q : QuotientGeometry (X:=X) χ)
    (I : OnePrimeInput (X:=X) χ) (n : ℕ) :
    (n:ℝ)+1 ≤ quotientSystole Q (towerSubgroup I (n+1)) := by
  haveI := Q.geodesicNonempty _ (tower_finiteIndex I (n+1)) (tower_torsion_free Q I n)
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨a,rfl⟩
  obtain ⟨g,hg,hne,x,hx⟩ := Q.closedLift _ a
  exact (by simpa using (stage I (n+1)).avoid (by omega) g hg hne x :
    (n:ℝ)+1<dist x (g • x)).le.trans hx

theorem actual_partI_residual_nonorientable_tower [Nonempty X]
    (Q : QuotientGeometry (X:=X) χ) (I : OnePrimeInput (X:=X) χ)
    (r : G) (hr : χ r≠1) :
    let N := fun n=>towerSubgroup I (n+1)
    (∀ n,(N n).Normal ∧ (N n).FiniteIndex ∧ (∀ g∈N n,IsOfFinOrder g→g=1) ∧
      (∃ g∈N n,χ g≠1) ∧ Q.regularNonorientableCover (N n) ∧ (n:ℝ)+1≤quotientSystole Q (N n)) ∧
    (∀ n,N (n+1)<N n) ∧
    (∀ g : G,(∀ n,g∈N n)→g=1) ∧
    (∀ n, Nonempty (G ⧸ N n ≃* Deck (stage I (n+1)).primes)) ∧
    (∀ n,(stage I (n+1)).primes.Nodup ∧ (stage I (n+1)).primes.length=n+1 ∧
      (∀ p∈(stage I (n+1)).primes,Nat.Prime (p+1))) := by
  refine ⟨?_,fun n=>tower_step_strict I (n+1),tower_residual I,
    fun n=>⟨tower_kernel_quotient I (n+1)⟩,fun n=>⟨(stage I (n+1)).nodup,
    (stage I (n+1)).length_exact,stage_actual_primes I (n+1)⟩⟩
  intro n
  let hN := tower_normal I (n+1)
  let hF := tower_finiteIndex I (n+1)
  let hT := tower_torsion_free Q I n
  let hO := tower_orientation_reverser I (n+1) r hr
  exact ⟨hN,hF,hT,hO,Q.surfaceQuotient _ hN hF hT hO,actual_quotient_systole_grows Q I n⟩

#print axioms actual_partI_residual_nonorientable_tower
end OrbifoldResidual
