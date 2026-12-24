import LiebActualPairReflectionIntegrated

/-! Finite coordinate exchanges telescope to the literal transposition of
the first two particles. The radius is unchanged by every exchange, and
full physical Haar measure is preserved. The iterative bound suffices
with a nonsharp constant depending only on spatial dimension. -/
set_option maxHeartbeats 1500000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {n d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (n+2)→E)
local notation "J" => Fin (d+1)
local notation "I" => (Fin (n+2)×Fin (d+1))

theorem actual_local_energy_add (ell : ℝ) (f g : X→H) (hf : MemLp f 2) (hg : MemLp g 2) :
    actualLocalTubeEnergy ell (fun x=>f x+g x)≤2*actualLocalTubeEnergy ell f+2*actualLocalTubeEnergy ell g := by
  have h := actual_local_energy_sub ell f (fun x=> -g x) hf hg.neg
  simpa only [sub_neg_eq_add,actualLocalTubeEnergy,norm_neg] using h

theorem actual_coordinate_subset_exchange (F : ActualPhysicalConfigApprox (n+1) d H) (k : ℕ)
    (ell : ℝ) (hℓ : 0<ell) (S : Finset J) :
    ∃ e : X≃ᵐ X,MeasurePreserving e volume volume ∧
      (∀ x,actualPhysicalConfigRadius (e x)=actualPhysicalConfigRadius x) ∧
      (∀ x i j,e x i j=if j∈S then x (Equiv.swap (0:Fin (n+2)) 1 i) j else x i j) ∧
      let T := ∑ j : J,(actualLocalTubeEnergy ell (F.approxJet k (0,j))+actualLocalTubeEnergy ell (F.approxJet k (1,j)))
      actualLocalTubeEnergy ell (fun x=>F.approx k x-F.approx k (e x))≤64*ell^2*((2:ℝ)^S.card-1)*T := by
  classical
  let f := F.approx k
  let T := ∑ j : J,(actualLocalTubeEnergy ell (F.approxJet k (0,j))+actualLocalTubeEnergy ell (F.approxJet k (1,j)))
  have hT : 0≤T := Finset.sum_nonneg (fun j _=>add_nonneg (actual_local_energy_nonnegative ell _) (actual_local_energy_nonnegative ell _))
  have hf : MemLp f 2 := (F.approxContinuous k).memLp_of_hasCompactSupport (F.approxCompact k)
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨MeasurableEquiv.refl X,MeasurePreserving.id _,fun _=>rfl,?_,?_⟩
    · intro x i j; simp
    · simp [actualLocalTubeEnergy]
  | @insert j S hj ih =>
    obtain ⟨e,he,hr,ha,hE⟩ := ih
    let r := actualCoordinateReflection (n:=n) j
    let e' := r.trans e
    have hR := actual_coordinate_reflection_measure (n:=n) j
    refine ⟨e',hR.trans he,fun x=>by simp only [e',MeasurableEquiv.trans_apply,hr, r, actual_coordinate_reflection_radius],?_,?_⟩
    · intro x i l
      change e (r x) i l=_
      rw [ha]
      simp only [Finset.mem_insert]
      by_cases hl : l=j
      · subst l
        simp [hj,r,actual_coordinate_reflection_apply]
      · simp only [hl,false_or]
        by_cases h : l∈S <;> simp [h,r,actual_coordinate_reflection_apply,hl]
    · let a := fun x=>f x-f (r x)
      let b := fun x=>f x-f (e x)
      have ham : MemLp a 2 := hf.sub (hf.comp_measurePreserving hR)
      have hbm : MemLp b 2 := hf.sub (hf.comp_measurePreserving he)
      have hsum := actual_local_energy_add ell a (b ∘ r) ham (hbm.comp_measurePreserving hR)
      have hEq : (fun x=>a x+(b ∘ r) x)=(fun x=>f x-f (e' x)) := by
        funext x
        simp only [a,b,e',MeasurableEquiv.trans_apply,Function.comp_apply]
        abel
      rw [hEq,actual_reflection_local_energy_transport ell j b] at hsum
      have hA := actual_pair_reflection_integrated F k j ell hℓ
      have hAj : actualLocalTubeEnergy ell (F.approxJet k (0,j))+actualLocalTubeEnergy ell (F.approxJet k (1,j))≤T :=
        Finset.single_le_sum (f:=fun j=>actualLocalTubeEnergy ell (F.approxJet k (0,j))+actualLocalTubeEnergy ell (F.approxJet k (1,j)))
          (fun j _=>add_nonneg (actual_local_energy_nonnegative ell _) (actual_local_energy_nonnegative ell _)) (Finset.mem_univ j)
      have hAb : actualLocalTubeEnergy ell a≤32*ell^2*T :=
        hA.trans (mul_le_mul_of_nonneg_left hAj (by positivity))
      change actualLocalTubeEnergy ell b≤64*ell^2*((2:ℝ)^S.card-1)*T at hE
      change actualLocalTubeEnergy ell (fun x=>f x-f (e' x))≤64*ell^2*((2:ℝ)^(insert j S).card-1)*T
      rw [Finset.card_insert_of_notMem hj,pow_succ]
      refine hsum.trans ?_
      calc
        _≤2*(32*ell^2*T)+2*(64*ell^2*((2:ℝ)^S.card-1)*T) := by gcongr
        _=64*ell^2*((2:ℝ)^(S.card+1)-1)*T := by rw [pow_succ]; ring

theorem actual_full_particle_exchange_estimate (F : ActualPhysicalConfigApprox (n+1) d H)
    (k : ℕ) (ell : ℝ) (hℓ : 0<ell) :
    let T := ∑ j : J,(actualLocalTubeEnergy ell (F.approxJet k (0,j))+actualLocalTubeEnergy ell (F.approxJet k (1,j)))
    actualLocalTubeEnergy ell (fun x=>F.approx k x-F.approx k (fun i=>x (Equiv.swap (0:Fin (n+2)) 1 i)))≤
      64*ell^2*((2:ℝ)^(d+1)-1)*T := by
  obtain ⟨e,he,hr,ha,hE⟩ := actual_coordinate_subset_exchange F k ell hℓ (Finset.univ : Finset J)
  have heq (x : X) : e x=(fun i=>x (Equiv.swap (0:Fin (n+2)) 1 i)) := by
    ext i j; rw [ha,if_pos (Finset.mem_univ j)]
  simp_rw [heq] at hE
  simpa only [Finset.card_univ,Fintype.card_fin] using hE

#print axioms actual_local_energy_add
#print axioms actual_coordinate_subset_exchange
#print axioms actual_full_particle_exchange_estimate
end LiebFiniteSpinSewing
