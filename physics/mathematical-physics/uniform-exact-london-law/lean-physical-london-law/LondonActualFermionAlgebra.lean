import LondonActualGroupWeakH1
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6500000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E]
variable {S:Type*} [Fintype S] [DecidableEq S]

def londonPermutationSign (π:Equiv.Perm S):ℂ:=((Equiv.Perm.sign π:ℤˣ):ℤ)

lemma london_permutation_sign_mul (π ρ:Equiv.Perm S):
    londonPermutationSign (π*ρ)=londonPermutationSign π*londonPermutationSign ρ:=by
  unfold londonPermutationSign
  rw [Equiv.Perm.sign_mul,Units.val_mul,Int.cast_mul]

lemma london_permutation_sign_sq (π:Equiv.Perm S):londonPermutationSign π*londonPermutationSign π=1:=by
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with H|H <;> simp [londonPermutationSign,H]

lemma london_permutation_sign_norm (π:Equiv.Perm S):‖londonPermutationSign π‖=1:=by
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with H|H <;> simp [londonPermutationSign,H]

def londonAssignedCoordinates (y:S→E)(π:Equiv.Perm S)(x:S→E):S→E:=fun i=>x (π i)-y i

def londonSpinPermuted (π:Equiv.Perm S)(s:S→Fin 2):S→Fin 2:=fun i=>s (π i)

def londonFermionNormalization (S:Type*) [Fintype S] [DecidableEq S]:ℝ:=
    (Real.sqrt (Fintype.card (Equiv.Perm S):ℝ))⁻¹

def londonFermionTerm (y:S→E)(F:(S→E)→ℝ)(ζ:(S→Fin 2)→ℂ)(π:Equiv.Perm S)
    (x:S→E)(s:S→Fin 2):ℂ:=
  londonPermutationSign π*(F (londonAssignedCoordinates y π x):ℂ)*ζ (londonSpinPermuted π s)

def londonFermionTrial (y:S→E)(F:(S→E)→ℝ)(ζ:(S→Fin 2)→ℂ)(x:S→E)(s:S→Fin 2):ℂ:=
  (londonFermionNormalization S:ℂ)*∑π:Equiv.Perm S,londonFermionTerm y F ζ π x s

/-- Literal signed antisymmetrization of the original spatial trial
with an arbitrary complex spin tensor. Simultaneous relabeling of
positions and spins gives exactly the fermionic sign. -/
theorem actual_london_fermionic_antisymmetry (y:S→E)(F:(S→E)→ℝ)
    (ζ:(S→Fin 2)→ℂ)(τ:Equiv.Perm S)(x:S→E)(s:S→Fin 2):
    londonFermionTrial y F ζ (fun i=>x (τ i)) (londonSpinPermuted τ s)=
       londonPermutationSign τ*londonFermionTrial y F ζ x s:=by
  unfold londonFermionTrial
  have hTerm:∀π:Equiv.Perm S,
      londonFermionTerm y F ζ π (fun i=>x (τ i)) (londonSpinPermuted τ s)=
      londonPermutationSign τ*londonFermionTerm y F ζ (τ*π) x s:=by
    intro π
    unfold londonFermionTerm
    rw [london_permutation_sign_mul]
    have h1:londonAssignedCoordinates y π (fun i=>x (τ i))=londonAssignedCoordinates y (τ*π) x:=rfl
    have h2:londonSpinPermuted π (londonSpinPermuted τ s)=londonSpinPermuted (τ*π) s:=rfl
    rw [h1,h2]
    calc
      _=londonPermutationSign τ*londonPermutationSign τ*(londonPermutationSign π*(F (londonAssignedCoordinates y (τ*π) x):ℂ)*ζ (londonSpinPermuted (τ*π) s)):=by rw [london_permutation_sign_sq];ring
      _=_:=by ring
  simp_rw [hTerm,←Finset.mul_sum]
  rw [show (∑π:Equiv.Perm S,londonFermionTerm y F ζ (τ*π) x s)=∑π:Equiv.Perm S,londonFermionTerm y F ζ π x s from Equiv.sum_comp (Equiv.mulLeft τ) (fun π=>londonFermionTerm y F ζ π x s)]
  ring

/-- Disjoint nuclear site radii imply no overlap between distinct
actual label assignments. This is a pointwise support result for
the spatial function, not an assumed signed orthogonality. -/
lemma actual_london_assignment_disjoint (y:S→E)(r:S→ℝ)
    (hsep:∀ (i j : S), i ≠ j → (r i + r j ≤ ‖y i - y j‖))
    (F:(S→E)→ℝ)(hF:∀x i,r i≤‖x i‖→F x=0)
    (π ρ:Equiv.Perm S)(hne:π≠ρ)(x:S→E):
    F (londonAssignedCoordinates y π x)=0 ∨ F (londonAssignedCoordinates y ρ x)=0:=by
  by_contra h
  push_neg at h
  have hI:∃i:S,π i≠ρ i:=by
    by_contra hn;push_neg at hn;exact hne (Equiv.Perm.ext hn)
  obtain ⟨i,hi⟩:=hI
  let j:=ρ.symm (π i)
  have hj:j≠i:=by
    intro H
    have H1:ρ j=π i:=ρ.apply_symm_apply _
    exact hi (by rw [H] at H1;exact H1.symm)
  have hL:‖x (π i)-y i‖<r i:=by
    by_contra H;exact h.1 (hF _ i (le_of_not_gt H))
  have hR:‖x (ρ j)-y j‖<r j:=by
    by_contra H;exact h.2 (hF _ j (le_of_not_gt H))
  have H:ρ j=π i:=ρ.apply_symm_apply _
  rw [H] at hR
  have hT:‖y i-y j‖≤‖x (π i)-y i‖+‖x (π i)-y j‖:=by
    have HH:=norm_sub_le (x (π i)-y j) (x (π i)-y i)
    rw [show (x (π i)-y j)-(x (π i)-y i)=y i-y j by abel,add_comm] at HH
    exact HH
  linarith [hsep i j hj.symm]

lemma london_disjoint_complex_sum_sq {T:Type*} [Fintype T] [DecidableEq T](u:T→ℂ)
    (hu:∀p q,p≠q→u p=0∨u q=0):
    ‖∑p,u p‖^2=∑p,‖u p‖^2:=by
  by_cases H:∀p,u p=0
  · simp [H]
  · push_neg at H
    obtain ⟨p,hp⟩:=H
    have hn:∀q,q≠p→u q=0:=fun q hq=>(hu q p hq).resolve_right hp
    rw [Fintype.sum_eq_single p hn,Fintype.sum_eq_single p (fun q hq=>by rw [hn q hq];simp)]

/-- Squared amplitude of the true antisymmetric position/spin wave
is exactly the diagonal sum of assigned-sector densities. The
cross terms vanish even pointwise because supports are disjoint. -/
theorem actual_london_fermion_trial_density (y:S→E)(r:S→ℝ)
    (hsep:∀ (i j : S), i ≠ j → (r i + r j ≤ ‖y i - y j‖))
    (F:(S→E)→ℝ)(hF:∀x i,r i≤‖x i‖→F x=0)
    (ζ:(S→Fin 2)→ℂ)(x:S→E)(s:S→Fin 2):
    ‖londonFermionTrial y F ζ x s‖^2=
      ((Fintype.card (Equiv.Perm S):ℝ))⁻¹*∑π:Equiv.Perm S,
        (F (londonAssignedCoordinates y π x))^2*‖ζ (londonSpinPermuted π s)‖^2:=by
  let u:=fun π=>londonFermionTerm y F ζ π x s
  have hU:∀π ρ:Equiv.Perm S,π≠ρ→u π=0∨u ρ=0:=by
    intro π ρ hne
    rcases actual_london_assignment_disjoint y r hsep F hF π ρ hne x with H|H
    · left;simp [u,londonFermionTerm,H]
    · right;simp [u,londonFermionTerm,H]
  have hN:0<(Fintype.card (Equiv.Perm S):ℝ):=by exact_mod_cast Fintype.card_pos
  have hNs:‖(londonFermionNormalization S:ℂ)‖^2=(Fintype.card (Equiv.Perm S):ℝ)⁻¹:=by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by unfold londonFermionNormalization;positivity),londonFermionNormalization,inv_pow,Real.sq_sqrt hN.le]
  unfold londonFermionTrial
  change ‖(londonFermionNormalization S:ℂ)*∑π,u π‖^2=_
  rw [norm_mul,mul_pow,hNs,london_disjoint_complex_sum_sq u hU]
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  unfold u londonFermionTerm
  rw [norm_mul,norm_mul,london_permutation_sign_norm,one_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

#print axioms actual_london_fermionic_antisymmetry
#print axioms actual_london_assignment_disjoint
#print axioms actual_london_fermion_trial_density
end
end LondonLower
