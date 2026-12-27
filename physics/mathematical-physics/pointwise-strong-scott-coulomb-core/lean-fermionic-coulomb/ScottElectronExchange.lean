import ScottReducingCharacterHamiltonian

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Complex
open scoped ENNReal InnerProductSpace Topology ComplexConjugate
variable {d N s:ℕ}
abbrev SpinSpace (N s:ℕ):=EuclideanSpace ℂ (Fin N→Fin s)
local notation "L" => Lp (SpinSpace N s) 2 (volume:Measure (Space (d+3)))
local notation "G" => Equiv.Perm (Fin N)
set_option maxHeartbeats 1200000

def electronIndexPerm (idx:Fin (d+3)≃Fin N×Fin 3)(σ:G):Equiv.Perm (Fin (d+3)):=
  idx.trans ((σ.prodCongr (Equiv.refl (Fin 3))).trans idx.symm)

def electronCoordinateExchange (idx:Fin (d+3)≃Fin N×Fin 3)(σ:G):
    Space (d+3)≃ₗᵢ[ℝ] Space (d+3):=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (electronIndexPerm idx σ).symm

theorem electron_coordinate_exchange_apply (idx:Fin (d+3)≃Fin N×Fin 3)(σ:G)
    (x:Space (d+3))(i:Fin N)(a:Fin 3):
    electronCoordinateExchange idx σ x (idx.symm (i,a))=x (idx.symm (σ i,a)):=by
  simp [electronCoordinateExchange,electronIndexPerm,Equiv.piCongrLeft']
  rw [idx.apply_symm_apply]
  rfl

theorem electron_coordinate_exchange_mul (idx:Fin (d+3)≃Fin N×Fin 3)(σ τ:G)(x:Space (d+3)):
    electronCoordinateExchange idx τ (electronCoordinateExchange idx σ x)=
      electronCoordinateExchange idx (σ*τ) x:=by
  ext i
  obtain ⟨⟨j,a⟩,rfl⟩:=idx.symm.surjective i
  rw [electron_coordinate_exchange_apply,electron_coordinate_exchange_apply,electron_coordinate_exchange_apply]
  rfl

def spinLabelPerm (σ:G):Equiv.Perm (Fin N→Fin s) where
  toFun f:=f ∘ σ
  invFun f:=f ∘ σ.symm
  left_inv f:=by funext i;simp [Function.comp_def]
  right_inv f:=by funext i;simp [Function.comp_def]

def electronSpinExchange (σ:G):SpinSpace N s≃ₗᵢ[ℂ] SpinSpace N s:=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (spinLabelPerm (s:=s) σ).symm

theorem electron_spin_exchange_apply (σ:G)(v:SpinSpace N s)(f:Fin N→Fin s):
    electronSpinExchange σ v f=v (f ∘ σ):=by
  simp [electronSpinExchange,spinLabelPerm,Equiv.piCongrLeft']

theorem electron_spin_exchange_mul (σ τ:G)(v:SpinSpace N s):
    electronSpinExchange σ (electronSpinExchange τ v)=electronSpinExchange (σ*τ) v:=by
  ext f
  rw [electron_spin_exchange_apply,electron_spin_exchange_apply,electron_spin_exchange_apply]
  congr 1

def electronExchange (idx:Fin (d+3)≃Fin N×Fin 3)(σ:G):L≃ₗᵢ[ℂ] L:=
  physicalSymmetryUnitary (electronCoordinateExchange idx σ) (electronSpinExchange σ)

theorem electron_exchange_ae (idx:Fin (d+3)≃Fin N×Fin 3)(σ:G)(u:L):
    electronExchange idx σ u=ᵐ[volume]
      (fun x=>electronSpinExchange σ (u (electronCoordinateExchange idx σ x))):=
  physical_symmetry_ae _ _ _

theorem electron_exchange_mul (idx:Fin (d+3)≃Fin N×Fin 3)(σ τ:G)(u:L):
    electronExchange idx (σ*τ) u=electronExchange idx σ (electronExchange idx τ u):=by
  apply Lp.ext
  filter_upwards [electron_exchange_ae idx (σ*τ) u,electron_exchange_ae idx σ (electronExchange idx τ u),
    (electronCoordinateExchange idx σ).measurePreserving.quasiMeasurePreserving.ae_eq_comp
      (electron_exchange_ae idx τ u)] with x h1 h2 h3
  rw [h1,h2]
  change electronExchange idx τ u (electronCoordinateExchange idx σ x)=
    electronSpinExchange τ (u (electronCoordinateExchange idx τ (electronCoordinateExchange idx σ x))) at h3
  rw [h3,electron_spin_exchange_mul,electron_coordinate_exchange_mul]

def electronSign (σ:G):ℂ:=((Equiv.Perm.sign σ:ℤ):ℂ)

theorem electron_sign_mul (σ τ:G):electronSign (σ*τ)=electronSign σ*electronSign τ:=by
  simp [electronSign]

theorem electron_sign_cases (σ:G):electronSign σ=1∨electronSign σ= -1:=by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [electronSign,h]

theorem electron_sign_square (σ:G):electronSign σ*electronSign σ=1:=by
  rcases electron_sign_cases σ with h|h <;> rw [h] <;> norm_num

theorem electron_sign_real (σ:G):conj (electronSign σ)=electronSign σ:=by
  rcases electron_sign_cases σ with h|h <;> simp [h]

def fermionicSector (idx:Fin (d+3)≃Fin N×Fin 3):Submodule ℂ L:=
  characterSector (electronExchange idx) electronSign

theorem fermionic_projection (idx:Fin (d+3)≃Fin N×Fin 3)(u:L):
    characterAverage (electronExchange idx) electronSign u ∈ fermionicSector idx:=
  character_average_mem _ _ (electron_exchange_mul idx) electron_sign_mul electron_sign_square u

end
end ScottKinetic
#print axioms ScottKinetic.electron_coordinate_exchange_mul
#print axioms ScottKinetic.electron_spin_exchange_mul
#print axioms ScottKinetic.electron_exchange_mul
#print axioms ScottKinetic.fermionic_projection
