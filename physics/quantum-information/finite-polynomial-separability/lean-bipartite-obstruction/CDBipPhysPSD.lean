import CDBipPSD
import CDBipEqualSlices

open Matrix Set Filter Complex
open scoped BigOperators ComplexOrder Topology
noncomputable section
namespace CDBipartite

def physCarrier {r s : ℕ} (h : r+s=4) : Matrix (PairIdx r s) (Fin 5) ℂ :=
  fun i k=>if k=kCount h i then weightIJ i else 0

theorem phys_congr {r s : ℕ} (h : r+s=4) (m : V25) :
    physMatrix h m=physCarrier h * massMatrix m * (physCarrier h).conjTranspose := by
  ext i j
  rw [phys_eq_weighted,Matrix.mul_apply]
  have hright (k : Fin 5) : (physCarrier h).conjTranspose k j =
      if k=kCount h j then weightIJ j else 0 := by
    simp only [physCarrier,Matrix.conjTranspose_apply]
    split_ifs
    · simp [weightIJ,StarMul.star_mul,mul_comm]
    · exact star_zero _
  simp_rw [hright]
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [Matrix.mul_apply]
  simp only [physCarrier,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  ring

theorem local_phys_PSD {r s : ℕ} (h : r+s=4) :
    ∀ᶠ m in 𝓝 momentL, (physMatrix h m).PosSemidef :=
  local_mass_PSD.mono fun m hm => (phys_congr h m).symm ▸ hm.mul_mul_conjTranspose_same (physCarrier h)

def density {I : Type*} [Fintype I] (A : Matrix I I ℂ) := A.PosSemidef ∧ A.trace=1

theorem approach_density {r s : ℕ} (h : r+s=4) {J : V25} (hJ : J∈moments) (t s' ε : ℝ) :
    ∀ᶠ η in 𝓝 (0:ℝ), density (physMatrix h (ell J t s' ε η)) := by
  have hc : Continuous (fun η=>ell J t s' ε η) := by
    unfold ell
    fun_prop
  have he : ell J t s' ε 0=momentL := by simp [ell]
  have hC : Tendsto (fun η=>ell J t s' ε η) (𝓝 0) (𝓝 momentL) := by simpa only [he] using hc.continuousAt (x:=0).tendsto
  exact (hC.eventually (local_phys_PSD h)).mono fun η hη =>
    ⟨hη,by rw [phys_trace,mass_ell hJ,Complex.ofReal_one]⟩

#print axioms approach_density
end CDBipartite
