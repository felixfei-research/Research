import FrohlichActualWeightedSectorGraph
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι]

/-- Complete Hilbert direct sum of literal weak electronic graph
coordinates, weighted by n+1 for the phonon number and mass. -/
abbrev ActualFreeFockGraph (ι:Type*)[Fintype ι][DecidableEq ι](q:ℕ):=
  lp (fun n:ℕ=>actualSectorWeightedSubmodule ι q n) 2

def actualFreeFockRead {q:ℕ}(x:ActualFreeFockGraph ι q)(n:ℕ):PhysicalSectorGraph ι q n:=
  actualSectorGraphRead ι q n (x n)

theorem actual_free_fock_graph_normSq {q:ℕ}(x:ActualFreeFockGraph ι q):
    ‖x‖^2=physicalFockFormNormSq (actualFreeFockRead x):=by
  have H:=lp.norm_rpow_eq_tsum (p:=2) (by norm_num) x
  rw [show (2:ℝ≥0∞).toReal=(2:ℝ) by norm_num] at H
  calc
    _=‖x‖^(2:ℝ):=(Real.rpow_natCast ‖x‖ 2).symm
    _=_:=H.trans (by
      unfold physicalFockFormNormSq
      apply tsum_congr
      intro n
      rw [show (2:ℝ)=(2:ℕ) by norm_num,Real.rpow_natCast,actual_sector_weighted_normSq]
      rfl)

theorem actual_free_fock_read_domain {q:ℕ}(x:ActualFreeFockGraph ι q):
    actualFreeFockRead x∈physicalFockFormDomain ι q:=by
  constructor
  · intro n
    exact (actual_sector_weighted_mem (x n).val).1 (x n).property
  · have H:Summable (fun n:ℕ=>‖x n‖^(2:ℝ)):=
      (lp.memℓp x).summable (by norm_num)
    have hEq(n:ℕ):‖x n‖^(2:ℝ)=physicalSectorGraphNormSq (actualFreeFockRead x n):=by
      rw [show (2:ℝ)=(2:ℕ) by norm_num,Real.rpow_natCast,actual_sector_weighted_normSq]
      rfl
    simp_rw [hEq] at H
    exact H

def actualFreeFockEncode {q:ℕ}(g:∀n,PhysicalSectorGraph ι q n)(hg:g∈physicalFockFormDomain ι q):
    ActualFreeFockGraph ι q:=
  let f:=fun n:ℕ=>(⟨actualSectorGraphEncode (g n),by
    apply (actual_sector_weighted_mem _).2
    rw [actual_sector_graph_read_encode]
    exact hg.1 n⟩:actualSectorWeightedSubmodule ι q n)
  ⟨f,memℓp_gen (by
    change Summable (fun n:ℕ=>‖f n‖^(2:ℝ≥0∞).toReal)
    simp only [ENNReal.toReal_ofNat]
    have hEq(n:ℕ):‖f n‖^(2:ℝ)=physicalSectorGraphNormSq (g n):=by
      rw [show (2:ℝ)=(2:ℕ) by norm_num,Real.rpow_natCast]
      exact actual_sector_graph_encode_normSq _
    simp_rw [hEq]
    exact hg.2)⟩

theorem actual_free_fock_read_encode {q:ℕ}(g:∀n,PhysicalSectorGraph ι q n)(hg:g∈physicalFockFormDomain ι q):
    actualFreeFockRead (actualFreeFockEncode g hg)=g:=by
  funext n
  exact actual_sector_graph_read_encode (g n)

theorem actual_free_fock_encode_read {q:ℕ}(x:ActualFreeFockGraph ι q):
    actualFreeFockEncode (actualFreeFockRead x) (actual_free_fock_read_domain x)=x:=by
  apply Subtype.ext
  funext n
  apply Subtype.ext
  exact actual_sector_graph_encode_read (x n).val

theorem actual_free_fock_read_add {q:ℕ}(x y:ActualFreeFockGraph ι q):
    actualFreeFockRead (x+y)=actualFreeFockRead x+actualFreeFockRead y:=by
  funext n
  change actualSectorGraphRead ι q n ((x n).val+(y n).val)=_
  exact map_add _ _ _

theorem actual_free_fock_read_smul {q:ℕ}(a:ℂ)(x:ActualFreeFockGraph ι q):
    actualFreeFockRead (a•x)=a•actualFreeFockRead x:=by
  funext n
  change actualSectorGraphRead ι q n (a•(x n).val)=_
  exact map_smul _ _ _

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_free_fock_graph_normSq
#print axioms NeutralFrohlichFock.actual_free_fock_read_domain
#print axioms NeutralFrohlichFock.actual_free_fock_read_encode
#print axioms NeutralFrohlichFock.actual_free_fock_encode_read
