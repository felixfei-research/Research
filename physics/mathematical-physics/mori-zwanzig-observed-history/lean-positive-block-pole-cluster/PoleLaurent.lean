import PoleResidueContour
import Mathlib.Analysis.Analytic.IsolatedZeros
noncomputable section
namespace MZPoleCluster
open Set Filter Function
open scoped BigOperators Topology
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
def jets (a : ℂ) (g : ℂ→V) (j : ℕ) : V := ((swap dslope a)^[j] g) a

theorem local_negative_split (a : ℂ) (g : ℂ→V) (hg : AnalyticAt ℂ g a)
    (n : ℕ) :
    ∃ b : ℂ→V, AnalyticAt ℂ b a ∧
    ∀ z ≠ a, (z-a)^(-(n:ℤ)) • g z =
      (∑ j ∈ Finset.range n, (z-a)^((j:ℤ)-(n:ℤ)) • jets a g j) + b z := by
  induction n generalizing g with
  | zero =>
    exact ⟨g,hg,by simp⟩
  | succ n ih =>
    have hga : AnalyticAt ℂ (dslope g a) a := by
      obtain ⟨p,hp⟩ := hg
      exact ⟨_,hp.has_fpower_series_dslope_fslope⟩
    obtain ⟨b,hb,h⟩ := ih (dslope g a) hga
    refine ⟨b,hb,?_⟩
    intro z hz
    have hza : z-a ≠ 0 := sub_ne_zero.mpr hz
    have eq : g z = g a + (z-a) • dslope g a z := by
      rw [dslope_of_ne g hz, slope_def_module,smul_inv_smul₀ hza]
      abel
    have H (j : ℕ) : jets a (dslope g a) j = jets a g (j+1) := by
      unfold jets
      rw [Function.iterate_succ_apply]
    have hexp : -(↑(n+1):ℤ)+1 = -(n:ℤ) := by push_cast; ring
    calc
      _ = (z-a)^(-((n+1:ℕ):ℤ)) • g a + (z-a)^(-(n:ℤ)) • dslope g a z := by
        conv_lhs => rw [eq]
        have ee : (z-a)^(-((n+1:ℕ):ℤ)) * (z-a) = (z-a)^(-(n:ℤ)) := by
          rw [← hexp,zpow_add₀ hza,zpow_one]
        rw [smul_add,smul_smul,ee]
      _ = _ := by
        rw [h z hz,Finset.sum_range_succ',← add_assoc]
        congr 1
        have k (j : ℕ) : ((j+1:ℕ):ℤ)-((n+1:ℕ):ℤ) = (j:ℤ)-(n:ℤ) := by push_cast; ring
        simp_rw [k,← H]
        simp [jets,add_comm]
#print axioms local_negative_split

def principalPart (a : ℂ) (n : ℕ) (v : ℕ→V) (z : ℂ) :=
  ∑ j ∈ Finset.range n, (z-a)^((j:ℤ)-(n:ℤ)) • v j

theorem meromorphic_principal_part {a : ℂ} {F : ℂ→V} (h : MeromorphicAt F a) :
    ∃ (n : ℕ) (v : ℕ→V) (b : ℂ→V), AnalyticAt ℂ b a ∧
      ∀ᶠ z in 𝓝[≠] a, F z = principalPart a n v z + b z := by
  obtain ⟨m,g,hg,he⟩ := MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt.mp h
  cases m with
  | ofNat n =>
    refine ⟨0,fun _ => 0,fun z => (z-a)^n • g z, ?_,?_⟩
    · exact ((analyticAt_id.sub analyticAt_const).pow n).smul hg
    · filter_upwards [he] with z hz
      simpa [principalPart] using hz
  | negSucc n =>
    obtain ⟨b,hb,hz⟩ := local_negative_split a g hg (n+1)
    refine ⟨n+1,jets a g,b,hb,?_⟩
    filter_upwards [he,self_mem_nhdsWithin] with z hF ha
    have ha' : z ≠ a := ha
    exact hF.trans (by simpa [principalPart,Int.negSucc_eq] using hz z ha')

#print axioms meromorphic_principal_part
end MZPoleCluster
