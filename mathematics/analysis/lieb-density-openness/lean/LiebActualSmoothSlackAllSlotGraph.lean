import LiebActualSmoothSlackSlotGraph

/-! Induct over the actual physical particle set. Every successive
regularized factor multiplies a genuine supported Dirichlet graph;
bounded factor products preserve norm domination by the original
density wavefunction. The exact all-slot product rule follows. -/
set_option maxHeartbeats 1800000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d s : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "J" => Fin (N+1)
local notation "I" => (J×Fin (d+1))
local notation "V" => ActualSpinFibre N s K

def actualSmoothSlackProduct (δ ε κ : ℝ) (r t : ActualPhysicalRootApprox d) (α:J→Fin 2)
    (S:Finset J) (x:X) := actualPhysicalFiniteFactor S (fun j=>actualSmoothSlackValue δ ε κ r t (α j)) x
def actualSmoothSlackProductJet (δ ε κ : ℝ) (r t : ActualPhysicalRootApprox d) (α:J→Fin 2)
    (S:Finset J) (F:ActualPhysicalConfigApprox N d V) (i:I) (x:X) :=
    actualSmoothSlackProduct δ ε κ r t α S x • F.jet i x+
    if i.1∈S then actualSmoothSlackProduct δ ε κ r t α (S.erase i.1) x •
      (actualSmoothSlackDerivative δ ε κ r t (α i.1) i.2 (x i.1) • F.value x) else 0

theorem actual_smooth_slack_product_bounds (δ ε κ : ℝ) (r t : ActualPhysicalRootApprox d) (α:J→Fin 2)
    (S:Finset J) (hδ : 0<δ) (hδ1 : δ≤1) (hε : 0<ε) (hκ : 0<κ) (x:X) :
    0≤actualSmoothSlackProduct δ ε κ r t α S x ∧ actualSmoothSlackProduct δ ε κ r t α S x≤1 := by
  have h (j:J) : 0≤actualSmoothSlackValue δ ε κ r t (α j) (x j) ∧ actualSmoothSlackValue δ ε κ r t (α j) (x j)≤1 := by
    have h := actual_smooth_theta_h_bounds δ ε κ (r.f (x j)) (t.f (x j)) hδ hδ1 hε hκ
    unfold actualSmoothSlackValue actualSmoothSlackFactor
    split
    · exact ⟨h.1,h.2.2.1⟩
    · exact ⟨hδ.le.trans h.2.2.2.1,h.2.2.2.2⟩
  exact ⟨Finset.prod_nonneg (fun j _=>(h j).1),Finset.prod_le_one (fun j _=>(h j).1) (fun j _=>(h j).2)⟩

theorem actual_smooth_slack_product_insert (δ ε κ : ℝ) (r t : ActualPhysicalRootApprox d) (α:J→Fin 2)
    (S:Finset J) (j:J) (hj:j∉S) (x:X) :
    actualSmoothSlackProduct δ ε κ r t α (insert j S) x=
      actualSmoothSlackValue δ ε κ r t (α j) (x j)*actualSmoothSlackProduct δ ε κ r t α S x := by
  simp [actualSmoothSlackProduct,actualPhysicalFiniteFactor,Finset.prod_insert hj]

theorem actual_smooth_slack_product_graph (Ω : Set X) (F : ActualPhysicalConfigApprox N d V)
    (hF : ActualConfigDirichletSupported Ω F) (r t : ActualPhysicalRootApprox d)
    (hr : ∀ x,0≤r.f x) (hR : ∀ᵐ x ∂volume,(r.f x)^2=actualSpinPhysicalDensity F.value x)
    (hSym : ∀ σ : Equiv.Perm J,∀ᵐ x ∂volume,‖F.value (actualPhysicalPermute σ x)‖=‖F.value x‖)
    (δ ε κ : ℝ) (hδ : 0<δ) (hδ1 : δ≤1) (hε : 0<ε) (hκ : 0<κ) (hk : κ≤ε)
    (α:J→Fin 2) (S:Finset J) :
    ActualConfigDirichletGraph Ω (fun x=>actualSmoothSlackProduct δ ε κ r t α S x • F.value x)
      (actualSmoothSlackProductJet δ ε κ r t α S F) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨F,?_,?_,hF⟩
    · funext x; simp [actualSmoothSlackProduct,actualPhysicalFiniteFactor]
    · funext i x; simp [actualSmoothSlackProductJet,actualSmoothSlackProduct,actualPhysicalFiniteFactor]
  | @insert j S hj ih =>
    obtain ⟨G,hGv,hGj,hG⟩ := ih
    have hDom : ∀ᵐ x ∂volume,‖G.value x‖≤‖F.value x‖ := by
      filter_upwards [] with x
      have h := actual_smooth_slack_product_bounds δ ε κ r t α S hδ hδ1 hε hκ x
      rw [hGv,norm_smul,Real.norm_of_nonneg h.1]
      exact mul_le_of_le_one_left (norm_nonneg _) h.2
    have H := actual_smooth_slack_slot_graph Ω F G hG r t hr hR hSym hDom δ ε κ hδ hδ1 hε hκ hk (α j) j
    obtain ⟨Vf,hVf,hVj,hV⟩ := H
    refine ⟨Vf,?_,?_,hV⟩
    · rw [hVf]
      funext x
      rw [hGv,actual_smooth_slack_product_insert δ ε κ r t α S j hj x,smul_smul]
    · rw [hVj]
      funext i x
      rw [hGj,hGv]
      simp only [actualSmoothSlackProductJet,actualSlotMultiplierJet,actual_smooth_slack_product_insert δ ε κ r t α S j hj x,smul_add,smul_smul]
      by_cases he : i.1=j
      · have hnot : i.1∉S := by simpa only [he] using hj
        simp only [if_pos he,if_neg hnot, smul_zero,add_zero,Finset.mem_insert_self,Finset.erase_insert hj]
        rw [show (insert j S).erase i.1=S by rw [he,Finset.erase_insert hj]]
        simp only [he,Finset.mem_insert_self,if_true]
        congr 1
        rw [mul_comm]
      · by_cases hi : i.1∈S
        · have hMem : i.1∈insert j S := Finset.mem_insert_of_mem hi
          have hErase : (insert j S).erase i.1=insert j (S.erase i.1) := Finset.erase_insert_of_ne (Ne.symm he)
          have hj' : j∉S.erase i.1 := fun h=>hj (Finset.mem_of_mem_erase h)
          simp only [if_neg he,zero_mul,zero_smul,add_zero,if_pos hi,if_pos hMem,hErase,
            actual_smooth_slack_product_insert δ ε κ r t α (S.erase i.1) j hj' x,smul_smul,mul_assoc]
        · have hMem : i.1∉insert j S := by simpa only [Finset.mem_insert,he,or_false,false_or] using hi
          simp only [if_neg he,zero_mul,zero_smul,add_zero,if_neg hi,smul_zero,if_neg hMem]
#print axioms actual_smooth_slack_product_bounds
#print axioms actual_smooth_slack_product_insert
#print axioms actual_smooth_slack_product_graph
end LiebFiniteSpinSewing
