import LiebActualDiagonalSewingFullExchange

/-! The nonnegative physical marginal root has a supported graph and
its *whole* strong Cartesian norm depends continuously on its actual
wave graph. Any a.e. representative of the same physical root has
the same weak jets, so the chosen approximation data do not matter. -/
set_option maxHeartbeats 2000000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "Y" => (Fin N→E)

def actualPhysicalHeadRoot (v : X→H) (x:E) : ℝ := Real.sqrt (∫ y:Y,‖v (Fin.cons x y)‖^2)

theorem actual_head_field_root_eq (G : ActualPhysicalConfigApprox N d H) (x:E) :
    G.headField.rootDensity x=actualPhysicalHeadRoot G.value x := by
  unfold ActualFullSobolevField.rootDensity actualFullRootDensity actualPhysicalHeadRoot
  change Real.sqrt (∫ y:Y,‖G.value (actualPhysicalConsSplit N d (x,y))‖^2)=_
  simp only [actual_physical_cons_split_apply]

theorem actual_physical_head_root_graph (Ω : Set E) (G : ActualPhysicalConfigApprox N d H)
    (hG : ActualConfigDirichletSupported (actualPhysicalProductDomain N Ω) G) :
    ∃ A : ActualPhysicalRootApprox d,ActualRootDirichletSupported Ω A ∧
      A.f=ᵐ[volume] actualPhysicalHeadRoot G.value ∧
      ∀ j,A.df j=ᵐ[volume] G.headField.rootDensityJet j := by
  obtain ⟨A,hA,hf,hd,_,_⟩ := actual_full_head_marginal_Dirichlet_root Ω G.headField (actual_head_field_domain_support Ω G hG)
  refine ⟨A,hA,?_,hd⟩
  filter_upwards [hf] with x hx
  rw [hx,actual_head_field_root_eq]

theorem actual_physical_head_marginal_joint_strong (G : ℕ→ActualPhysicalConfigApprox N d H)
    (G0 : ActualPhysicalConfigApprox N d H)
    (hS : Tendsto (fun n=>∫ x,‖(G n).value x-G0.value x‖^2) atTop (𝓝 0))
    (hJ : ∀ j,Tendsto (fun n=>∫ x,‖(G n).jet (0,j) x-G0.jet (0,j) x‖^2) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ x,(actualPhysicalHeadRoot (G n).value x-actualPhysicalHeadRoot G0.value x)^2) atTop (𝓝 0) ∧
    ∀ j,Tendsto (fun n=>∫ x,((G n).headField.rootDensityJet j x-G0.headField.rootDensityJet j x)^2) atTop (𝓝 0) := by
  let e := actualPhysicalConsSplit N d
  have hp := actual_physical_cons_split_measure N d
  have hF : Tendsto (fun n=>∫ p,‖(G n).headField.value p-G0.headField.value p‖^2 ∂(volume:Measure E).prod (volume:Measure Y)) atTop (𝓝 0) := by
    apply hS.congr'
    filter_upwards [] with n
    exact (hp.integral_comp e.measurableEmbedding (fun x=>‖(G n).value x-G0.value x‖^2)).symm
  have hD j : Tendsto (fun n=>∫ p,‖(G n).headField.jet j p-G0.headField.jet j p‖^2 ∂(volume:Measure E).prod (volume:Measure Y)) atTop (𝓝 0) := by
    apply (hJ j).congr'
    filter_upwards [] with n
    exact (hp.integral_comp e.measurableEmbedding (fun x=>‖(G n).jet (0,j) x-G0.jet (0,j) x‖^2)).symm
  simpa only [actual_head_field_root_eq] using actual_full_Sobolev_marginal_strong volume (fun n=>(G n).headField) G0.headField hF hD

theorem actual_physical_head_root_any_choice_joint (Ω : Set E) (G : ℕ→ActualPhysicalConfigApprox N d H)
    (G0 : ActualPhysicalConfigApprox N d H)
    (hG : ∀ n,ActualConfigDirichletSupported (actualPhysicalProductDomain N Ω) (G n))
    (hG0 : ActualConfigDirichletSupported (actualPhysicalProductDomain N Ω) G0)
    (hS : Tendsto (fun n=>∫ x,‖(G n).value x-G0.value x‖^2) atTop (𝓝 0))
    (hJ : ∀ j,Tendsto (fun n=>∫ x,‖(G n).jet (0,j) x-G0.jet (0,j) x‖^2) atTop (𝓝 0))
    (A : ℕ→ActualPhysicalRootApprox d) (A0 : ActualPhysicalRootApprox d)
    (hAf : ∀ n,(A n).f=ᵐ[volume] actualPhysicalHeadRoot (G n).value)
    (hA0f : A0.f=ᵐ[volume] actualPhysicalHeadRoot G0.value) :
    Tendsto (fun n=>∫ x,((A n).f x-A0.f x)^2) atTop (𝓝 0) ∧
    ∀ j,Tendsto (fun n=>∫ x,((A n).df j x-A0.df j x)^2) atTop (𝓝 0) := by
  choose R hR hRf hRj using fun n=>actual_physical_head_root_graph Ω (G n) (hG n)
  obtain ⟨R0,hR0,hR0f,hR0j⟩ := actual_physical_head_root_graph Ω G0 hG0
  have hAeq n : (A n).f=ᵐ[volume] (R n).f := (hAf n).trans (hRf n).symm
  have hA0eq : A0.f=ᵐ[volume] R0.f := hA0f.trans hR0f.symm
  have hAj n j : (A n).df j=ᵐ[volume] (G n).headField.rootDensityJet j := by
    filter_upwards [hAeq n,actual_root_equality_jet_locality (A n) (R n) j,hRj n j] with x hx hxy hj
    exact (hxy hx).trans hj
  have hA0j j : A0.df j=ᵐ[volume] G0.headField.rootDensityJet j := by
    filter_upwards [hA0eq,actual_root_equality_jet_locality A0 R0 j,hR0j j] with x hx hxy hj
    exact (hxy hx).trans hj
  obtain ⟨hF,hD⟩ := actual_physical_head_marginal_joint_strong G G0 hS hJ
  refine ⟨?_,?_⟩
  · apply hF.congr'
    filter_upwards [] with n
    apply integral_congr_ae
    filter_upwards [hAf n,hA0f] with x hx hy
    rw [hx,hy]
  · intro j
    apply (hD j).congr'
    filter_upwards [] with n
    apply integral_congr_ae
    filter_upwards [hAj n j,hA0j j] with x hx hy
    rw [hx,hy]
#print axioms actual_head_field_root_eq
#print axioms actual_physical_head_root_graph
#print axioms actual_physical_head_marginal_joint_strong
#print axioms actual_physical_head_root_any_choice_joint
end LiebFiniteSpinSewing
