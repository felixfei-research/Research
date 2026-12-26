import NativeFockR148
noncomputable section
set_option maxHeartbeats 900000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι]

def physicalApproxTolerance (m:ℕ):ℝ:=1/((m:ℝ)+1)

theorem physical_approx_tolerance_pos (m:ℕ):0<physicalApproxTolerance m:=by unfold physicalApproxTolerance;positivity

theorem physical_approx_tolerance_antitone {m n:ℕ}(h:m≤n):physicalApproxTolerance n≤physicalApproxTolerance m:=by
  unfold physicalApproxTolerance
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast Nat.succ_le_succ h

theorem physical_approx_tolerance_le_one (m:ℕ):physicalApproxTolerance m≤1:=by
  simpa [physicalApproxTolerance] using physical_approx_tolerance_antitone (Nat.zero_le m)

theorem physical_approx_tolerance_tendsto:Tendsto physicalApproxTolerance atTop (𝓝 0):=
  tendsto_one_div_add_atTop_nhds_zero_nat

structure PhysicalGraphApproximation {q:ℕ}(g:∀ n,PhysicalSectorGraph ι q n) where
  cutoff:ℕ→ℕ
  tests:∀ m n:ℕ,PhysicalSectorTest ι q n
  error_le:∀ m,physicalFockFormNormSq (fun n=>physicalFockTruncatedGraph (cutoff m) (tests m) n-g n)≤physicalApproxTolerance m

def PhysicalGraphApproximation.graph {q:ℕ}{g:∀ n,PhysicalSectorGraph ι q n}(A:PhysicalGraphApproximation g)(m n:ℕ):=
  physicalFockTruncatedGraph (A.cutoff m) (A.tests m) n

def PhysicalGraphApproximation.shifted {q:ℕ}{g:∀ n,PhysicalSectorGraph ι q n}(A:PhysicalGraphApproximation g)(α:ℝ)(m:ℕ):ℝ:=
  truncatedShiftedForm (A.cutoff m) (A.tests m) α

theorem physical_graph_approx_exists {q:ℕ}(g:∀ n,PhysicalSectorGraph ι q n)
    (hg:g∈physicalFockFormDomain ι q):Nonempty (PhysicalGraphApproximation g) := by
  have h(m:ℕ):∃ K:ℕ,∃ F:∀ n,PhysicalSectorTest ι q n,
      physicalFockFormNormSq (fun n=>physicalFockTruncatedGraph K F n-g n)≤physicalApproxTolerance m:=by
    obtain ⟨K,F,_,h⟩:=physical_fock_form_approximation g hg _ (physical_approx_tolerance_pos m)
    exact ⟨K,F,h.le⟩
  choose K F hF using h
  exact ⟨⟨K,F,hF⟩⟩

theorem physical_approx_graph_summable {q:ℕ}{g:∀ n,PhysicalSectorGraph ι q n}(A:PhysicalGraphApproximation g)(m:ℕ):
    Summable (fun n=>physicalSectorGraphNormSq (A.graph m n)):=(physical_truncated_graph_in_domain _ _).2

theorem physical_approx_graph_uniform_norm {q:ℕ}{g:∀ n,PhysicalSectorGraph ι q n}(A:PhysicalGraphApproximation g)
    (hg:Summable (fun n=>physicalSectorGraphNormSq (g n)))(m:ℕ):
    physicalFockFormNormSq (A.graph m)≤2*(1+physicalFockFormNormSq g) := by
  have h:=physical_fock_graph_add_le (fun n=>A.graph m n-g n) g
    (physical_fock_graph_sub_summable _ _ (physical_approx_graph_summable A m) hg) hg
  simp only [sub_add_cancel] at h
  have he:=A.error_le m
  change physicalFockFormNormSq (fun n=>A.graph m n-g n)≤_ at he
  linarith only [h,he,physical_approx_tolerance_le_one m]

theorem physical_approx_graph_cross_norm {q:ℕ}{g:∀ n,PhysicalSectorGraph ι q n}(A B:PhysicalGraphApproximation g)
    (hg:Summable (fun n=>physicalSectorGraphNormSq (g n)))(m l N:ℕ)(hm:N≤m)(hl:N≤l):
    physicalFockFormNormSq (fun n=>A.graph m n-B.graph l n)≤4*physicalApproxTolerance N := by
  have h:=physical_fock_graph_sub_le (fun n=>A.graph m n-g n) (fun n=>B.graph l n-g n)
    (physical_fock_graph_sub_summable _ _ (physical_approx_graph_summable A m) hg)
    (physical_fock_graph_sub_summable _ _ (physical_approx_graph_summable B l) hg)
  simp only [sub_sub_sub_cancel_right] at h
  have ha:=A.error_le m
  have hb:=B.error_le l
  change physicalFockFormNormSq (fun n=>A.graph m n-g n)≤_ at ha
  change physicalFockFormNormSq (fun n=>B.graph l n-g n)≤_ at hb
  linarith only [h,ha,hb,physical_approx_tolerance_antitone hm,physical_approx_tolerance_antitone hl]

def physicalApproxModulus {q:ℕ}(g:∀ n,PhysicalSectorGraph ι q n)(α:ℝ)(N:ℕ):ℝ:=
  √(physicalFormBoundConstant ι α*(4*physicalApproxTolerance N))*
    √(8*physicalFormBoundConstant ι α*(1+physicalFockFormNormSq g))

theorem physical_approx_modulus_tendsto {q:ℕ}(g:∀ n,PhysicalSectorGraph ι q n)(α:ℝ):
    Tendsto (physicalApproxModulus g α) atTop (𝓝 0) := by
  unfold physicalApproxModulus
  have h:Tendsto (fun N=>physicalFormBoundConstant ι α*(4*physicalApproxTolerance N)) atTop (𝓝 (physicalFormBoundConstant ι α*(4*0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.mul physical_approx_tolerance_tendsto)
  have hs: Tendsto (fun N=>√(physicalFormBoundConstant ι α*(4*physicalApproxTolerance N))) atTop (𝓝 0):=by
    simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp h)
  simpa using hs.mul (tendsto_const_nhds (x:=√(8*physicalFormBoundConstant ι α*(1+physicalFockFormNormSq g))))

theorem physical_approx_shifted_cross {q:ℕ}{g:∀ n,PhysicalSectorGraph ι q n}(A B:PhysicalGraphApproximation g)
    (hg:Summable (fun n=>physicalSectorGraphNormSq (g n)))(α:ℝ)(hα:0≤α)(m l N:ℕ)(hm:N≤m)(hl:N≤l):
    |A.shifted α m-B.shifted α l|≤physicalApproxModulus g α N := by
  have h:=physical_full_graph_trunc_continuity (A.cutoff m) (B.cutoff l) (A.tests m) (B.tests l) α hα
  change |A.shifted α m-B.shifted α l|≤√(physicalFormBoundConstant ι α*physicalFockFormNormSq (fun n=>A.graph m n-B.graph l n))*
    √(2*physicalFormBoundConstant ι α*(physicalFockFormNormSq (A.graph m)+physicalFockFormNormSq (B.graph l))) at h
  apply h.trans
  unfold physicalApproxModulus
  have hc:0≤physicalFormBoundConstant ι α:=(physical_form_bound_constant_pos ι α hα).le
  apply mul_le_mul
  · exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (physical_approx_graph_cross_norm A B hg m l N hm hl) hc)
  · apply Real.sqrt_le_sqrt
    have hA:=physical_approx_graph_uniform_norm A hg m
    have hB:=physical_approx_graph_uniform_norm B hg l
    nlinarith only [mul_le_mul_of_nonneg_left (add_le_add hA hB) (show 0≤2*physicalFormBoundConstant ι α by positivity)]
  · exact Real.sqrt_nonneg _
  · exact Real.sqrt_nonneg _

theorem physical_approx_shifted_cauchy {q:ℕ}{g:∀ n,PhysicalSectorGraph ι q n}(A:PhysicalGraphApproximation g)
    (hg:Summable (fun n=>physicalSectorGraphNormSq (g n)))(α:ℝ)(hα:0≤α):CauchySeq (A.shifted α) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨N,hN⟩:∃ N:ℕ,∀ n≥N,physicalApproxModulus g α n<ε:=
    eventually_atTop.mp (physical_approx_modulus_tendsto g α (gt_mem_nhds hε))
  refine ⟨N,?_⟩
  intro m hm l hl
  rw [Real.dist_eq]
  exact (physical_approx_shifted_cross A A hg α hα m l N hm hl).trans_lt (hN N le_rfl)

theorem physical_approx_shifted_same_limit {q:ℕ}{g:∀ n,PhysicalSectorGraph ι q n}(A B:PhysicalGraphApproximation g)
    (hg:Summable (fun n=>physicalSectorGraphNormSq (g n)))(α a b:ℝ)(hα:0≤α)
    (ha:Tendsto (A.shifted α) atTop (𝓝 a))(hb:Tendsto (B.shifted α) atTop (𝓝 b)):a=b := by
  have h:=le_of_tendsto_of_tendsto (ha.sub hb).abs (physical_approx_modulus_tendsto g α)
    (Eventually.of_forall (fun n=>physical_approx_shifted_cross A B hg α hα n n n le_rfl le_rfl))
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))

end NeutralFrohlichFock
