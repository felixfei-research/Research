import LLLLandauOriginalMain
namespace LLLCharge
noncomputable section
open MeasureTheory Complex Set
open scoped BigOperators InnerProductSpace Topology
set_option maxHeartbeats 800000

theorem landau_theta_infty {a L : ℝ} (hL : 1≤L) (l : ℤ) :
    ContDiff ℝ ⊤ (landauTheta a L l) := by
  unfold landauTheta
  simp_rw [landau_theta_hol_formula]
  have hh : ContDiff ℝ ⊤ (landauHol a L l) :=
    ((landau_hol_entire hL l).contDiff (n:=⊤)).restrict_scalars ℝ
  have hc : ContDiff ℝ ⊤ (fun p : ℝ × ℝ => (p.1:ℂ)-I*(p.2:ℂ)) :=
    (Complex.ofRealCLM.contDiff.comp contDiff_fst).sub (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd))
  have hwR : ContDiff ℝ ⊤ (fun p : ℝ × ℝ => Real.exp (-p.1^2/2)) := by fun_prop
  have hw : ContDiff ℝ ⊤ (fun p : ℝ × ℝ => (Real.exp (-p.1^2/2):ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hwR
  exact (contDiff_const.mul hw).mul (hh.comp hc)

def landauSmoothCore (L : ℝ) : Submodule ℂ (LandauAmbient L) where
  carrier := {z | ∃ f : ℝ × ℝ → ℂ, ContDiff ℝ ⊤ f ∧ landauTwisted L f ∧ z=landauGraph L f}
  zero_mem' := by
    refine ⟨0,contDiff_const,⟨?_,?_⟩,?_⟩
    · simp
    · simp
    · have H := landau_graph_smul (L:=L) (f:=0) contDiff_const 0
      simpa using H.symm
  add_mem' := by
    rintro _ _ ⟨f,hf,htf,rfl⟩ ⟨g,hg,htg,rfl⟩
    exact ⟨f+g,hf.add hg,landau_twisted_add htf htg,(landau_graph_add (hf.of_le le_top) (hg.of_le le_top)).symm⟩
  smul_mem' := by
    rintro c _ ⟨f,hf,ht,rfl⟩
    exact ⟨c•f,contDiff_const.mul hf,landau_twisted_smul ht c,(landau_graph_smul (hf.of_le le_top) c).symm⟩

theorem landau_smooth_core_le (L : ℝ) : landauSmoothCore L ≤ landauCoreSubmodule L := by
  rintro _ ⟨f,hf,ht,h⟩
  exact ⟨f,hf.of_le le_top,ht,h.symm⟩

theorem landau_smooth_core_contains_whole_ground {M : ℕ} [NeZero M] {a L : ℝ}
    (hL : 1≤L) (ha : 0<a) (hd : a*L=2*Real.pi) (hgrid : (M:ℝ)*a=L)
    (harea : (M:ℝ)*a^2=2*Real.pi) (z : landauGroundSubmodule L) :
    z.1∈landauSmoothCore L := by
  let P := (landauSmoothCore L).comap (landauGroundSubmodule L).subtype
  have H : Submodule.span ℂ (range (landauThetaGround hL hd hgrid)) ≤ P := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,rfl⟩
    exact ⟨landauTheta a L (centeredResidue u),landau_theta_infty hL _,
      landau_theta_twisted hd hgrid _,rfl⟩
  rw [landau_theta_ground_span hL ha hd hgrid harea] at H
  exact H (Submodule.mem_top : z∈(⊤ : Submodule ℂ (landauGroundSubmodule L)))

/-- Even if the Friedrichs form is initially constructed from infinitely
smooth twisted sections, its entire energy-equality space is exactly the
same actual physical theta ground space. No domain equivalence assumption. -/
theorem landau_smooth_closure_ground_exact {M : ℕ} [NeZero M] {a L : ℝ}
    (hL : 1≤L) (ha : 0<a) (hd : a*L=2*Real.pi) (hgrid : (M:ℝ)*a=L)
    (harea : (M:ℝ)*a^2=2*Real.pi) (z : LandauAmbient L) :
    (z∈(landauSmoothCore L).topologicalClosure ∧ landauGraphEnergy z=‖z.1‖^2) ↔
      z ∈ landauGroundSubmodule L := by
  constructor
  · rintro ⟨hz,hE⟩
    have hmem : z∈landauH1 L := closure_mono (landau_smooth_core_le L) hz
    have K := landau_graph_form_all (by linarith : 0≤L) hmem
    rw [hE,landauGraphMass,sub_self] at K
    have h0 : landauGraphFirst z=0 := by
      rw [← norm_eq_zero]
      nlinarith
    exact landau_ground_mem.mpr ⟨hmem,h0⟩
  · intro hz
    have H := landau_ground_mem.mp hz
    have K := landau_graph_form_all (by linarith : 0≤L) H.1
    rw [H.2,norm_zero,zero_pow (by norm_num : (2:ℕ)≠0),landauGraphMass] at K
    exact ⟨Submodule.le_topologicalClosure _ (landau_smooth_core_contains_whole_ground hL ha hd hgrid harea ⟨z,hz⟩),by linarith⟩

#print axioms landau_theta_infty
#print axioms landau_smooth_core_contains_whole_ground
#print axioms landau_smooth_closure_ground_exact
end
end LLLCharge
