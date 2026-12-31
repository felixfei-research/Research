import EndoActualRectGraph
open Set Filter MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 2000000

theorem endo_smooth_rect_jet_zero (a b : ℝ) :
    endoSmoothRectJet a b (0 : ℝ×ℝ→ℝ) (contDiff_const) = 0 := by
  simp [endoSmoothRectJet]
  exact MemLp.toLp_zero _

theorem endo_smooth_rect_jet_add (a b : ℝ) (f g : ℝ×ℝ→ℝ)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    endoSmoothRectJet a b (f+g) (hf.add hg) =
      endoSmoothRectJet a b f hf + endoSmoothRectJet a b g hg := by
  have H (v : ℝ×ℝ) :
      (fun z => fderiv ℝ (f+g) z v) =
      (fun z => fderiv ℝ f z v) + (fun z => fderiv ℝ g z v) := by
    funext z
    rw [fderiv_add (hf.differentiable (by norm_num)).differentiableAt
       (hg.differentiable (by norm_num)).differentiableAt]
    rfl
  simp only [endoSmoothRectJet, ← WithLp.toLp_add, Prod.mk_add_mk, ← MemLp.toLp_add]
  congr 6
  · apply (MemLp.toLp_eq_toLp_iff _ _).2
    exact ae_of_all _ fun z => congrFun (H (1,0)) z
  · apply (MemLp.toLp_eq_toLp_iff _ _).2
    exact ae_of_all _ fun z => congrFun (H (0,1)) z

theorem endo_smooth_rect_jet_smul (a b c : ℝ) (f : ℝ×ℝ→ℝ)
    (hf : ContDiff ℝ 1 f) :
    endoSmoothRectJet a b (c • f) (hf.const_smul c) =
      c • endoSmoothRectJet a b f hf := by
  have H (v : ℝ×ℝ) :
      (fun z => fderiv ℝ (c • f) z v) = c • (fun z => fderiv ℝ f z v) := by
    funext z
    rw [fderiv_const_smul (hf.differentiable (by norm_num)).differentiableAt]
    rfl
  simp only [endoSmoothRectJet, ← WithLp.toLp_smul, Prod.smul_mk, ← MemLp.toLp_const_smul]
  congr 6
  · apply (MemLp.toLp_eq_toLp_iff _ _).2
    exact ae_of_all _ fun z => congrFun (H (1,0)) z
  · apply (MemLp.toLp_eq_toLp_iff _ _).2
    exact ae_of_all _ fun z => congrFun (H (0,1)) z

def endoRectCore (a b : ℝ) : Submodule ℝ (EndoRectGraph a b) where
  carrier := {u | ∃ f : ℝ×ℝ→ℝ, ∃ hf : ContDiff ℝ 1 f, u = endoSmoothRectJet a b f hf}
  zero_mem' := ⟨0,contDiff_const,(endo_smooth_rect_jet_zero a b).symm⟩
  add_mem' := by
    rintro u v ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨f+g,hf.add hg,(endo_smooth_rect_jet_add a b f g hf hg).symm⟩
  smul_mem' := by
    rintro c u ⟨f,hf,rfl⟩
    exact ⟨c • f,hf.const_smul c,(endo_smooth_rect_jet_smul a b c f hf).symm⟩

def endoRectH1 (a b : ℝ) : Submodule ℝ (EndoRectGraph a b) := (endoRectCore a b).topologicalClosure

instance (a b : ℝ) : CompleteSpace (endoRectH1 a b) :=
  (Submodule.isClosed_topologicalClosure (endoRectCore a b)).completeSpace_coe

theorem endo_rect_H1_trace_estimate {a b ε : ℝ} (ha : 0<a) (hb : 0<b) (hε : 0<ε)
    (u : endoRectH1 a b) :
    ‖endoRectTraceMap a b u.val‖^2 ≤ (2*a⁻¹+2*b⁻¹+4*ε⁻¹)*‖endoRectMassMap a b u.val‖^2+
       2*ε*(‖endoRectDxMap a b u.val‖^2+‖endoRectDyMap a b u.val‖^2) := by
  have H : IsClosed {v : EndoRectGraph a b | ‖endoRectTraceMap a b v‖^2 ≤
      (2*a⁻¹+2*b⁻¹+4*ε⁻¹)*‖endoRectMassMap a b v‖^2+
       2*ε*(‖endoRectDxMap a b v‖^2+‖endoRectDyMap a b v‖^2)} := by
    apply isClosed_le <;> fun_prop
  apply closure_minimal (s:=((endoRectCore a b):Set _)) _ H u.property
  rintro v ⟨f,hf,rfl⟩
  exact endo_smooth_graph_trace_norm ha hb hε f hf

#print axioms endo_smooth_rect_jet_add
#print axioms endo_smooth_rect_jet_smul
#print axioms endo_rect_H1_trace_estimate
end EndoConnected
