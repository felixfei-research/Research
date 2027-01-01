import RobinPlanarRigidForm
import RobinThinReflectionEigen
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
open EndoConnected
set_option maxHeartbeats 1000000
theorem H1_smooth_value_add {dim : ℕ} (K : Region dim) {f g : Point dim→ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    H1SmoothValue K (f+g) (hf.add hg)=H1SmoothValue K f hf+H1SmoothValue K g hg := by
  apply Subtype.ext
  exact regionJet_add K f g hf hg
theorem rigid_smooth_bilinear (K : CenteredRegion 2) (U : Point 2≃ₗᵢ[ℝ]Point 2) (b : Point 2) (β : ℝ)
    (f g : Point 2→ℝ) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    robinBilinear (rigidCentered K U b) β (H1SmoothValue (rigidRegion K.region U b)
      (f∘robinRigidHomeo U b) (hf.comp ((robin_rigid_contDiff U b).of_le (by norm_num))))
      (H1SmoothValue (rigidRegion K.region U b) (g∘robinRigidHomeo U b)
      (hg.comp ((robin_rigid_contDiff U b).of_le (by norm_num))))=
    robinBilinear K β (H1SmoothValue K.region f hf) (H1SmoothValue K.region g hg) := by
  let T:=robinRigidHomeo U b
  let J:=rigidCentered K U b
  let Uf:=H1SmoothValue J.region (f∘T) (hf.comp ((robin_rigid_contDiff U b).of_le (by norm_num)))
  let Ug:=H1SmoothValue J.region (g∘T) (hg.comp ((robin_rigid_contDiff U b).of_le (by norm_num)))
  have hF:=rigid_smooth_Q K U b β f hf
  have hG:=rigid_smooth_Q K U b β g hg
  have H:=rigid_smooth_Q K U b β (f+g) (hf.add hg)
  change robinActualQ J β (H1SmoothValue J.region ((f+g)∘T) _)=_ at H
  have he : H1SmoothValue J.region ((f+g)∘T) ((hf.add hg).comp ((robin_rigid_contDiff U b).of_le (by norm_num)))=Uf+Ug :=
    H1_smooth_value_add J.region _ _
  rw [he,H1_smooth_value_add K.region hf hg,robin_Q_polarization,robin_Q_polarization] at H
  change robinActualQ J β Uf=robinActualQ K β (H1SmoothValue K.region f hf) at hF
  change robinActualQ J β Ug=robinActualQ K β (H1SmoothValue K.region g hg) at hG
  change robinBilinear J β Uf Ug=_
  linarith
theorem rigid_eigenvalue_le (K : CenteredRegion 2) (U : Point 2≃ₗᵢ[ℝ]Point 2) (b : Point 2) {β : ℝ} (hβ : 0≤β) (k : ℕ) :
    robinEigenvalue (rigidCentered K U b) β k≤robinEigenvalue K β k := by
  let J:=rigidCentered K U b
  let lam:=robinEigenvalue K β k
  apply le_of_forall_pos_le_add
  intro ε hε
  let E:=lam+ε
  have hE:lam<E:=by dsimp [E]; linarith
  have hlam : 0≤lam:=robin_eigenvalue_nonnegative K hβ k
  have hE0:0<E:=hlam.trans_lt hE
  let δ:=min (1/4:ℝ) ((E-lam)/(4*(1+E)))
  have hδ : 0<δ := by dsimp [δ]; exact lt_min (by norm_num) (div_pos (sub_pos.mpr hE) (by positivity))
  have hδ1 : δ≤1/4:=min_le_left _ _
  have hδ2 : δ≤(E-lam)/(4*(1+E)):=min_le_right _ _
  have hδ3 := (le_div_iff₀ (by positivity : 0<4*(1+E))).mp hδ2
  have hδ4 : (lam+δ)/(1-δ)≤E := by
    apply (div_le_iff₀ (by linarith : 0<1-δ)).mpr
    nlinarith
  obtain ⟨f,hf,hm,hq⟩:=fixed_smooth_trial_approx K hδ ((robin_physical_trial_iff K hβ k hlam).2 le_rfl)
  let u (i : Fin (k+1)):=H1SmoothValue J.region (f i∘robinRigidHomeo U b)
    ((hf i).comp ((robin_rigid_contDiff U b).of_le (by norm_num)))
  have hM : (fun i j=>⟪H1Mass J.region (u i),H1Mass J.region (u j)⟫_ℝ)=
    (fun i j=>⟪H1Mass K.region (H1SmoothValue K.region (f i) (hf i)),H1Mass K.region (H1SmoothValue K.region (f j) (hf j))⟫_ℝ) := by
    funext i j
    exact rigid_smooth_mass_inner K U b _ _ _ _
  have hQ : (fun i j=>robinBilinear J β (u i) (u j))=
    (fun i j=>robinBilinear K β (H1SmoothValue K.region (f i) (hf i)) (H1SmoothValue K.region (f j) (hf j))) := by
    funext i j
    exact rigid_smooth_bilinear K U b β _ _ _ _
  have H:=robin_matrix_trial_perturb J hβ k u (show 0<1-δ by linarith) (show 0≤lam+δ by positivity)
    (fun a=>by rw [hM]; exact hm a) (fun a=>by rw [hQ]; exact hq a)
  exact H.trans hδ4
#print axioms H1_smooth_value_add
#print axioms rigid_smooth_bilinear
#print axioms rigid_eigenvalue_le
end RobinFull
