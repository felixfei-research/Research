import Enclosing
namespace TruncatedCircumradius
open Set
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
def contactVectors (K : Set V) (c : V) : Set V :=
  (fun x => x-c) '' (K ∩ {x | ‖x-c‖ = radiusFrom K c})
theorem zero_mem_closed_contact_hull {K : Set V} (hK : IsCompact K) (hn : K.Nonempty)
    {c : V} (hmin : ∀ d, radiusFrom K c ≤ radiusFrom K d) :
    (0 : V) ∈ closure (convexHull ℝ (contactVectors K c)) := by
  by_contra hn0
  obtain ⟨F,δ,hδ,hF⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ (contactVectors K c)).closure isClosed_closure hn0
  have hδ0 : 0 < δ := by simpa using hδ
  let r := radiusFrom K c
  let v := (InnerProductSpace.toDual ℝ V).symm F
  have hf (x : V) : F (x-c) = @inner ℝ V _ (x-c) v := by
    rw [real_inner_comm]
    exact (InnerProductSpace.toDual_symm_apply).symm
  let bad := K ∩ {x | F (x-c) ≤ δ}
  have hv : IsCompact bad := hK.inter_right (isClosed_le
    (F.continuous.comp (continuous_id.sub continuous_const)) continuous_const)
  obtain ⟨s,hs,hsbound⟩ : ∃ s < r, ∀ x ∈ bad, ‖x-c‖ ≤ s := by
    by_cases H : bad.Nonempty
    · obtain ⟨y,hy,hyr,hym⟩ := radiusFrom_attained hv H c
      have hy' : y ∈ K ∧ F (y-c) ≤ δ := hy
      obtain ⟨_,_,_,hmax⟩ := radiusFrom_attained hK hn c
      have hle := hmax y hy'.1
      have hlt : ‖y-c‖ < r := by
        refine lt_of_le_of_ne hle ?_
        intro heq
        exact (not_lt_of_ge hy'.2) (hF _ (subset_closure (subset_convexHull ℝ _
          (show y-c ∈ contactVectors K c from ⟨y,⟨hy'.1,heq⟩,rfl⟩))))
      exact ⟨‖y-c‖,hlt,fun x hx => hyr ▸ hym x hx⟩
    · exact ⟨r-1,by linarith,fun x hx => (H ⟨_,hx⟩).elim⟩
  let h := min ((r-s)/(‖v‖+1)) (δ/(‖v‖^2+1)) / 2
  have hh₁ : 0 < (r-s)/(‖v‖+1) := div_pos (sub_pos.mpr hs) (by positivity)
  have hh₂ : 0 < δ/(‖v‖^2+1) := div_pos hδ0 (by positivity)
  have hh0 : 0 < h := half_pos (lt_min hh₁ hh₂)
  have h1 : h*‖v‖ < r-s := by
    have H := (half_lt_self (lt_min hh₁ hh₂)).trans_le (min_le_left ((r-s)/(‖v‖+1)) _)
    have H' := (lt_div_iff₀ (by positivity : 0 < ‖v‖+1)).1 H
    change h * (‖v‖ + 1) < r-s at H'
    linarith
  have h2 : h*‖v‖^2 < 2*δ := by
    have H := (half_lt_self (lt_min hh₁ hh₂)).trans_le (min_le_right ((r-s)/(‖v‖+1)) _)
    have H' := (lt_div_iff₀ (by positivity : 0 < ‖v‖^2+1)).1 H
    change h * (‖v‖^2+1) < δ at H'
    linarith
  obtain ⟨x,hx,hxr,_⟩ := radiusFrom_attained hK hn (c+h • v)
  obtain ⟨y,_,hyr,hym⟩ := radiusFrom_attained hK hn c
  have hr0 : 0 ≤ r := by change 0 ≤ radiusFrom K c; rw [← hyr]; exact norm_nonneg _
  have hstrict : ‖x-(c+h • v)‖ < r := by
    by_cases H : F (x-c) ≤ δ
    · have hx' := hsbound x ⟨hx,H⟩
      rw [← sub_sub]
      calc
        ‖x-c-h • v‖ ≤ ‖x-c‖+‖h • v‖ := norm_sub_le _ _
        _ < r := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hh0]; linarith
    · exact moveCenter_near_contact hr0 hh0 (hym x hx) ((hf x) ▸ (lt_of_not_ge H).le) h2
  exact (not_lt_of_ge (hmin (c+h • v))) (hxr ▸ hstrict)
end
end TruncatedCircumradius
