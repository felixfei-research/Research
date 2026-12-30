import ASEPFiniteRangeMarkedPhysicalJ1Cadlag
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
theorem asepGenericBoundedLipschitzSubtypeExtension {E:Type*}[PseudoMetricSpace E](s:Set E)(hs:s.Nonempty)
    (f:s→ℝ)(L:NNReal)(hL:LipschitzWith L f)(B:ℝ)(hB:0≤B)(hf:∀x,|f x|≤B):
    ∃g:E→ℝ,LipschitzWith L g∧(∀x,|g x|≤B)∧∀x:s,g x.val=f x:=by
  let F:=fun x:E=>sInf (Set.range fun y:s=>f y+(L:ℝ)*dist x y.val)
  let g:=fun x:E=>min B (F x)
  obtain ⟨z,hz⟩:=hs
  have hs'(x:E):(Set.range fun y:s=>f y+(L:ℝ)*dist x y.val).Nonempty:=⟨_,⟨⟨z,hz⟩,rfl⟩⟩
  have hb(x:E):BddBelow (Set.range fun y:s=>f y+(L:ℝ)*dist x y.val):=
    ⟨-B,by rintro r ⟨y,rfl⟩;linarith [(abs_le.mp (hf y)).1,mul_nonneg L.coe_nonneg (dist_nonneg (x:=x) (y:=y.val))]⟩
  have hF(x:E):-B≤F x:=le_csInf (hs' x) (by rintro r ⟨y,rfl⟩;linarith [(abs_le.mp (hf y)).1,mul_nonneg L.coe_nonneg (dist_nonneg (x:=x) (y:=y.val))])
  have hLip:LipschitzWith L F:=by
    have H(x y:E):F x≤F y+(L:ℝ)*dist x y:=by
      apply sub_le_iff_le_add.mp
      apply le_csInf (hs' y)
      rintro r ⟨z,rfl⟩
      have h:F x≤f z+(L:ℝ)*dist x z.val:=csInf_le (hb x) ⟨z,rfl⟩
      have ht:=mul_le_mul_of_nonneg_left (dist_triangle x y z.val) L.coe_nonneg
      linarith
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,abs_le]
    constructor
    · have h:=H y x;rw [dist_comm y x] at h;linarith
    · linarith [H x y]
  refine ⟨g,?_,?_,?_⟩
  · have H: LipschitzWith 0 (fun _:E=>B):=LipschitzWith.const B
    simpa [g] using H.min hLip
  · intro x;exact abs_le.mpr ⟨le_min (by linarith) (hF x),min_le_left _ _⟩
  · intro x
    have h1:F x.val≤f x:=by
      have H:=csInf_le (hb x.val) (show f x+(L:ℝ)*dist x.val x.val∈Set.range fun y:s=>f y+(L:ℝ)*dist x.val y.val from ⟨x,rfl⟩)
      simpa [F] using H
    have h2:f x≤F x.val:=by
      apply le_csInf (hs' x.val)
      rintro r ⟨y,rfl⟩
      have H:=hL.dist_le_mul x y
      rw [Real.dist_eq] at H
      change |f x-f y|≤(L:ℝ)*dist x.val y.val at H;linarith [le_abs_self (f x-f y)]
    simp [g,le_antisymm h1 h2,min_eq_right (abs_le.mp (hf x)).2]
#print axioms asepGenericBoundedLipschitzSubtypeExtension
end
end ASEPTwoPin
