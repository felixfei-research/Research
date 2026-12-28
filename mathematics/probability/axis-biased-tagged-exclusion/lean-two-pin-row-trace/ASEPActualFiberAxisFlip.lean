import ASEPActualPhysicalFiber
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def flipSite : Site≃Site:=Equiv.prodComm ℤ ℤ
def flipCloud (B:Finset Site):Finset Site:=B.map flipSite.toEmbedding

theorem flipSite_flip (p:Site):flipSite (flipSite p)=p:=rfl
theorem flipCloud_flip (B:Finset Site):flipCloud (flipCloud B)=B:=by
  ext p;unfold flipCloud
  rw [Finset.map_map]
  simp [flipSite]

theorem flipCloud_card (B:Finset Site):(flipCloud B).card=B.card:=by simp [flipCloud]

theorem cloudLeft_flip (B:Finset Site) (h:B.Nonempty):
    cloudLeft (flipCloud B) (Finset.map_nonempty.mpr h)=cloudBottom B h:=by
  unfold cloudLeft cloudBottom flipCloud
  congr 1
  ext z
  simp [Finset.mem_image,flipSite]

theorem cloudBottom_flip (B:Finset Site) (h:B.Nonempty):
    cloudBottom (flipCloud B) (Finset.map_nonempty.mpr h)=cloudLeft B h:=by
  unfold cloudLeft cloudBottom flipCloud
  congr 1
  ext z
  simp [Finset.mem_image,flipSite]

def flipJointRep (n:ℕ) (A:JointDegreeRep n):JointDegreeRep n:=by
  let B:=A.val.val.val
  let h:=A.val.val.property.choose
  refine ⟨⟨⟨flipCloud B,⟨Finset.map_nonempty.mpr h,?_⟩⟩,?_⟩,?_⟩
  · rw [cloudBottom_flip];exact A.property
  · rw [flipCloud_card];exact A.val.property
  · change cloudLeft (flipCloud B) _=0
    rw [cloudLeft_flip]
    exact A.val.val.property.choose_spec

theorem flipJointRep_flip (n:ℕ) (A:JointDegreeRep n):flipJointRep n (flipJointRep n A)=A:=
  Subtype.ext (Subtype.ext (Subtype.ext (flipCloud_flip _)))

def flipJointRepEquiv (n:ℕ):JointDegreeRep n≃JointDegreeRep n:=
  ⟨flipJointRep n,flipJointRep n,flipJointRep_flip n,flipJointRep_flip n⟩

def flipMarkedBase (A:JointMarkedBase):JointMarkedBase:=
  ⟨((flipSite A.val.1.1,flipSite A.val.1.2),flipCloud A.val.2),by rw [A.property];rfl⟩

theorem flipMarkedBase_flip (A:JointMarkedBase):flipMarkedBase (flipMarkedBase A)=A:=
  Subtype.ext (Prod.ext (Prod.ext (flipSite_flip _) (flipSite_flip _)) (flipCloud_flip _))

def flipMarkedBaseEquiv:JointMarkedBase≃JointMarkedBase:=
  ⟨flipMarkedBase,flipMarkedBase,flipMarkedBase_flip,flipMarkedBase_flip⟩

theorem flipCloud_swap (B:Finset Site) (p q:Site):
    flipCloud (swapSet p q B)=swapSet (flipSite p) (flipSite q) (flipCloud B):=by
  classical
  unfold flipCloud swapSet
  rw [Finset.map_map,Finset.map_map];congr 1
  apply Function.Embedding.ext;intro a
  change flipSite (Equiv.swap p q a)=Equiv.swap (flipSite p) (flipSite q) (flipSite a)
  by_cases hp:a=p
  · subst a;simp
  · by_cases hq:a=q
    · subst a;simp
    · rw [Equiv.swap_apply_of_ne_of_ne hp hq,Equiv.swap_apply_of_ne_of_ne (fun h=>hp (flipSite.injective h)) (fun h=>hq (flipSite.injective h))]

theorem neighbor_flip (a b:Site):neighbor (flipSite a) (flipSite b)↔neighbor a b:=by
  unfold neighbor flipSite
  simp [or_comm]

theorem fiberMass_flip (n:ℕ) (f:Finset Site→ℂ):
    actualFiberMass n (fun B=>f (flipCloud B))=actualFiberMass n f:=by
  unfold actualFiberMass
  exact Equiv.tsum_eq (flipJointRepEquiv n) (fun A=>ENNReal.ofReal (‖f A.val.val.val‖^2))

theorem fiberEnergy_flip (n:ℕ) (f:Finset Site→ℂ):
    actualFiberEnergy n (fun B=>f (flipCloud B))=actualFiberEnergy n f:=by
  classical
  unfold actualFiberEnergy
  trans ∑' A:JointMarkedBase,fullMarkedMass n f (flipMarkedBaseEquiv A).val
  · apply tsum_congr;intro A
    unfold fullMarkedMass
    change (if neighbor A.val.1.1 A.val.1.2∧A.val.2.card=n then _ else _)=(if neighbor (flipSite A.val.1.1) (flipSite A.val.1.2)∧(flipCloud A.val.2).card=n then _ else _)
    rw [neighbor_flip,flipCloud_card]
    split_ifs
    · unfold markedNorm;dsimp only [flipMarkedBaseEquiv,flipMarkedBase];rw [flipCloud_swap];rfl
    · rfl
  · exact Equiv.tsum_eq flipMarkedBaseEquiv (fun A=>fullMarkedMass n f A.val)

def flipJointIndex (p:Fin 2→ℤ):Fin 2→ℤ:=jointIndex (p 1) (p 0)

theorem flipCloud_jointShift (p:Fin 2→ℤ) (B:Finset Site):
    flipCloud (jointShiftCloud p B)=jointShiftCloud (flipJointIndex p) (flipCloud B):=by
  ext z
  unfold flipCloud
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩:=Finset.mem_map.mp h
    obtain ⟨y,hy,rfl⟩:=(jointShiftCloud_mem p B x).1 hx
    exact (jointShiftCloud_mem (flipJointIndex p) (Finset.map _ B) _).2
      ⟨flipSite y,Finset.mem_map.mpr ⟨y,hy,rfl⟩,rfl⟩
  · intro h
    obtain ⟨x,hx,rfl⟩:=(jointShiftCloud_mem (flipJointIndex p) (Finset.map _ B) z).1 h
    obtain ⟨y,hy,rfl⟩:=Finset.mem_map.mp hx
    exact Finset.mem_map.mpr ⟨jointShiftSite p y,(jointShiftCloud_mem p B _).2 ⟨y,hy,rfl⟩,rfl⟩

theorem actualHorizontalFiberGap (n:ℕ) (χ:(Fin 2→ℤ)→ℂ) (f:Finset Site→ℂ)
    (hf:actualFiberCovariant χ f) (hc:∀ k,‖χ k‖=1):
    ENNReal.ofReal (‖χ (jointIndex 1 0)-1‖^2)*actualFiberMass n f≤(n:ℝ≥0∞)*actualFiberEnergy n f:=by
  have hcov:actualFiberCovariant (fun p=>χ (flipJointIndex p)) (fun B=>f (flipCloud B)):=by
    intro k B
    change f (flipCloud (jointShiftCloud k B))=χ (flipJointIndex k)*f (flipCloud B)
    rw [flipCloud_jointShift,hf]
  have h:=actualVerticalFiberGap n (fun p=>χ (flipJointIndex p)) (fun B=>f (flipCloud B)) hcov (fun p=>hc _)
  rw [fiberMass_flip,fiberEnergy_flip] at h
  exact h

#print axioms actualHorizontalFiberGap
end
end ASEPTwoPin
