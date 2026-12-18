import SylvesterOrder00
import SylvesterOrder01
import SylvesterOrder02
import SylvesterOrder03
import SylvesterOrder04
import SylvesterOrder05
import SylvesterOrder06
import SylvesterOrder07
import SylvesterOrder08
import SylvesterOrder09
import SylvesterOrder10
import SylvesterOrder11
import SylvesterOrder12
namespace Sylvester
set_option maxRecDepth 5000
set_option maxHeartbeats 1000000
attribute [local irreducible] seen certified batch00 batch01 batch02 batch03 batch04 batch05 batch06 batch07 batch08 batch09 batch10 batch11 batch12
def acc00 : List Nat := batch00
theorem sound00 : seen acc00 = true := checked_batch00
theorem inc00 : certified 0 14168 acc00 := order00
theorem accLen00 : acc00.length = 512 := len00
attribute [local irreducible] acc00
def acc01 : List Nat := acc00 ++ batch01
theorem sound01 : seen acc01 = true := by
  unfold acc01
  exact seen_append (a := acc00) (b := batch01) sound00 checked_batch01
theorem inc01 : certified 0 17834 acc01 := by
  unfold acc01
  exact certified_append (a := 0) (b := 14168) (c := 17834) (xs := acc00) (ys := batch01) (by decide) (by decide) inc00 order01
theorem accLen01 : acc01.length = 1024 := by
  unfold acc01
  rw [List.length_append, accLen00, len01]
attribute [local irreducible] acc01
def acc02 : List Nat := acc01 ++ batch02
theorem sound02 : seen acc02 = true := by
  unfold acc02
  exact seen_append (a := acc01) (b := batch02) sound01 checked_batch02
theorem inc02 : certified 0 21936 acc02 := by
  unfold acc02
  exact certified_append (a := 0) (b := 17834) (c := 21936) (xs := acc01) (ys := batch02) (by decide) (by decide) inc01 order02
theorem accLen02 : acc02.length = 1536 := by
  unfold acc02
  rw [List.length_append, accLen01, len02]
attribute [local irreducible] acc02
def acc03 : List Nat := acc02 ++ batch03
theorem sound03 : seen acc03 = true := by
  unfold acc03
  exact seen_append (a := acc02) (b := batch03) sound02 checked_batch03
theorem inc03 : certified 0 26077 acc03 := by
  unfold acc03
  exact certified_append (a := 0) (b := 21936) (c := 26077) (xs := acc02) (ys := batch03) (by decide) (by decide) inc02 order03
theorem accLen03 : acc03.length = 2048 := by
  unfold acc03
  rw [List.length_append, accLen02, len03]
attribute [local irreducible] acc03
def acc04 : List Nat := acc03 ++ batch04
theorem sound04 : seen acc04 = true := by
  unfold acc04
  exact seen_append (a := acc03) (b := batch04) sound03 checked_batch04
theorem inc04 : certified 0 31056 acc04 := by
  unfold acc04
  exact certified_append (a := 0) (b := 26077) (c := 31056) (xs := acc03) (ys := batch04) (by decide) (by decide) inc03 order04
theorem accLen04 : acc04.length = 2560 := by
  unfold acc04
  rw [List.length_append, accLen03, len04]
attribute [local irreducible] acc04
def acc05 : List Nat := acc04 ++ batch05
theorem sound05 : seen acc05 = true := by
  unfold acc05
  exact seen_append (a := acc04) (b := batch05) sound04 checked_batch05
theorem inc05 : certified 0 48537 acc05 := by
  unfold acc05
  exact certified_append (a := 0) (b := 31056) (c := 48537) (xs := acc04) (ys := batch05) (by decide) (by decide) inc04 order05
theorem accLen05 : acc05.length = 3072 := by
  unfold acc05
  rw [List.length_append, accLen04, len05]
attribute [local irreducible] acc05
def acc06 : List Nat := acc05 ++ batch06
theorem sound06 : seen acc06 = true := by
  unfold acc06
  exact seen_append (a := acc05) (b := batch06) sound05 checked_batch06
theorem inc06 : certified 0 55657 acc06 := by
  unfold acc06
  exact certified_append (a := 0) (b := 48537) (c := 55657) (xs := acc05) (ys := batch06) (by decide) (by decide) inc05 order06
theorem accLen06 : acc06.length = 3584 := by
  unfold acc06
  rw [List.length_append, accLen05, len06]
attribute [local irreducible] acc06
def acc07 : List Nat := acc06 ++ batch07
theorem sound07 : seen acc07 = true := by
  unfold acc07
  exact seen_append (a := acc06) (b := batch07) sound06 checked_batch07
theorem inc07 : certified 0 60404 acc07 := by
  unfold acc07
  exact certified_append (a := 0) (b := 55657) (c := 60404) (xs := acc06) (ys := batch07) (by decide) (by decide) inc06 order07
theorem accLen07 : acc07.length = 4096 := by
  unfold acc07
  rw [List.length_append, accLen06, len07]
attribute [local irreducible] acc07
def acc08 : List Nat := acc07 ++ batch08
theorem sound08 : seen acc08 = true := by
  unfold acc08
  exact seen_append (a := acc07) (b := batch08) sound07 checked_batch08
theorem inc08 : certified 0 80632 acc08 := by
  unfold acc08
  exact certified_append (a := 0) (b := 60404) (c := 80632) (xs := acc07) (ys := batch08) (by decide) (by decide) inc07 order08
theorem accLen08 : acc08.length = 4608 := by
  unfold acc08
  rw [List.length_append, accLen07, len08]
attribute [local irreducible] acc08
def acc09 : List Nat := acc08 ++ batch09
theorem sound09 : seen acc09 = true := by
  unfold acc09
  exact seen_append (a := acc08) (b := batch09) sound08 checked_batch09
theorem inc09 : certified 0 92512 acc09 := by
  unfold acc09
  exact certified_append (a := 0) (b := 80632) (c := 92512) (xs := acc08) (ys := batch09) (by decide) (by decide) inc08 order09
theorem accLen09 : acc09.length = 5120 := by
  unfold acc09
  rw [List.length_append, accLen08, len09]
attribute [local irreducible] acc09
def acc10 : List Nat := acc09 ++ batch10
theorem sound10 : seen acc10 = true := by
  unfold acc10
  exact seen_append (a := acc09) (b := batch10) sound09 checked_batch10
theorem inc10 : certified 0 113832 acc10 := by
  unfold acc10
  exact certified_append (a := 0) (b := 92512) (c := 113832) (xs := acc09) (ys := batch10) (by decide) (by decide) inc09 order10
theorem accLen10 : acc10.length = 5632 := by
  unfold acc10
  rw [List.length_append, accLen09, len10]
attribute [local irreducible] acc10
def acc11 : List Nat := acc10 ++ batch11
theorem sound11 : seen acc11 = true := by
  unfold acc11
  exact seen_append (a := acc10) (b := batch11) sound10 checked_batch11
theorem inc11 : certified 0 130456 acc11 := by
  unfold acc11
  exact certified_append (a := 0) (b := 113832) (c := 130456) (xs := acc10) (ys := batch11) (by decide) (by decide) inc10 order11
theorem accLen11 : acc11.length = 6144 := by
  unfold acc11
  rw [List.length_append, accLen10, len11]
attribute [local irreducible] acc11
def acc12 : List Nat := acc11 ++ batch12
theorem sound12 : seen acc12 = true := by
  unfold acc12
  exact seen_append (a := acc11) (b := batch12) sound11 checked_batch12
theorem inc12 : certified 0 131069 acc12 := by
  unfold acc12
  exact certified_append (a := 0) (b := 130456) (c := 131069) (xs := acc11) (ys := batch12) (by decide) (by decide) inc11 order12
theorem accLen12 : acc12.length = 6257 := by
  unfold acc12
  rw [List.length_append, accLen11, len12]
attribute [local irreducible] acc12
attribute [local irreducible] goodSet
theorem enough_cells : 6257 ≤ goodSet.card := by
  have h := checked_count (L := acc12) sound12 (certified_rising (xs := acc12) inc12)
  rw [accLen12] at h
  exact h
end Sylvester
#print axioms Sylvester.enough_cells
