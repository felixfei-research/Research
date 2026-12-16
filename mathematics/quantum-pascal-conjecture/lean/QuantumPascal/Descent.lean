import QuantumPascal.Coefficient
import QuantumPascal.ProductBases
import QuantumPascal.DescentInduction
import QuantumPascal.Diagonal
import QuantumPascal.Binomial

namespace QuantumPascal

/-- The Euclidean step for the actual quantum Pascal triangle. -/
theorem rectangle_reduce (prod : ProductRule qbinom) (hB : ∀ n k, Positive (qbinom n k))
    (u v : ℕ) (_hu : 0 < u) (huv : u < v)
    (ih : Rectangle qbinom Positive (v-u) u) : Rectangle qbinom Positive u v := by
  intro a b L ha hb hL
  let α : ℤ := v-u
  have hdir : α + u = v := by dsimp [α]; ring
  have he (t : ℤ) : entry qbinom a b u v t = compEntry qbinom a b α u t := by
    simp only [entry, compEntry, hdir]
    convert qbinom_complement ((a+t*u)+(b-t*v)) (a+t*u) using 2; ring
  unfold difference
  simp only [he]
  rw [aligned_expansion qbinom prod qbinom_invalid a b α u L ha
    (by dsimp [α]; omega) (by positivity) hL (by rw [hdir, mul_comm]; exact hb)]
  apply positive_sum
  intro r _
  apply positive_mul _ (hB _ _)
  exact coefficient_descent qbinom Positive qbinom_invalid hB @positive_mul u v huv b L r hL ih

/-- Reduction of the entire conjecture to the centered product rule and
the single-entry character theorem. Neither a row nor a column premise is needed. -/
theorem conjecture_of_product_and_positivity (prod : ProductRule qbinom)
    (hB : ∀ n k, Positive (qbinom n k)) : GKStatement qbinom Positive := by
  have col := columns_of_product qbinom Positive prod qbinom_invalid qbinom_complement
    (fun _ hn => qbinom_lower_zero hn) hB positive_zero @positive_mul positive_sum
  have row := rows_of_product qbinom Positive prod qbinom_invalid qbinom_complement
    (fun _ hn => qbinom_lower_zero hn) hB positive_zero @positive_mul positive_sum
  apply (zero_extension_iff qbinom Positive qbinom_invalid hB @positive_mul).2
  apply valid_of_rectangles qbinom Positive col
  exact descent_induction (Rectangle qbinom Positive)
    (rectangle_zero qbinom Positive positive_zero @positive_add col)
    (rectangle_equal qbinom Positive positive_zero @positive_add row)
    (rectangle_swap qbinom Positive qbinom_complement) (rectangle_reduce prod hB)

end QuantumPascal
