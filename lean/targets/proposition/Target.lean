import Mathlib.SetTheory.Cardinal.Finite

/-- Each symbol that appears in the word has exactly two occurrences. -/
def CohenRiderIndexTwo.OccursTwice (w : List ℕ) : Prop :=
  ∀ a ∈ w, w.count a = 2

/-- The labels in order of first occurrence are 1, 2, …, n. -/
def CohenRiderIndexTwo.Leximin (n : ℕ) (w : List ℕ) : Prop :=
  w.eraseDups = List.range' 1 n

/-- A repeat or return reduction deletes two disjoint nonempty contiguous blocks. -/
def CohenRiderIndexTwo.Reduces (w w' : List ℕ) : Prop :=
  ∃ u a v b z : List ℕ,
    a ≠ [] ∧ (b = a ∨ b = a.reverse) ∧
      w = u ++ a ++ v ++ b ++ z ∧ w' = u ++ v ++ z

/-- There is a two-step reduction to the empty word and there is no one-step reduction. -/
def CohenRiderIndexTwo.IndexTwo (w : List ℕ) : Prop :=
  (∃ v, CohenRiderIndexTwo.Reduces w v ∧ CohenRiderIndexTwo.Reduces v []) ∧
    ¬ CohenRiderIndexTwo.Reduces w []

/-- Cohen-Rider, Riehl and Wang Hu, arXiv:2612.00880v1, Conjecture 6.1, equation (2). -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    3 * Nat.card {w : List ℕ // CohenRiderIndexTwo.OccursTwice w ∧
      CohenRiderIndexTwo.Leximin n w ∧ CohenRiderIndexTwo.IndexTwo w} +
      18 * n ^ 2 + 7 * n = 7 * n ^ 3 + 30
