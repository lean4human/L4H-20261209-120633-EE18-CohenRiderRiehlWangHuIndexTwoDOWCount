-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S1.Words.DoubleOccurrence.IndexTwoCount
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.Induction
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith

private theorem mem_firstPositions (w : List ℕ) (i : Fin w.length) :
    i ∈ DoubleOccurrence.firstPositions w ↔ DoubleOccurrence.FirstAt w i := by
  classical
  simp [DoubleOccurrence.firstPositions]

private theorem idxOf_firstPosition (w : List ℕ)
    (i : DoubleOccurrence.firstPositions w) :
    w.idxOf (w.get i.val) = i.val.val := by
  have hi := (mem_firstPositions w i.val).mp i.property
  change w.findIdx (· == w[i.val.val]'i.val.isLt) = i.val.val
  exact (List.findIdx_eq i.val.isLt).mpr
    ⟨by simp, fun j hj => beq_false_of_ne (hi ⟨j, hj.trans i.val.isLt⟩ hj)⟩

private theorem firstPosition_idxOf (w : List ℕ) (a : ℕ) (ha : a ∈ w) :
    (⟨w.idxOf a, List.idxOf_lt_length_of_mem ha⟩ : Fin w.length) ∈
      DoubleOccurrence.firstPositions w := by
  have h := List.idxOf_lt_length_of_mem ha
  apply (mem_firstPositions w _).mpr
  intro j hj
  change w[j.val]'j.isLt ≠ w[w.idxOf a]'h
  rw [List.getElem_idxOf h]
  have first := (List.findIdx_eq (p := (· == a)) h).mp (rfl : w.idxOf a = w.idxOf a)
  exact ne_of_beq_false (first.2 j hj)

private theorem eraseDups_pairwise_idxOf (w : List ℕ) :
    w.eraseDups.Pairwise (fun a b => w.idxOf a < w.idxOf b) := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w a ih =>
    rw [List.eraseDups_append]
    have earlier :
        w.eraseDups.Pairwise (fun x y => (w ++ [a]).idxOf x < (w ++ [a]).idxOf y) :=
      ih.imp_of_mem (fun x y hx hy hxy => by
        simpa only [List.idxOf_append, if_pos (List.mem_eraseDups.mp hx),
          if_pos (List.mem_eraseDups.mp hy)] using hxy)
    by_cases ha : a ∈ w
    · have hnew : [a].removeAll w = [] := by
        simp [List.removeAll, List.elem_eq_mem, ha]
      rw [hnew, List.eraseDups_nil, List.append_nil]
      exact earlier
    · have hnew : [a].removeAll w = [a] := by
        simp [List.removeAll, List.elem_eq_mem, ha]
      rw [hnew, List.eraseDups_cons, List.filter_nil, List.eraseDups_nil]
      apply List.pairwise_append.mpr
      refine ⟨earlier, by simp, ?_⟩
      intro x hx y hy
      have hy' : y = a := by simpa using hy
      subst y
      have hx' := List.mem_eraseDups.mp hx
      simpa only [List.idxOf_append, if_pos hx', if_neg ha, List.idxOf_cons_self, Nat.zero_add]
        using List.idxOf_lt_length_of_mem hx'

private noncomputable def firstLabels (w : List ℕ) : List ℕ :=
  List.ofFn fun i : Fin (DoubleOccurrence.firstPositions w).card =>
    w.get (((DoubleOccurrence.firstPositions w).orderIsoOfFin rfl) i).val

private theorem firstLabels_eq_eraseDups (w : List ℕ) : firstLabels w = w.eraseDups := by
  classical
  let order := (DoubleOccurrence.firstPositions w).orderIsoOfFin rfl
  letI : Std.Irrefl (fun a b : ℕ => w.idxOf a < w.idxOf b) := ⟨fun a => lt_irrefl (w.idxOf a)⟩
  apply List.Pairwise.eq_of_mem_iff (r := fun a b => w.idxOf a < w.idxOf b)
  · change (List.ofFn fun i => w.get (order i).val).Pairwise _
    apply List.pairwise_ofFn.mpr
    intro i j hij
    rw [idxOf_firstPosition w (order i), idxOf_firstPosition w (order j)]
    exact order.strictMono hij
  · exact eraseDups_pairwise_idxOf w
  · intro a
    change a ∈ List.ofFn (fun i => w.get (order i).val) ↔ a ∈ w.eraseDups
    rw [List.mem_ofFn, List.mem_eraseDups]
    constructor
    · rintro ⟨i, rfl⟩
      exact List.mem_iff_getElem.mpr ⟨(order i).val.val, (order i).val.isLt, rfl⟩
    · intro ha
      let i : DoubleOccurrence.firstPositions w :=
        ⟨⟨w.idxOf a, List.idxOf_lt_length_of_mem ha⟩, firstPosition_idxOf w a ha⟩
      refine ⟨order.symm i, ?_⟩
      rw [order.apply_symm_apply]
      exact List.getElem_idxOf (List.idxOf_lt_length_of_mem ha)

private theorem firstPositions_card (w : List ℕ) :
    (DoubleOccurrence.firstPositions w).card = w.toFinset.card := by
  classical
  let positions := DoubleOccurrence.firstPositions w
  have image_eq : positions.image w.get = w.toFinset := by
    ext a
    constructor
    · intro ha
      rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
      exact List.mem_toFinset.mpr (List.mem_iff_getElem.mpr ⟨i.val, i.isLt, rfl⟩)
    · intro ha
      have hm := List.mem_toFinset.mp ha
      exact Finset.mem_image.mpr
        ⟨⟨w.idxOf a, List.idxOf_lt_length_of_mem hm⟩, firstPosition_idxOf w a hm,
          List.getElem_idxOf (List.idxOf_lt_length_of_mem hm)⟩
  rw [← image_eq]
  symm
  apply Finset.card_image_of_injOn
  intro i hi j hj hij
  apply Fin.ext
  calc
    i.val = w.idxOf (w.get i) := (idxOf_firstPosition w ⟨i, hi⟩).symm
    _ = w.idxOf (w.get j) := congrArg w.idxOf hij
    _ = j.val := idxOf_firstPosition w ⟨j, hj⟩

private theorem length_eq_twice_firstPositions (w : List ℕ)
    (hw : DoubleOccurrence.OccursTwice w) :
    w.length = 2 * (DoubleOccurrence.firstPositions w).card := by
  classical
  rw [firstPositions_card]
  calc
    w.length = ∑ a ∈ w.toFinset, w.count a := (Finset.sum_toFinset_count_eq_length w).symm
    _ = ∑ _a ∈ w.toFinset, 2 := by
      exact Finset.sum_congr rfl (fun a ha => hw a (List.mem_toFinset.mp ha))
    _ = 2 * w.toFinset.card := by simp [Nat.mul_comm]

private theorem leximin_size_iff (n : ℕ) (w : List ℕ)
    (hw : DoubleOccurrence.OccursTwice w) :
    CohenRiderIndexTwo.Leximin n w ↔ DoubleOccurrence.Leximin w ∧ w.length = 2 * n := by
  let k := (DoubleOccurrence.firstPositions w).card
  let labels := firstLabels w
  have hlabels : labels.length = k := by simp [labels, firstLabels, k]
  have hlength := length_eq_twice_firstPositions w hw
  have hlist : CohenRiderIndexTwo.Leximin n w ↔ labels = List.range' 1 n := by
    change (w.eraseDups = List.range' 1 n) ↔ (firstLabels w = List.range' 1 n)
    rw [firstLabels_eq_eraseDups]
  rw [hlist]
  constructor
  · intro h
    have hk : k = n := by simpa [hlabels] using congrArg List.length h
    refine ⟨?_, by simpa only [← hk] using hlength⟩
    intro i
    have hi : i.val < labels.length := by rw [hlabels]; exact i.isLt
    have hj : i.val < (List.range' 1 n).length := by simpa [← hk] using i.isLt
    have he : labels[i.val]'hi = (List.range' 1 n)[i.val]'hj :=
      (List.ext_getElem_iff.mp h).2 i.val hi hj
    simpa [labels, firstLabels, Nat.add_comm] using he
  · rintro ⟨hwlex, hlen⟩
    have hk : k = n := by
      change w.length = 2 * k at hlength
      omega
    apply List.ext_getElem (by simp [hlabels, hk])
    intro i hi hj
    have hi' : i < k := hlabels ▸ hi
    simpa [labels, firstLabels, Nat.add_comm] using hwlex ⟨i, hi'⟩

private theorem indexTwo_iff (w : List ℕ) :
    CohenRiderIndexTwo.IndexTwo w ↔ DoubleOccurrence.IndexTwo w := by
  change (_ ∧ _) ↔ (_ ∧ _)
  exact and_comm

private theorem indexTwo_count_eq (n : ℕ) :
    Nat.card {w : List ℕ // CohenRiderIndexTwo.OccursTwice w ∧
      CohenRiderIndexTwo.Leximin n w ∧ CohenRiderIndexTwo.IndexTwo w} =
    Nat.card {w : List ℕ // DoubleOccurrence.OccursTwice w ∧
      DoubleOccurrence.Leximin w ∧ DoubleOccurrence.IndexTwo w ∧ w.length = 2 * n} := by
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro w
  change (DoubleOccurrence.OccursTwice w ∧ CohenRiderIndexTwo.Leximin n w ∧
      CohenRiderIndexTwo.IndexTwo w) ↔
    (DoubleOccurrence.OccursTwice w ∧ DoubleOccurrence.Leximin w ∧
      DoubleOccurrence.IndexTwo w ∧ w.length = 2 * n)
  constructor
  · rintro ⟨hw, hl, hi⟩
    obtain ⟨hl', hs⟩ := (leximin_size_iff n w hw).mp hl
    exact ⟨hw, hl', (indexTwo_iff w).mp hi, hs⟩
  · rintro ⟨hw, hl, hi, hs⟩
    exact ⟨hw, (leximin_size_iff n w hw).mpr ⟨hl, hs⟩, (indexTwo_iff w).mpr hi⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  rw [indexTwo_count_eq n, DoubleOccurrence.FiniteCount.conjecture_6_1 n hn]
  have hbound : 18 * n ^ 2 + 7 * n ≤ 7 * n ^ 3 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    nlinarith [Nat.zero_le k, Nat.zero_le (k ^ 2), Nat.zero_le (k ^ 3)]
  have hresidue : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  have hmod : Nat.ModEq 3 ((n % 3) ^ 3) (n % 3) := by
    rcases hresidue with h | h | h <;> rw [h] <;> decide
  have hnmod := Nat.mod_modEq n 3
  have hcube : Nat.ModEq 3 (n ^ 3) n := ((hnmod.pow 3).symm.trans hmod).trans hnmod
  have h18 : Nat.ModEq 3 (18 * n ^ 2) 0 := by
    simpa using (show Nat.ModEq 3 18 0 by decide).mul_right (n ^ 2)
  have hcongr : Nat.ModEq 3 (18 * n ^ 2 + 7 * n) (7 * n ^ 3 + 30) := by
    exact (h18.add (Nat.ModEq.refl (7 * n))).trans
      (by simpa using ((hcube.mul_left 7).add (show Nat.ModEq 3 30 0 by decide)).symm)
  have hle : 18 * n ^ 2 + 7 * n ≤ 7 * n ^ 3 + 30 := by omega
  have hremainder := Nat.dvd_iff_mod_eq_zero.mp ((Nat.modEq_iff_dvd' hle).mp hcongr)
  have hdivision := Nat.div_add_mod (7 * n ^ 3 + 30 - (18 * n ^ 2 + 7 * n)) 3
  rw [hremainder, Nat.add_zero] at hdivision
  have hnum : 7 * n ^ 3 - 18 * n ^ 2 - 7 * n + 30 =
      7 * n ^ 3 + 30 - (18 * n ^ 2 + 7 * n) := by omega
  rw [hnum, hdivision]
  omega
