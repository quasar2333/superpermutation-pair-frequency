import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.Rotate
import Mathlib.Data.Finset.Sort
import Std.Data.HashSet.Lemmas

/-!
# Two-letter frequency in linear superpermutations

A permutation is a bijection from window offsets to letters. The main theorem
`Superpermutation.pair_frequency_exact` proves the exact frequency sum, classifies
all ordered pairs at equality, and determines the shortest length for each pair.
It uses only the standard Lean axioms. The separate seven-letter witness checks
use `native_decide`.

Checked with Lean 4.19.0 and Mathlib v4.19.0. From that Mathlib checkout, run
`lake env lean /path/to/PairFrequency.lean` with `ordinary-five.txt` beside it.
-/

namespace Superpermutation

open Finset
open scoped BigOperators Classical

abbrev Perm (m : ℕ) := Equiv.Perm (Fin m)

/-- An occurrence of the permutation starting at position `s`. The optional lookup
also enforces that the entire window is inside the word. -/
def OccursAt {n : ℕ} (w : List (Fin n)) (p : Perm n) (s : ℕ) : Prop :=
  ∀ i : Fin n, w[s + i.val]? = some (p i)

def IsSuperpermutation {n : ℕ} (w : List (Fin n)) : Prop :=
  ∀ p : Perm n, ∃ s, OccursAt w p s

/-- The indices where the letter `x` occurs. -/
def positions {n : ℕ} (w : List (Fin n)) (x : Fin n) : Finset ℕ :=
  (range w.length).filter fun t => w[t]? = some x

def frequency {n : ℕ} (w : List (Fin n)) (x : Fin n) : ℕ :=
  (positions w x).card

private theorem mem_positions {n : ℕ} {w : List (Fin n)} {x : Fin n} {t : ℕ} :
    t ∈ positions w x ↔ w[t]? = some x := by
  rw [positions, mem_filter, mem_range]
  exact ⟨And.right, fun h => ⟨(List.getElem?_eq_some_iff.mp h).choose, h⟩⟩

section Rotation

variable {m : ℕ}

/-- Read a permutation cyclically starting at offset `d`. -/
def shift (p : Perm (m + 1)) (d : Fin (m + 1)) : Perm (m + 1) :=
  (Equiv.addLeft d).trans p

private theorem shift_apply (p : Perm (m + 1)) (d i : Fin (m + 1)) :
    shift p d i = p (d + i) := rfl

@[simp] private theorem shift_zero (p : Perm (m + 1)) : shift p 0 = p := by
  ext i
  simp [shift_apply]

private theorem shift_shift (p : Perm (m + 1)) (d e : Fin (m + 1)) :
    shift (shift p d) e = shift p (d + e) := by
  ext i
  simp [shift_apply, add_assoc]

/-- Rotate until the given letter is at offset zero. -/
def anchored (x : Fin (m + 1)) (p : Perm (m + 1)) : Perm (m + 1) :=
  shift p (p.symm x)

private theorem anchored_at_zero (x : Fin (m + 1)) (p : Perm (m + 1)) :
    anchored x p 0 = x := by
  simp [anchored, shift_apply]

private theorem anchored_fixed {x : Fin (m + 1)} {p : Perm (m + 1)} (h : p 0 = x) :
    anchored x p = p := by
  have h₀ : p.symm x = 0 := by rw [← h]; exact p.symm_apply_apply 0
  simp [anchored, h₀]

private theorem anchored_shift (x : Fin (m + 1)) (p : Perm (m + 1)) (d : Fin (m + 1)) :
    anchored x (shift p d) = anchored x p := by
  unfold anchored
  rw [shift_shift]
  congr 1
  apply p.injective
  rw [p.apply_symm_apply]
  exact (shift p d).apply_symm_apply x

private theorem layer_card (d x : Fin (m + 1)) :
    ((univ : Finset (Perm (m + 1))).filter fun p => p d = x).card = m.factorial := by
  let layer : Finset (Perm (m + 1)) := univ.filter fun p => p d = x
  change layer.card = _
  let pack (p : Perm m) := shift (Equiv.Perm.decomposeFin.symm (x, p)) (-d)
  have hcard : ((univ : Finset (Perm m))).card = m.factorial := by
    simp [Fintype.card_perm]
  rw [← hcard]
  symm
  apply Finset.card_bij' (fun p _ => pack p)
    (fun p _ => (Equiv.Perm.decomposeFin (shift p d)).2)
  · intro p hp
    simp [layer, pack, shift_apply]
  · simp
  · intro p hp
    simp [pack, shift_shift]
  · intro p hp
    have h : p d = x := (mem_filter.mp hp).2
    have hh : (Equiv.Perm.decomposeFin (shift p d)).1 = x := by
      have he := Equiv.Perm.decomposeFin_symm_apply_zero
        (Equiv.Perm.decomposeFin (shift p d)).1 (Equiv.Perm.decomposeFin (shift p d)).2
      simpa [shift_apply, h] using he.symm
    dsimp [pack]
    rw [← hh, Prod.mk.eta, Equiv.symm_apply_apply, shift_shift]
    simp

end Rotation

section SelectedWindows

variable {m : ℕ} {w : List (Fin (m + 1))}

private theorem start_injective {start : Perm (m + 1) → ℕ}
    (selected : ∀ p, OccursAt w p (start p)) : Function.Injective start := by
  intro p q h
  apply Equiv.ext
  intro i
  have hp := selected p i
  rw [h] at hp
  exact Option.some.inj (hp.symm.trans (selected q i))

private theorem adjacent_rotation {start : Perm (m + 1) → ℕ}
    (selected : ∀ p, OccursAt w p (start p)) {p q : Perm (m + 1)}
    (adjacent : start p = start q + 1) : p = shift q 1 := by
  have overlap (i : Fin (m + 1)) (hi : i ≠ Fin.last m) : p i = shift q 1 i := by
    have hoff : ((1 + i : Fin (m + 1)) : ℕ) = i.val + 1 := by
      simpa only [add_comm (1 : Fin (m + 1)) i] using
        Fin.val_add_one_of_lt (Fin.val_lt_last hi)
    have index : start p + i.val = start q + (1 + i : Fin (m + 1)).val := by omega
    have hp := selected p i
    have hq := selected q (1 + i)
    rw [index, hq] at hp
    exact Option.some.inj hp.symm
  apply Equiv.ext
  intro i
  by_cases hi : i = Fin.last m
  · by_contra hne
    let j := p.symm (shift q 1 i)
    have hj : j ≠ Fin.last m := by
      intro h
      have hji : j = i := h.trans hi.symm
      have hjval : p j = shift q 1 i := p.apply_symm_apply _
      exact hne (by simpa only [hji] using hjval)
    have hjval : p j = shift q 1 i := p.apply_symm_apply _
    have ji : j = i := (shift q 1).injective ((overlap j hj).symm.trans hjval)
    exact hj (ji.trans hi)
  · exact overlap i hi

private def broken (start : Perm (m + 1) → ℕ) : Finset (Perm (m + 1)) :=
  univ.filter fun p => start p ≠ start (shift p (-1)) + 1

private def used (start : Perm (m + 1) → ℕ) (x d : Fin (m + 1)) : Finset ℕ :=
  (univ.filter fun p => p d = x).image fun p : Perm (m + 1) => start p + d.val

private theorem used_card {start : Perm (m + 1) → ℕ}
    (selected : ∀ p, OccursAt w p (start p)) (x d : Fin (m + 1)) :
    (used start x d).card = m.factorial := by
  rw [used, card_image_of_injective]
  · exact layer_card d x
  · intro p q h
    exact start_injective selected (Nat.add_right_cancel h)

private theorem used_subset {start : Perm (m + 1) → ℕ}
    (selected : ∀ p, OccursAt w p (start p)) (x d : Fin (m + 1)) :
    used start x d ⊆ positions w x := by
  intro t ht
  obtain ⟨p, hp, rfl⟩ := mem_image.mp ht
  exact mem_positions.mpr ((selected p d).trans (congrArg some (mem_filter.mp hp).2))

private theorem broken_image (start : Perm (m + 1) → ℕ) (x : Fin (m + 1)) :
    (broken start).image (anchored x) = univ.filter (fun p => p 0 = x) := by
  ext p
  constructor
  · intro hp
    obtain ⟨q, _, rfl⟩ := mem_image.mp hp
    exact mem_filter.mpr ⟨mem_univ _, anchored_at_zero _ _⟩
  · intro hp
    have hx : p 0 = x := (mem_filter.mp hp).2
    let orbit : Finset (Perm (m + 1)) := univ.filter fun q => anchored x q = p
    have hp' : p ∈ orbit := mem_filter.mpr ⟨mem_univ _, anchored_fixed hx⟩
    obtain ⟨q, hq, hmin⟩ := exists_min_image orbit start ⟨p, hp'⟩
    refine mem_image.mpr ⟨q, mem_filter.mpr ⟨mem_univ _, ?_⟩, (mem_filter.mp hq).2⟩
    have hprev : shift q (-1) ∈ orbit :=
      mem_filter.mpr ⟨mem_univ _, (anchored_shift x q _).trans (mem_filter.mp hq).2⟩
    have hle := hmin _ hprev
    omega

private theorem card_broken_ge (start : Perm (m + 1) → ℕ) (x : Fin (m + 1)) :
    m.factorial ≤ (broken start).card := by
  rw [← layer_card (0 : Fin (m + 1)) x, ← broken_image start x]
  exact card_image_le

private def brokenAt (start : Perm (m + 1) → ℕ) (x : Fin (m + 1))
    (d : Fin m) : Finset (Perm (m + 1)) :=
  (broken start).filter fun p => p.symm x = d.castSucc

private def offsetPosition (start : Perm (m + 1) → ℕ) (d : Fin m)
    (p : Perm (m + 1)) : ℕ :=
  start p + d.val

private theorem offsetPosition_injective {start : Perm (m + 1) → ℕ}
    (selected : ∀ p, OccursAt w p (start p)) (d : Fin m) :
    Function.Injective (offsetPosition start d) := by
  intro p q hpq
  exact start_injective selected (Nat.add_right_cancel hpq)

private theorem broken_position_subset {start : Perm (m + 1) → ℕ}
    (selected : ∀ p, OccursAt w p (start p)) (x : Fin (m + 1)) (d : Fin m) :
    (brokenAt start x d).image (offsetPosition start d) ⊆
      positions w x \ used start x d.succ := by
  intro t ht
  obtain ⟨p, hp, rfl⟩ := mem_image.mp ht
  have hpos : p d.castSucc = x := (p.symm_apply_eq.mp (mem_filter.mp hp).2).symm
  have hbad := (mem_filter.mp (mem_filter.mp hp).1).2
  refine mem_sdiff.mpr ⟨mem_positions.mpr ((selected p d.castSucc).trans
    (congrArg some hpos)), ?_⟩
  intro hused
  obtain ⟨q, _, hq⟩ := mem_image.mp hused
  have hadj : start p = start q + 1 := by
    change start q + (d.val + 1) = start p + d.val at hq
    omega
  have hpq := adjacent_rotation selected hadj
  have hprev : shift p (-1) = q := by rw [hpq, shift_shift]; simp
  exact hbad (hprev.symm ▸ hadj)

private theorem broken_at_offset_le {start : Perm (m + 1) → ℕ}
    (selected : ∀ p, OccursAt w p (start p)) (x : Fin (m + 1)) (d : Fin m) :
    (brokenAt start x d).card ≤ frequency w x - m.factorial := by
  rw [frequency, ← used_card selected x d.succ,
    ← card_sdiff (used_subset selected x d.succ),
    ← card_image_of_injective _ (offsetPosition_injective selected d)]
  exact card_le_card (broken_position_subset selected x d)

private def brokenExcept (start : Perm (m + 1) → ℕ) (x : Fin (m + 1)) :
    Finset (Perm (m + 1)) :=
  (broken start).filter fun p => p (Fin.last m) ≠ x

private theorem sum_broken_offsets (start : Perm (m + 1) → ℕ) (x : Fin (m + 1)) :
    ∑ d : Fin m, (brokenAt start x d).card = (brokenExcept start x).card := by
  let offsets : Finset (Fin (m + 1)) := univ.image (Fin.castSucc : Fin m → Fin (m + 1))
  have hnotlast (i : Fin (m + 1)) : i ∈ offsets ↔ i ≠ Fin.last m := by
    constructor
    · intro h
      obtain ⟨j, _, rfl⟩ := mem_image.mp h
      exact Fin.ne_of_lt (Fin.castSucc_lt_last j)
    · intro h
      exact mem_image.mpr ⟨⟨i.val, Fin.val_lt_last h⟩, mem_univ _, Fin.ext rfl⟩
  have hlabel (p : Perm (m + 1)) :
      p.symm x ∈ offsets ↔ p (Fin.last m) ≠ x :=
    (hnotlast _).trans (not_congr ((p.symm_apply_eq).trans eq_comm))
  have hc := sum_card_fiberwise_eq_card_filter (broken start) offsets
    (fun p : Perm (m + 1) => p.symm x)
  simp only [hlabel] at hc
  rw [brokenExcept, ← hc]
  exact (sum_image (f := fun j : Fin (m + 1) =>
    ((broken start).filter fun p => p.symm x = j).card)
    (fun _ _ _ _ h => Fin.castSucc_injective m h)).symm

private theorem broken_except_letter_le {start : Perm (m + 1) → ℕ}
    (selected : ∀ p, OccursAt w p (start p)) (x : Fin (m + 1)) :
    (brokenExcept start x).card ≤ m * (frequency w x - m.factorial) := by
  rw [← sum_broken_offsets, show m * (frequency w x - m.factorial) =
    ∑ _ : Fin m, (frequency w x - m.factorial) by simp]
  exact sum_le_sum (fun d _ => broken_at_offset_le selected x d)

private theorem broken_cover (start : Perm (m + 1) → ℕ) {a b : Fin (m + 1)}
    (hab : a ≠ b) : brokenExcept start a ∪ brokenExcept start b = broken start := by
  ext p
  simp only [brokenExcept, mem_union, mem_filter]
  by_cases h : p (Fin.last m) = a
  · simp [h, hab]
  · exact ⟨fun hp => hp.elim And.left And.left, fun hp => Or.inl ⟨hp, h⟩⟩

private theorem excess_sum_at_equality {k : ℕ} {w : List (Fin (k + 2))}
    {start : Perm (k + 2) → ℕ} (selected : ∀ p, OccursAt w p (start p))
    {a b : Fin (k + 2)}
    (h : frequency w a + frequency w b = 2 * (k + 1).factorial + k.factorial) :
    (k + 1) * (frequency w a - (k + 1).factorial) +
      (k + 1) * (frequency w b - (k + 1).factorial) = (k + 1).factorial := by
  have one_letter (x : Fin (k + 2)) : (k + 1).factorial ≤ frequency w x := by
    rw [← used_card selected x 0]
    exact card_le_card (used_subset selected x 0)
  have ha := one_letter a
  have hb := one_letter b
  rw [← Nat.mul_add, Nat.factorial_succ k]
  congr 1
  have hf := Nat.factorial_succ k
  omega

private theorem broken_counts_at_equality {k : ℕ} {w : List (Fin (k + 2))}
    {start : Perm (k + 2) → ℕ} (selected : ∀ p, OccursAt w p (start p))
    {a b : Fin (k + 2)} (hab : a ≠ b)
    (h : frequency w a + frequency w b = 2 * (k + 1).factorial + k.factorial) :
    (broken start).card = (k + 1).factorial ∧
    (brokenExcept start a).card = (k + 1) * (frequency w a - (k + 1).factorial) ∧
    (brokenExcept start b).card = (k + 1) * (frequency w b - (k + 1).factorial) ∧
    Disjoint (brokenExcept start a) (brokenExcept start b) := by
  have ha := broken_except_letter_le selected a
  have hb := broken_except_letter_le selected b
  have hc := card_broken_ge start a
  have hsum := excess_sum_at_equality selected h
  have hu := card_union_le (brokenExcept start a) (brokenExcept start b)
  rw [broken_cover start hab] at hu
  have hcard : (broken start).card = (k + 1).factorial := by omega
  have ha' : (brokenExcept start a).card =
      (k + 1) * (frequency w a - (k + 1).factorial) := by omega
  have hb' : (brokenExcept start b).card =
      (k + 1) * (frequency w b - (k + 1).factorial) := by omega
  refine ⟨hcard, ha', hb', ?_⟩
  have hi := card_inter_add_card_union (brokenExcept start a) (brokenExcept start b)
  rw [broken_cover start hab, hcard, ha', hb', hsum] at hi
  apply Finset.disjoint_iff_inter_eq_empty.mpr
  apply card_eq_zero.mp
  omega

private theorem used_or_used_of_saturated {start : Perm (m + 1) → ℕ}
    (selected : ∀ p, OccursAt w p (start p)) (x : Fin (m + 1))
    (h : (brokenExcept start x).card = m * (frequency w x - m.factorial))
    (d : Fin m) {t : ℕ} (ht : t ∈ positions w x) :
    t ∈ used start x d.castSucc ∨ t ∈ used start x d.succ := by
  have hsum : ∑ e : Fin m, (brokenAt start x e).card =
      ∑ _ : Fin m, (frequency w x - m.factorial) := by
    simpa using (sum_broken_offsets start x).trans h
  have hd : (brokenAt start x d).card = frequency w x - m.factorial := by
    apply le_antisymm (broken_at_offset_le selected x d)
    by_contra! hless
    have hlt := sum_lt_sum (s := (univ : Finset (Fin m)))
      (fun e _ => broken_at_offset_le selected x e) ⟨d, mem_univ _, hless⟩
    omega
  have hset : (brokenAt start x d).image (offsetPosition start d) =
      positions w x \ used start x d.succ := by
    apply eq_of_subset_of_card_le (broken_position_subset selected x d)
    rw [card_sdiff (used_subset selected x d.succ), used_card selected,
      card_image_of_injective _ (offsetPosition_injective selected d), hd, frequency]
  by_cases hmem : t ∈ used start x d.succ
  · exact Or.inr hmem
  · left
    have hmiss : t ∈ positions w x \ used start x d.succ := mem_sdiff.mpr ⟨ht, hmem⟩
    rw [← hset] at hmiss
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hmiss
    have hval : p d.castSucc = x := (p.symm_apply_eq.mp (mem_filter.mp hp).2).symm
    exact mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_univ _, hval⟩, rfl⟩


/-- At the two-letter frequency bound, every rotation class has a unique missing
edge, marked by one of the two letters. Every occurrence of either letter is used
at one of any two adjacent offsets among the selected windows. -/
theorem pair_frequency_equality_structure {k : ℕ} {w : List (Fin (k + 2))}
    {start : Perm (k + 2) → ℕ} (selected : ∀ p, OccursAt w p (start p))
    {a b : Fin (k + 2)} (hab : a ≠ b)
    (h : frequency w a + frequency w b = 2 * (k + 1).factorial + k.factorial) :
    (∀ r : Perm (k + 2), r 0 = a →
      ∃! p : Perm (k + 2),
        anchored a p = r ∧ start p ≠ start (shift p (-1)) + 1) ∧
    (∀ p : Perm (k + 2), start p ≠ start (shift p (-1)) + 1 →
      p (Fin.last (k + 1)) = a ∨ p (Fin.last (k + 1)) = b) ∧
    ∀ (x : Fin (k + 2)), x = a ∨ x = b →
      ∀ (d : Fin (k + 1)) (t : ℕ), w[t]? = some x →
        ∃ p : Perm (k + 2), (p d.castSucc = x ∧ start p + d.val = t) ∨
          (p d.succ = x ∧ start p + d.val + 1 = t) := by
  obtain ⟨hcard, ha, hb, hd⟩ := broken_counts_at_equality selected hab h
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    have himage := broken_image start a
    have hinj : Set.InjOn (anchored a) (broken start : Set (Perm (k + 2))) := by
      rw [← card_image_iff, himage, layer_card, hcard]
    have hm : r ∈ (broken start).image (anchored a) := by
      rw [himage]
      exact mem_filter.mpr ⟨mem_univ _, hr⟩
    obtain ⟨p, hp, he⟩ := mem_image.mp hm
    refine ⟨p, ⟨he, (mem_filter.mp hp).2⟩, ?_⟩
    intro q hq
    exact hinj (mem_filter.mpr ⟨mem_univ _, hq.2⟩) hp (hq.1.trans he.symm)
  · intro p hp
    by_contra! hne
    have hmem : p ∈ broken start := mem_filter.mpr ⟨mem_univ _, hp⟩
    exact (Finset.disjoint_left.mp hd) (mem_filter.mpr ⟨hmem, hne.1⟩)
      (mem_filter.mpr ⟨hmem, hne.2⟩)
  · intro x hx d t ht
    have he : (brokenExcept start x).card = (k + 1) * (frequency w x - (k + 1).factorial) := by
      rcases hx with rfl | rfl
      · exact ha
      · exact hb
    rcases used_or_used_of_saturated selected x he d (mem_positions.mpr ht) with hm | hm
    · obtain ⟨p, hp, hpt⟩ := mem_image.mp hm
      exact ⟨p, Or.inl ⟨(mem_filter.mp hp).2, hpt⟩⟩
    · obtain ⟨p, hp, hpt⟩ := mem_image.mp hm
      exact ⟨p, Or.inr ⟨(mem_filter.mp hp).2, by
        simpa [Fin.val_succ, Nat.add_assoc] using hpt⟩⟩

/-- With an extremal frequency sum, a missing incoming edge starts a full
rotation run. Its selected windows start at consecutive positions. -/
theorem pair_frequency_equality_row {k : ℕ} {w : List (Fin (k + 2))}
    {start : Perm (k + 2) → ℕ} (selected : ∀ p, OccursAt w p (start p))
    {a b : Fin (k + 2)} (hab : a ≠ b)
    (h : frequency w a + frequency w b = 2 * (k + 1).factorial + k.factorial)
    (p : Perm (k + 2)) (hp : start p ≠ start (shift p (-1)) + 1) :
    ∀ i : Fin (k + 2), start (shift p i) = start p + i.val := by
  have hclasses := (pair_frequency_equality_structure selected hab h).1
  have same_break {q : Perm (k + 2)} (hq : start q ≠ start (shift q (-1)) + 1)
      (horbit : anchored a q = anchored a p) : q = p := by
    have hR := hclasses (anchored a p) (anchored_at_zero a p)
    obtain ⟨r, _, hr⟩ := hR
    exact (hr q ⟨horbit, hq⟩).trans (hr p ⟨rfl, hp⟩).symm
  have shift_inj : Function.Injective (shift p) := by
    intro i j hij
    apply p.injective
    have he := congrArg (fun r : Perm (k + 2) => r 0) hij
    simpa [shift_apply] using he
  have hrun (i : ℕ) (hi : i < k + 2) :
      start (shift p ⟨i, hi⟩) = start p + i := by
    induction i with
    | zero =>
      change start (shift p 0) = start p + 0
      simp
    | succ j ih =>
      have hj : j < k + 2 := by omega
      let d : Fin (k + 2) := ⟨j, hj⟩
      let e : Fin (k + 2) := ⟨j + 1, hi⟩
      have he : e = d + 1 := by
        apply Fin.ext
        rw [Fin.val_add_one_of_lt (by exact Nat.lt_of_succ_lt_succ hi)]
      have hprev : shift (shift p e) (-1) = shift p d := by
        rw [he, shift_shift]
        simp
      have hstep : start (shift p e) = start (shift p d) + 1 := by
        apply Classical.byContradiction
        intro hne
        have hn : start (shift p e) ≠ start (shift (shift p e) (-1)) + 1 := by
          simpa only [hprev] using hne
        have heq := shift_inj ((same_break hn (anchored_shift a p e)).trans (shift_zero p).symm)
        exact Nat.succ_ne_zero j (congrArg Fin.val heq)
      change start (shift p e) = start p + (j + 1)
      rw [hstep, ih hj, Nat.add_assoc]
  exact fun i => hrun i.val i.isLt

/-- At equality, a window followed by two unused starts begins with the two
marked letters (in some order). A window preceded by two unused starts ends
with them. This also applies at the ends of the word. -/
theorem pair_frequency_equality_gap {k : ℕ} {w : List (Fin (k + 2))}
    {start : Perm (k + 2) → ℕ} (selected : ∀ p, OccursAt w p (start p))
    {a b : Fin (k + 2)} (hab : a ≠ b)
    (h : frequency w a + frequency w b = 2 * (k + 1).factorial + k.factorial)
    (p : Perm (k + 2)) :
    ((∀ q, start q ≠ start p + 1 ∧ start q ≠ start p + 2) →
      ∀ x, x = a ∨ x = b → (p.symm x).val < 2) ∧
    ((∀ q, start q + 1 ≠ start p ∧ start q + 2 ≠ start p) →
      ∀ x, x = a ∨ x = b → k ≤ (p.symm x).val) := by
  have hused := (pair_frequency_equality_structure selected hab h).2.2
  constructor
  · intro hgap x hx
    by_contra! hn
    let i := p.symm x
    have hi : i.val < k + 2 := i.isLt
    have hh : w[start p + i.val]? = some x :=
      (selected p i).trans (congrArg some (p.apply_symm_apply x))
    let j : Fin (k + 1) := ⟨i.val - 2, by omega⟩
    obtain ⟨q, hq⟩ := hused x hx j _ hh
    have hj : j.val = i.val - 2 := rfl
    rcases hq with ⟨_, hs⟩ | ⟨_, hs⟩
    · exact (hgap q).2 (by omega)
    · exact (hgap q).1 (by omega)
  · intro hgap x hx
    by_contra! hn
    let i := p.symm x
    have hh : w[start p + i.val]? = some x :=
      (selected p i).trans (congrArg some (p.apply_symm_apply x))
    let j : Fin (k + 1) := ⟨i.val + 1, by omega⟩
    obtain ⟨q, hq⟩ := hused x hx j _ hh
    have hj : j.val = i.val + 1 := rfl
    rcases hq with ⟨_, hs⟩ | ⟨_, hs⟩
    · exact (hgap q).1 (by omega)
    · exact (hgap q).2 (by omega)

/-- When distinct rotation classes occur two positions apart, the two letters
outside their common window must be restored in the swapped order. -/
theorem two_step_overlap {k : ℕ} {w : List (Fin (k + 2))}
    {p q : Perm (k + 2)} {s : ℕ}
    (hp : OccursAt w p s) (hq : OccursAt w q (s + 2))
    (hneq : q ≠ shift p 2) :
    q (Fin.last (k + 1)) = p 0 ∧ q (Fin.last k).castSucc = p 1 := by
  let last := Fin.last (k + 1)
  let penultimate := (Fin.last k).castSucc
  let rotation := shift p 2
  have hlast : last.val = k + 1 := rfl
  have hpen : penultimate.val = k := rfl
  have end_offsets (i : Fin (k + 2)) (hi : k ≤ i.val) :
      i = last ∨ i = penultimate := by
    have h := i.isLt
    by_cases h' : i.val = k
    · exact .inr (Fin.ext (h'.trans hpen.symm))
    · exact .inl (Fin.ext (by omega))
  have val_shift (i : Fin (k + 2)) :
      (2 + i : Fin (k + 2)).val = (2 + i.val) % (k + 2) := by
    change (2 % (k + 2) + i.val) % (k + 2) = _
    exact Nat.mod_add_mod _ _ _
  have overlap (i : Fin (k + 2)) (hi : i.val < k) : q i = rotation i := by
    have hn : (2 + i : Fin (k + 2)).val = 2 + i.val := by
      rw [val_shift, Nat.mod_eq_of_lt (by omega)]
    have hin : s + 2 + i.val = s + (2 + i : Fin (k + 2)).val := by omega
    have hqi := hq i
    rw [hin, hp (2 + i)] at hqi
    exact (Option.some.inj hqi).symm
  have hends (i : Fin (k + 2)) (hi : k ≤ i.val) :
      q i = rotation last ∨ q i = rotation penultimate := by
    let j := rotation.symm (q i)
    have hj : rotation j = q i := rotation.apply_symm_apply _
    have hlarge : k ≤ j.val := by
      by_contra! hsmall
      have hji := q.injective ((overlap j hsmall).trans hj)
      have he := congrArg Fin.val hji
      omega
    rcases end_offsets j hlarge with he | he
    · exact .inl (hj.symm.trans (congrArg rotation he))
    · exact .inr (hj.symm.trans (congrArg rotation he))
  have hne : penultimate ≠ last := by
    intro h
    have he := congrArg Fin.val h
    omega
  have hq_last : q last = rotation penultimate := by
    rcases hends last (by omega) with eqLast | eqSwap
    · exfalso
      apply hneq
      apply Equiv.ext
      intro i
      by_cases hi : i.val < k
      · exact overlap i hi
      · rcases end_offsets i (by omega) with rfl | rfl
        · exact eqLast
        · rcases hends penultimate (by omega) with eqPen | eqPen
          · exact False.elim (hne (q.injective (eqPen.trans eqLast.symm)))
          · exact eqPen
    · exact eqSwap
  have hq_pen : q penultimate = rotation last := by
    rcases hends penultimate (by omega) with eqPen | eqPen
    · exact eqPen
    · exact False.elim (hne (q.injective (eqPen.trans hq_last.symm)))
  have rot_pen : (2 + penultimate : Fin (k + 2)) = 0 := by
    apply Fin.ext
    rw [val_shift, hpen, Nat.add_comm, Nat.mod_self]
    rfl
  have rot_last : (2 + last : Fin (k + 2)) = 1 := by
    apply Fin.ext
    rw [val_shift, hlast, show 2 + (k + 1) = 1 + (k + 2) by omega, Nat.add_mod_right]
    rfl
  exact ⟨hq_last.trans (congrArg p rot_pen), hq_pen.trans (congrArg p rot_last)⟩

end SelectedWindows

/-- Every pair of distinct letters occupies at least `2 * (n - 1)! + (n - 2)!`
positions in a linear superpermutation. Here `n = k + 2`. -/
theorem pair_frequency_lower_bound {k : ℕ} {w : List (Fin (k + 2))}
    (hw : IsSuperpermutation w) {a b : Fin (k + 2)} (hab : a ≠ b) :
    2 * (k + 1).factorial + k.factorial ≤ frequency w a + frequency w b := by
  classical
  choose start selected using hw
  have ha := broken_except_letter_le selected a
  have hb := broken_except_letter_le selected b
  have hc := card_broken_ge start a
  have hsum := card_union_le (brokenExcept start a) (brokenExcept start b)
  rw [broken_cover start hab] at hsum
  have hmul : (k + 1) * k.factorial ≤
      (k + 1) * ((frequency w a - (k + 1).factorial) +
        (frequency w b - (k + 1).factorial)) := by
    rw [← Nat.factorial_succ, Nat.mul_add]
    omega
  have hex := Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos k)
  have hfa : (k + 1).factorial ≤ frequency w a := by
    rw [← used_card selected a 0]
    exact card_le_card (used_subset selected a 0)
  have hfb : (k + 1).factorial ≤ frequency w b := by
    rw [← used_card selected b 0]
    exact card_le_card (used_subset selected b 0)
  omega

/-- The position-based definition agrees with the usual list count. -/
theorem frequency_eq_count {n : ℕ} (w : List (Fin n)) (x : Fin n) :
    frequency w x = w.count x := by
  induction w with
  | nil => simp [frequency, positions]
  | cons c w ih =>
    have hs : positions (c :: w) x =
        (if c = x then {0} else ∅) ∪ (positions w x).image Nat.succ := by
      ext t
      by_cases h : c = x
      · cases t <;> simp [mem_positions, h]
      · cases t <;> simp [mem_positions, h, Ne.symm h]
    have hd : Disjoint (if c = x then ({0} : Finset ℕ) else ∅)
        ((positions w x).image Nat.succ) := by
      split <;> simp [Finset.disjoint_left]
    rw [frequency, hs, card_union_of_disjoint hd,
      card_image_of_injective _ Nat.succ_injective, ← frequency, ih]
    by_cases h : x = c <;> simp [h, eq_comm, Nat.add_comm]

/-- The general bound at seven letters. -/
theorem seven_frequency_lower_bound {w : List (Fin 7)} (hw : IsSuperpermutation w)
    {a b : Fin 7} (hab : a ≠ b) : 1560 ≤ w.count a + w.count b := by
  simpa only [frequency_eq_count] using pair_frequency_lower_bound (k := 5) hw hab

section Attainment

open List

private def clusterExtension (x y : α) : List α → List α → List α
  | [], _ => []
  | z :: todo, done =>
    [z, x] ++ (todo ++ [y] ++ (done ++ [z])) ++
      clusterExtension x y todo (done ++ [z])

/-- The first double-copy row and the fresh symbols of each subsequent row.
The next row overlaps the previous one in all but the first symbol of its
unmarked part. The arguments track the two sides of the second marked letter. -/
private def cluster (x y : α) (todo done : List α) : List α :=
  let q := todo ++ [y] ++ done
  q ++ [x] ++ q ++ clusterExtension x y todo done

private theorem next_cluster_infix (x y z : α) (todo done : List α) :
    cluster x y todo (done ++ [z]) <:+: cluster x y (z :: todo) done := by
  refine ⟨(z :: (todo ++ [y] ++ done)) ++ [x, z], [], ?_⟩
  simp [cluster, clusterExtension, append_assoc]

private theorem row_infix_cluster (x y : α) (front back done : List α) :
    let q := back ++ [y] ++ (done ++ front)
    (q ++ [x] ++ q) <:+: cluster x y (front ++ back) done := by
  induction front generalizing done with
  | nil =>
    dsimp [cluster]
    exact ⟨[], clusterExtension x y back done, by simp⟩
  | cons z zs ih =>
    have h := ih (done ++ [z])
    have h' := h.trans (next_cluster_infix x y z (zs ++ back) done)
    simpa [append_assoc] using h'

private theorem cluster_extension_counts [DecidableEq α] {x y : α} (hxy : x ≠ y)
    (todo done : List α) (hx : x ∉ todo ++ done) (hy : y ∉ todo ++ done) :
    (clusterExtension x y todo done).count x = todo.length ∧
    (clusterExtension x y todo done).count y = todo.length := by
  induction todo generalizing done with
  | nil => simp [clusterExtension]
  | cons z zs ih =>
    have hx' : x ∉ zs ++ (done ++ [z]) := by simpa [or_comm, or_left_comm] using hx
    have hy' : y ∉ zs ++ (done ++ [z]) := by simpa [or_comm, or_left_comm] using hy
    obtain ⟨h1, h2⟩ := ih (done ++ [z]) hx' hy'
    have hz₁ : z ≠ x := fun h => hx (by simp [h])
    have hz₂ : z ≠ y := fun h => hy (by simp [h])
    have hc₁ : x ∉ zs := fun h => hx (by simp [h])
    have hc₂ : y ∉ zs := fun h => hy (by simp [h])
    have hd₁ : x ∉ done := fun h => hx' (by simp [h])
    have hd₂ : y ∉ done := fun h => hy' (by simp [h])
    simp [clusterExtension, count_append, count_cons_of_ne, h1, h2, hz₁, hz₂, hxy,
      Ne.symm hxy, count_eq_zero_of_not_mem, hc₁, hc₂, hd₁, hd₂, Nat.add_comm]

private theorem cluster_counts [DecidableEq α] {x y : α} (hxy : x ≠ y)
    (r : List α) (hx : x ∉ r) (hy : y ∉ r) :
    (cluster x y r []).count x = r.length + 1 ∧
    (cluster x y r []).count y = r.length + 2 := by
  have ⟨h1, h2⟩ := cluster_extension_counts hxy r [] (by simpa) (by simpa)
  simp [cluster, count_append, count_eq_zero_of_not_mem, hx, hy, hxy, Ne.symm hxy,
    h1, h2, Nat.add_comm]
  omega

private theorem ofFn_infix_occurs {n : ℕ} {w : List (Fin n)} {p : Perm n}
    (h : ofFn p <:+: w) : ∃ s, OccursAt w p s := by
  obtain ⟨before, after, rfl⟩ := h
  refine ⟨before.length, fun i => ?_⟩
  rw [append_assoc, getElem?_append_right (by omega)]
  have h' : i.val < (ofFn p).length := by simp
  simp [getElem?_append_left h', List.getElem?_ofFn, i.isLt]

private def ordinaryAlphabet {k : ℕ} (a b : Fin (k + 2)) : List (Fin (k + 2)) :=
  ((finRange (k + 2)).erase a).erase b

private theorem mem_ordinaryAlphabet {k : ℕ} {a b z : Fin (k + 2)} :
    z ∈ ordinaryAlphabet a b ↔ z ≠ b ∧ z ≠ a := by
  simp [ordinaryAlphabet, (nodup_finRange _).mem_erase_iff,
    ((nodup_finRange _).erase _).mem_erase_iff]

private theorem ordinaryAlphabet_length {k : ℕ} {a b : Fin (k + 2)} (hab : a ≠ b) :
    (ordinaryAlphabet a b).length = k := by
  have h : b ∈ (finRange (k + 2)).erase a := by simp [Ne.symm hab]
  simp [ordinaryAlphabet, length_erase_of_mem h]

private theorem perm_infix_some_cluster {k : ℕ} {a b : Fin (k + 2)} (hab : a ≠ b)
    (p : Perm (k + 2)) :
    ∃ r ∈ (ordinaryAlphabet a b).permutations, ofFn p <:+: cluster a b r [] := by
  have hp : ofFn p ~ finRange (k + 2) := by rw [ofFn_eq_map]; exact p.map_finRange_perm
  have ha : a ∈ ofFn p := hp.mem_iff.mpr (mem_finRange _)
  obtain ⟨before, after, hsplit⟩ := append_of_mem ha
  let q := after ++ before
  have haq : a :: q ~ finRange (k + 2) := by
    rw [hsplit] at hp
    exact (perm_append_comm (l₁ := before) (l₂ := a :: after)).symm.trans hp
  have hbq : b ∈ q := by
    have hm := haq.mem_iff.mpr (mem_finRange b)
    simpa [Ne.symm hab] using hm
  obtain ⟨tail, head, hq⟩ := append_of_mem hbq
  let r := head ++ tail
  have hr : a :: b :: r ~ finRange (k + 2) := by
    rw [hq] at haq
    exact ((perm_append_comm (l₁ := tail) (l₂ := b :: head)).symm.cons a).trans haq
  have hn := hr.nodup_iff.mpr (nodup_finRange _)
  have hn' : r.Nodup := (nodup_cons.mp (nodup_cons.mp hn).2).2
  have hnoa : a ∉ r := fun hm => (nodup_cons.mp hn).1 (mem_cons_of_mem b hm)
  have hnob : b ∉ r := (nodup_cons.mp (nodup_cons.mp hn).2).1
  have hrmem : r ∈ (ordinaryAlphabet a b).permutations := by
    have hd : (ordinaryAlphabet a b).Nodup := ((nodup_finRange _).erase _).erase _
    rw [mem_permutations, perm_ext_iff_of_nodup hn' hd]
    intro z
    rw [mem_ordinaryAlphabet]
    constructor
    · intro hz
      exact ⟨fun e => hnob (e ▸ hz), fun e => hnoa (e ▸ hz)⟩
    · rintro ⟨hzb, hza⟩
      have hm := hr.mem_iff.mpr (mem_finRange z)
      simpa [hza, hzb] using hm
  refine ⟨r, hrmem, ?_⟩
  have hrow : (q ++ [a] ++ q) <:+: cluster a b r [] := by
    simpa [hq, r, append_assoc] using row_infix_cluster a b head tail []
  have hpq : ofFn p <:+: q ++ [a] ++ q := by
    refine ⟨after, before, ?_⟩
    rw [hsplit]
    simp [q, append_assoc]
  exact hpq.trans hrow

private theorem count_flatMap_const [BEq α] (rs : List β) (f : β → List α)
    (x : α) (c : ℕ) (h : ∀ r ∈ rs, (f r).count x = c) :
    (rs.flatMap f).count x = rs.length * c := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    have hr := h r (mem_cons_self)
    have ht : ∀ r ∈ rs, (f r).count x = c := fun r hmem => h r (mem_cons_of_mem _ hmem)
    simp [hr, ih ht, Nat.add_mul, Nat.add_comm]

/-- For any two distinct marked letters one can realize the extremal profile
in which the first occurs exactly `(n - 1)!` times. -/
theorem pair_frequency_attained {k : ℕ} {a b : Fin (k + 2)} (hab : a ≠ b) :
    ∃ w : List (Fin (k + 2)), IsSuperpermutation w ∧
      w.count a = (k + 1).factorial ∧ w.count b = (k + 1).factorial + k.factorial := by
  let rs := (ordinaryAlphabet a b).permutations
  let f := fun r => cluster a b r []
  have hlen : rs.length = k.factorial := by simp [rs, length_permutations, ordinaryAlphabet_length hab]
  refine ⟨rs.flatMap f, ?_, ?_, ?_⟩
  · intro p
    obtain ⟨r, hr, h⟩ := perm_infix_some_cluster hab p
    apply ofFn_infix_occurs
    apply h.trans
    change f r <:+: (rs.map f).flatten
    exact infix_of_mem_flatten (mem_map_of_mem hr)
  · have h : ∀ r ∈ rs, (f r).count a = k + 1 := by
      intro r hr
      have hp := mem_permutations.mp hr
      have hx : a ∉ r := fun hm => (mem_ordinaryAlphabet.mp (hp.mem_iff.mp hm)).2 rfl
      have hy : b ∉ r := fun hm => (mem_ordinaryAlphabet.mp (hp.mem_iff.mp hm)).1 rfl
      simpa [hp.length_eq, ordinaryAlphabet_length hab] using (cluster_counts hab r hx hy).1
    rw [count_flatMap_const rs f a (k + 1) h, hlen, Nat.factorial_succ, Nat.mul_comm]
  · have h : ∀ r ∈ rs, (f r).count b = k + 2 := by
      intro r hr
      have hp := mem_permutations.mp hr
      have hx : a ∉ r := fun hm => (mem_ordinaryAlphabet.mp (hp.mem_iff.mp hm)).2 rfl
      have hy : b ∉ r := fun hm => (mem_ordinaryAlphabet.mp (hp.mem_iff.mp hm)).1 rfl
      simpa [hp.length_eq, ordinaryAlphabet_length hab] using (cluster_counts hab r hx hy).2
    rw [count_flatMap_const rs f b (k + 2) h, hlen, Nat.factorial_succ, show k + 2 = (k + 1) + 1 by rfl,
      Nat.mul_add, Nat.mul_one, Nat.mul_comm k.factorial (k + 1)]

/-- Exact minimum of the frequency sum for arbitrary alphabet size `n = k + 2`. -/
theorem pair_frequency_minimum {k : ℕ} {a b : Fin (k + 2)} (hab : a ≠ b) :
    IsLeast {c : ℕ | ∃ w : List (Fin (k + 2)), IsSuperpermutation w ∧
      w.count a + w.count b = c} (2 * (k + 1).factorial + k.factorial) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨w, hw, ha, hb⟩ := pair_frequency_attained hab
    exact ⟨w, hw, by omega⟩
  · rintro c ⟨w, hw, rfl⟩
    simpa only [frequency_eq_count] using pair_frequency_lower_bound hw hab

end Attainment

section ExactGeometry

open List

private def ReadsAt {α : Type*} (w : List α) (s : ℕ) (v : List α) : Prop :=
  ∀ i : ℕ, i < v.length → w[s + i]? = v[i]?

private theorem reads_ofFn {n : ℕ} {w : List (Fin n)} {p : Perm n} {s : ℕ} :
    ReadsAt w s (ofFn p) ↔ OccursAt w p s := by
  constructor
  · intro h i
    simpa [List.getElem?_ofFn, i.isLt] using h i.val (by simp)
  · intro h i hi
    have hin : i < n := by simpa using hi
    simpa [List.getElem?_ofFn, hin] using h ⟨i, hin⟩

private theorem reads_append {α : Type*} {w u v : List α} {s : ℕ} :
    ReadsAt w s (u ++ v) ↔ ReadsAt w s u ∧ ReadsAt w (s + u.length) v := by
  constructor
  · intro h
    constructor
    · intro i hi
      rw [← List.getElem?_append_left (l₂ := v) hi]
      exact h i (by simp; omega)
    · intro i hi
      have ha := h (u.length + i) (by simp; omega)
      rwa [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, ← Nat.add_assoc] at ha
  · rintro ⟨hu, hv⟩ i hi
    by_cases hu' : i < u.length
    · rw [List.getElem?_append_left hu']
      exact hu i hu'
    · rw [List.getElem?_append_right (by omega)]
      have hh := hv (i - u.length) (by simp at hi; omega)
      rw [show s + u.length + (i - u.length) = s + i by omega] at hh
      exact hh

private theorem reads_unique {α : Type*} {w u v : List α} {s : ℕ}
    (hu : ReadsAt w s u) (hv : ReadsAt w s v) (h : u.length = v.length) : u = v := by
  apply List.ext_getElem? fun i => ?_
  by_cases hi : i < u.length
  · exact (hu i hi).symm.trans (hv i (h ▸ hi))
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

private theorem ofFn_shift {m : ℕ} (p : Perm (m + 1)) (d : Fin (m + 1)) :
    ofFn (shift p d) = (ofFn p).rotate d.val := by
  apply List.ext_getElem? fun i => ?_
  by_cases hi : i < m + 1
  · rw [List.getElem?_rotate (by simpa using hi)]
    simp only [List.getElem?_ofFn, List.length_ofFn, hi, dif_pos, Nat.mod_lt _ (Nat.succ_pos m)]
    apply congrArg some
    rw [shift_apply]
    exact congrArg p (Fin.ext (by simp only [Fin.val_add]; rw [Nat.add_comm]))
  · have h1 : (ofFn (shift p d)).length ≤ i := by simpa using (not_lt.mp hi)
    have h2 : ((ofFn p).rotate d.val).length ≤ i := by simpa using (not_lt.mp hi)
    rw [List.getElem?_eq_none h1, List.getElem?_eq_none h2]

private theorem perm_ofFn_finRange {n : ℕ} (p : Perm n) : ofFn p ~ finRange n := by
  rw [ofFn_eq_map]
  exact p.map_finRange_perm

private theorem exists_perm_ofFn {n : ℕ} {l : List (Fin n)} (h : l ~ finRange n) :
    ∃ p : Perm n, ofFn p = l := by
  have hn : l.length = n := by simpa using h.length_eq
  have hd := h.nodup_iff.mpr (nodup_finRange _)
  let f (i : Fin n) := l[i.val]'(by rw [hn]; exact i.isLt)
  have hf : Function.Bijective f := by
    constructor
    · intro i j he
      apply Fin.ext
      exact (List.Nodup.getElem_inj_iff hd).mp he
    · intro x
      obtain ⟨i, hi, he⟩ := (mem_iff_getElem.mp (h.mem_iff.mpr (mem_finRange x)))
      exact ⟨⟨i, by simpa [hn] using hi⟩, he⟩
  let p := Equiv.ofBijective f hf
  refine ⟨p, List.ext_getElem? fun i => ?_⟩
  by_cases hi : i < n
  · rw [List.getElem?_ofFn, dif_pos hi, List.getElem?_eq_getElem (by simpa [hn] using hi)]
    rfl
  · rw [List.getElem?_ofFn, dif_neg hi, List.getElem?_eq_none (by omega)]

private theorem perm_ofFn_injective {n : ℕ} :
    Function.Injective (fun p : Perm n => ofFn p) :=
  fun _ _ h => Equiv.ext (fun i => congrFun (List.ofFn_injective h) i)

private def lastOffset (k : ℕ) : Fin (k + 2) := Fin.last (k + 1)

private def rowBody {k : ℕ} (p : Perm (k + 2)) : List (Fin (k + 2)) :=
  ofFn fun i : Fin (k + 1) => p i.castSucc

private def rowLabel {k : ℕ} (p : Perm (k + 2)) : Fin (k + 2) := p (lastOffset k)

@[simp] private theorem rowBody_length {k : ℕ} (p : Perm (k + 2)) :
    (rowBody p).length = k + 1 := by simp [rowBody]

private theorem ofFn_row {k : ℕ} (p : Perm (k + 2)) :
    ofFn p = rowBody p ++ [rowLabel p] := by
  rw [List.ofFn_succ' (⇑p), List.concat_eq_append]
  rfl

private theorem ofFn_rowEnd {k : ℕ} (p : Perm (k + 2)) :
    ofFn (shift p (lastOffset k)) = [rowLabel p] ++ rowBody p := by
  rw [ofFn_shift, ofFn_row]
  simpa only [rowBody_length] using List.rotate_append_length_eq (rowBody p) [rowLabel p]

private theorem lastOffset_add_one (k : ℕ) : lastOffset k + 1 = 0 := by
  exact Fin.last_add_one _

private theorem lastOffset_eq_neg_one (k : ℕ) : lastOffset k = -1 := by
  exact eq_neg_of_add_eq_zero_left (lastOffset_add_one k)

private theorem row_inj {k : ℕ} {p q : Perm (k + 2)}
    (hb : rowBody p = rowBody q) (hl : rowLabel p = rowLabel q) : p = q :=
  perm_ofFn_injective (by change ofFn p = ofFn q; rw [ofFn_row, ofFn_row, hb, hl])

private theorem rowBody_nodup {k : ℕ} (p : Perm (k + 2)) : (rowBody p).Nodup := by
  have h := (perm_ofFn_finRange p).nodup_iff.mpr (nodup_finRange _)
  rw [ofFn_row] at h
  exact h.sublist (sublist_append_left _ _)

private theorem rowLabel_not_mem {k : ℕ} (p : Perm (k + 2)) : rowLabel p ∉ rowBody p := by
  have h := (perm_ofFn_finRange (shift p (lastOffset k))).nodup_iff.mpr (nodup_finRange _)
  rw [ofFn_rowEnd, singleton_append, nodup_cons] at h
  exact h.1

private theorem rowBody_contains {k : ℕ} (p : Perm (k + 2)) {x : Fin (k + 2)}
    (hx : x ≠ rowLabel p) : x ∈ rowBody p := by
  have h := (perm_ofFn_finRange p).mem_iff.mpr (mem_finRange x)
  rw [ofFn_row, List.mem_append, List.mem_singleton] at h
  exact h.resolve_right hx

private structure Tight {k : ℕ} (w : List (Fin (k + 2))) (a b : Fin (k + 2)) where
  distinct : a ≠ b
  start : Perm (k + 2) → ℕ
  selected : ∀ p, OccursAt w p (start p)
  minimum : frequency w a + frequency w b = 2 * (k + 1).factorial + k.factorial

namespace Tight

variable {k : ℕ} {w : List (Fin (k + 2))} {a b : Fin (k + 2)} (M : Tight w a b)

private abbrev Row := {p : Perm (k + 2) // p ∈ broken M.start}

private def atStart (r : M.Row) : ℕ := M.start r.val

private def body (r : M.Row) : List (Fin (k + 2)) := rowBody r.val

private def label (r : M.Row) : Fin (k + 2) := rowLabel r.val

private def atEnd (r : M.Row) : ℕ := M.atStart r + (k + 1)

private theorem row_missing (r : M.Row) : M.start r.val ≠ M.start (shift r.val (-1)) + 1 :=
  (mem_filter.mp r.property).2

private theorem row_index (r : M.Row) (i : Fin (k + 2)) :
    M.start (shift r.val i) = M.atStart r + i.val :=
  pair_frequency_equality_row M.selected M.distinct M.minimum _ (M.row_missing r) i

private theorem mark (r : M.Row) : M.label r = a ∨ M.label r = b :=
  (pair_frequency_equality_structure M.selected M.distinct M.minimum).2.1 _ (M.row_missing r)

private theorem start_inj : Function.Injective M.atStart := by
  intro r s h
  exact Subtype.ext (start_injective M.selected h)

private theorem same_orbit (r s : M.Row) (h : anchored a r.val = anchored a s.val) : r = s := by
  obtain ⟨q, _, hq⟩ := (pair_frequency_equality_structure M.selected M.distinct M.minimum).1
    (anchored a s.val) (anchored_at_zero _ _)
  exact Subtype.ext ((hq _ ⟨h, M.row_missing r⟩).trans (hq _ ⟨rfl, M.row_missing s⟩).symm)

private theorem all_windows (p : Perm (k + 2)) : ∃ r : M.Row, ∃ i, shift r.val i = p := by
  obtain ⟨q, hq, _⟩ := (pair_frequency_equality_structure M.selected M.distinct M.minimum).1
    (anchored a p) (anchored_at_zero _ _)
  refine ⟨⟨q, mem_filter.mpr ⟨mem_univ _, hq.2⟩⟩, q.symm a - p.symm a, ?_⟩
  have h := congrArg (fun v => shift v (-(p.symm a))) hq.1
  simpa [anchored, shift_shift, sub_eq_add_neg] using h

private theorem row_starts_read (r : M.Row) :
    ReadsAt w (M.atStart r) (M.body r ++ [M.label r]) := by
  unfold body label
  rw [← ofFn_row]
  exact reads_ofFn.mpr (M.selected r.val)

private theorem row_ends_read (r : M.Row) :
    ReadsAt w (M.atEnd r) ([M.label r] ++ M.body r) := by
  unfold body label
  rw [← ofFn_rowEnd]
  apply reads_ofFn.mpr
  have h : M.start (shift r.val (lastOffset k)) = M.atEnd r := M.row_index r _
  rw [← h]
  exact M.selected _

private theorem no_immediately_before (r : M.Row) (p : Perm (k + 2)) :
    M.start p + 1 ≠ M.atStart r := by
  intro h
  have hq := adjacent_rotation M.selected h.symm
  have hp : shift r.val (-1) = p := by rw [hq, shift_shift]; simp
  exact M.row_missing r (by rw [hp]; exact h.symm)

private theorem no_immediately_after (r : M.Row) (p : Perm (k + 2)) :
    M.start p ≠ M.atEnd r + 1 := by
  intro h
  have hend := M.row_index r (lastOffset k)
  change M.start (shift r.val (lastOffset k)) = M.atEnd r at hend
  have hq := adjacent_rotation M.selected (h.trans (congrArg (· + 1) hend.symm))
  rw [shift_shift, lastOffset_add_one, shift_zero] at hq
  have he : M.atStart r = M.atEnd r + 1 := by simpa only [hq] using h
  unfold atEnd at he
  omega

private theorem next_of_start (r : M.Row) {p : Perm (k + 2)}
    (h : M.start p = M.atEnd r + 2) :
    ∃ s : M.Row, M.atStart s = M.atStart r + (k + 3) := by
  have hb : M.start p ≠ M.start (shift p (-1)) + 1 := by
    intro hbad
    exact M.no_immediately_after r (shift p (-1)) (by omega)
  exact ⟨⟨p, mem_filter.mpr ⟨mem_univ _, hb⟩⟩, by
    change M.start p = _
    unfold atEnd at h
    omega⟩

private theorem prev_of_end (r : M.Row) {p : Perm (k + 2)}
    (h : M.start p + 2 = M.atStart r) :
    ∃ s : M.Row, M.atStart s + (k + 3) = M.atStart r := by
  have hpre : shift (shift p 1) (-1) = p := by rw [shift_shift]; simp
  have hb : M.start (shift p 1) ≠ M.start (shift (shift p 1) (-1)) + 1 := by
    intro hh
    rw [hpre] at hh
    exact M.no_immediately_before r (shift p 1) (by omega)
  let s : M.Row := ⟨shift p 1, mem_filter.mpr ⟨mem_univ _, hb⟩⟩
  have hh := M.row_index s (lastOffset k)
  have hsh : shift s.val (lastOffset k) = p := by
    change shift (shift p 1) (lastOffset k) = p
    rw [shift_shift, add_comm 1, lastOffset_add_one, shift_zero]
  rw [hsh] at hh
  exact ⟨s, by change M.start p = M.atStart s + (k + 1) at hh; omega⟩

private theorem next_rule {r s : M.Row} (h : M.atStart s = M.atStart r + (k + 3)) :
    M.label s = M.label r ∧ M.body s = (M.body r).rotate 1 := by
  let p := shift r.val (lastOffset k)
  have hp : OccursAt w p (M.atEnd r) := by
    have hloc : M.start p = M.atEnd r := M.row_index r _
    rw [← hloc]
    exact M.selected p
  have he : M.atStart s = M.atEnd r + 2 := by unfold atEnd; omega
  have hs : OccursAt w s.val (M.atEnd r + 2) := by rw [← he]; exact M.selected _
  have hne : s.val ≠ shift p 2 := by
    intro hh
    have heq : anchored a s.val = anchored a r.val := by
      rw [hh, anchored_shift]; exact anchored_shift _ _ _
    have hsr := M.same_orbit s r heq
    rw [hsr] at h
    omega
  obtain ⟨hlabel, hpen⟩ := two_step_overlap hp hs hne
  have hp0 : p 0 = M.label r := by simp [p, shift_apply, label, rowLabel]
  have hp1 : p 1 = r.val 0 := by simp [p, shift_apply, lastOffset_add_one]
  have hsl : M.label s = M.label r := hlabel.trans hp0
  refine ⟨hsl, ?_⟩
  obtain ⟨z, zs, hb⟩ : ∃ z zs, M.body r = z :: zs := by
    cases hh : M.body r with
    | nil => have := rowBody_length r.val; change (M.body r).length = _ at this; simp [hh] at this
    | cons z zs => exact ⟨z, zs, rfl⟩
  have hlen : zs.length = k := by
    have := rowBody_length r.val
    change (M.body r).length = _ at this
    simp only [hb, length_cons] at this
    omega
  have hread := M.row_ends_read r
  rw [hb, show [M.label r] ++ z :: zs = [M.label r,z] ++ zs by rfl, reads_append] at hread
  have hzs : ReadsAt w (M.atStart s) zs := by simpa [he] using hread.2
  have hbodyz : (M.body s)[k]? = some z := by
    have hh := (reads_append.mp (M.row_starts_read r)).1 0 (by simp [hb])
    have hz : r.val 0 = z := by
      have h0 := M.selected r.val 0
      change w[M.atStart r + (0 : ℕ)]? = some (r.val 0) at h0
      simp only [Nat.add_zero, hb, getElem?_cons_zero] at hh h0
      exact Option.some.inj (h0.symm.trans hh)
    have h' : s.val (Fin.last k).castSucc = z := hpen.trans (hp1.trans hz)
    unfold body rowBody
    rw [List.getElem?_ofFn, dif_pos (Nat.lt_succ_self k)]
    exact congrArg some h'
  have htake : (M.body s).take k = zs := by
    refine reads_unique (s := M.atStart s) (w := w) ?_ hzs ?_
    · intro i hi
      have hil : i < k := by rw [List.length_take] at hi; omega
      rw [List.getElem?_take_of_lt hil]
      exact (reads_append.mp (M.row_starts_read s)).1 i (by simpa [body] using Nat.lt_succ_of_lt hil)
    · simp [body, hlen]
  have hdrop : (M.body s).drop k = [z] := by
    have hlen' : ((M.body s).drop k).length = 1 := by simp [body]
    apply List.ext_getElem? fun i => ?_
    cases i with
    | zero => simpa [getElem?_drop] using hbodyz
    | succ i => rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp)]
  rw [hb]
  simp only [List.rotate_cons_succ, List.rotate_zero, ← htake, ← hdrop, List.take_append_drop]

private theorem other_before {r : M.Row} {y : Fin (k + 2)}
    (hy : y = a ∨ y = b) (hyl : y ≠ M.label r)
    (hno : ¬ ∃ s : M.Row, M.atStart s + (k + 3) = M.atStart r) :
    (M.body r)[k]? = some y := by
  have hgap : ∀ p, M.start p + 1 ≠ M.start r.val ∧ M.start p + 2 ≠ M.start r.val := by
    intro p
    exact ⟨M.no_immediately_before r p, fun hp => hno (M.prev_of_end r hp)⟩
  have hh := (pair_frequency_equality_gap M.selected M.distinct M.minimum r.val).2 hgap y hy
  let i := r.val.symm y
  have hi : i.val < k + 2 := i.isLt
  have hin : i.val ≠ k + 1 := by
    intro he
    have h' : i = lastOffset k := Fin.ext he
    exact hyl (by rw [label, rowLabel, ← h']; exact (r.val.apply_symm_apply _).symm)
  have he : i = (Fin.last k).castSucc := Fin.ext (by change _ = k; omega)
  have huv : r.val (Fin.last k).castSucc = y := by rw [← he]; exact r.val.apply_symm_apply _
  unfold body rowBody
  rw [List.getElem?_ofFn, dif_pos (Nat.lt_succ_self k)]
  exact congrArg some huv

private theorem other_after {r : M.Row} {y : Fin (k + 2)}
    (hy : y = a ∨ y = b) (hyl : y ≠ M.label r)
    (hno : ¬ ∃ s : M.Row, M.atStart s = M.atStart r + (k + 3)) :
    (M.body r)[0]? = some y := by
  let p := shift r.val (lastOffset k)
  have hp : M.start p = M.atEnd r := M.row_index r (lastOffset k)
  have hgap : ∀ q, M.start q ≠ M.start p + 1 ∧ M.start q ≠ M.start p + 2 := by
    rw [hp]
    exact fun q => ⟨M.no_immediately_after r q, fun hq => hno (M.next_of_start r hq)⟩
  have hh := (pair_frequency_equality_gap M.selected M.distinct M.minimum p).1 hgap y hy
  let i := p.symm y
  have hin : i.val ≠ 0 := by
    intro he
    have h' : i = 0 := Fin.ext he
    have hl : p 0 = M.label r := by simp [p, label, rowLabel, shift_apply]
    exact hyl ((p.apply_symm_apply _).symm.trans ((congrArg p h').trans hl))
  have he : i = 1 := Fin.ext (by change _ = 1; omega)
  have huv : p 1 = y := by rw [← he]; exact p.apply_symm_apply _
  change r.val (lastOffset k + 1) = y at huv
  rw [lastOffset_add_one] at huv
  unfold body rowBody
  rw [List.getElem?_ofFn, dif_pos (Nat.zero_lt_succ k)]
  simpa only [Fin.castSucc_zero] using congrArg some huv

private def Marked (a b x : Fin (k + 2)) : Prop := x = a ∨ x = b

private def otherMark (a b x : Fin (k + 2)) : Fin (k + 2) := if x = a then b else a

private theorem other_marked (a b x : Fin (k + 2)) : Marked a b (otherMark a b x) := by
  by_cases h : x = a <;> simp [otherMark, Marked, h]

private theorem other_ne (hab : a ≠ b) {x : Fin (k + 2)} (hx : Marked a b x) : otherMark a b x ≠ x := by
  rcases hx with h | h
  · simpa only [otherMark, h, if_pos rfl] using Ne.symm hab
  · simpa only [otherMark, h, if_neg (Ne.symm hab)] using hab

private theorem advance (r : M.Row) (x y : Fin (k + 2)) (hy : Marked a b y)
    (hne : y ≠ x) (moved tail done : List (Fin (k + 2)))
    (hmem : y ∉ moved) (hl : M.label r = x)
    (hb : M.body r = moved ++ tail ++ [y] ++ done) :
    ∃ s : M.Row, M.label s = x ∧ M.atStart s = M.atStart r + moved.length * (k + 3) ∧
      M.body s = tail ++ [y] ++ (done ++ moved) := by
  induction moved generalizing r done with
  | nil => exact ⟨r, hl, by simp, by simpa using hb⟩
  | cons z zs ih =>
    have hyz : y ≠ z := fun he => hmem (by simp [he])
    have hnext : ∃ s : M.Row, M.atStart s = M.atStart r + (k + 3) := by
      apply Classical.byContradiction
      intro hno
      have h' := M.other_after hy (by simpa only [hl] using hne) hno
      simp only [hb, cons_append, getElem?_cons_zero, Option.some.injEq] at h'
      exact hyz h'.symm
    obtain ⟨s, hs⟩ := hnext
    obtain ⟨hsl, hsb⟩ := M.next_rule hs
    have hb' : M.body s = zs ++ tail ++ [y] ++ (done ++ [z]) := by
      simp [hsb, hb, append_assoc]
    obtain ⟨t, htl, ht, htb⟩ := ih s (done ++ [z]) (fun hz => hmem (mem_cons_of_mem _ hz))
      (hsl.trans hl) hb'
    refine ⟨t, htl, ?_, by simpa [append_assoc] using htb⟩
    rw [ht, hs, length_cons, Nat.add_mul]
    omega

private theorem rewind (r : M.Row) (x y : Fin (k + 2)) (hy : Marked a b y)
    (hne : y ≠ x) (moved tail done : List (Fin (k + 2)))
    (hmem : y ∉ moved) (hl : M.label r = x)
    (hb : M.body r = tail ++ [y] ++ (done ++ moved)) :
    ∃ s : M.Row, M.label s = x ∧ M.atStart s + moved.length * (k + 3) = M.atStart r ∧
      M.body s = moved ++ tail ++ [y] ++ done := by
  induction moved using List.reverseRecOn generalizing r tail with
  | nil => exact ⟨r, hl, by simp, by simpa using hb⟩
  | append_singleton zs z ih =>
    have hyz : z ≠ y := fun he => hmem (by simp [he])
    let mid := tail ++ [y] ++ (done ++ zs)
    have hmid : M.body r = mid ++ [z] := by simpa [mid, append_assoc] using hb
    have hlen : mid.length = k := by
      have h := rowBody_length r.val
      change (M.body r).length = _ at h
      rw [hmid, length_append, length_singleton] at h
      omega
    have hprev : ∃ s : M.Row, M.atStart s + (k + 3) = M.atStart r := by
      apply Classical.byContradiction
      intro hno
      have h' := M.other_before hy (by simpa only [hl] using hne) hno
      rw [hmid, getElem?_append_right (by omega), show k - mid.length = 0 by omega] at h'
      exact hyz (Option.some.inj h')
    obtain ⟨s, hs⟩ := hprev
    obtain ⟨hsl, hsb⟩ := M.next_rule hs.symm
    have hb' : M.body s = z :: mid := by
      apply List.rotate_injective 1
      change (M.body s).rotate 1 = (z :: mid).rotate 1
      rw [← hsb, hmid]
      simp
    have hbody : M.body s = (z :: tail) ++ [y] ++ (done ++ zs) := by
      simpa [mid, append_assoc] using hb'
    obtain ⟨t, htl, ht, htb⟩ := ih s (z :: tail) (fun hm => hmem (mem_append_left _ hm))
      (hsl.symm.trans hl) hbody
    refine ⟨t, htl, ?_, by simpa [append_assoc] using htb⟩
    rw [length_append, length_singleton, Nat.add_mul]
    omega

end Tight

private theorem rotated_anchor {p q : Perm (k + 2)} (x : Fin (k + 2))
    (h : ofFn p ~r ofFn q) : anchored x p = anchored x q := by
  obtain ⟨i, hi⟩ := h
  let d : Fin (k + 2) := ⟨i % (k + 2), Nat.mod_lt _ (by omega)⟩
  have hd : shift p d = q := by
    apply perm_ofFn_injective
    change ofFn (shift p d) = ofFn q
    rw [ofFn_shift]
    have hmod := List.rotate_mod (ofFn p) i
    simp only [List.length_ofFn] at hmod
    exact hmod.trans hi
  rw [← hd, anchored_shift]

private theorem rotated_same_label {p q : Perm (k + 2)}
    (h : ofFn p ~r ofFn q) (hl : rowLabel p = rowLabel q) : p = q := by
  have hp : p.symm (rowLabel p) = lastOffset k := p.symm_apply_apply _
  have hq : q.symm (rowLabel p) = lastOffset k := hl.symm ▸ q.symm_apply_apply _
  have hrot := rotated_anchor (rowLabel p) h
  rw [anchored, hp, anchored, hq] at hrot
  have he := congrArg (fun r => shift r (-(lastOffset k))) hrot
  simpa [shift_shift] using he

private theorem ordinary_complete {r : List (Fin (k + 2))}
    (hab : a ≠ b) (hr : r ~ ordinaryAlphabet a b) :
    r ++ [b, a] ~ finRange (k + 2) := by
  have hn : (ordinaryAlphabet a b).Nodup := ((nodup_finRange _).erase _).erase _
  have hm (x : Fin (k + 2)) : x ∈ r ↔ x ≠ b ∧ x ≠ a :=
    hr.mem_iff.trans mem_ordinaryAlphabet
  have hnodup : (r ++ [b, a]).Nodup := by
    apply List.Nodup.append (hr.nodup_iff.mpr hn) (by simp [Ne.symm hab])
    intro x hx hy
    rcases (show x = b ∨ x = a by simpa using hy) with he | he
    · exact ((hm x).mp hx).1 he
    · exact ((hm x).mp hx).2 he
  rw [List.perm_ext_iff_of_nodup hnodup (nodup_finRange _)]
  intro x
  simp only [List.mem_append, hm, List.mem_cons, not_mem_nil, or_false, mem_finRange, iff_true]
  exact em (x = b) |>.elim (fun h => Or.inr (Or.inl h)) (fun hb =>
    (em (x = a)).elim (fun h => Or.inr (Or.inr h)) (fun ha => Or.inl ⟨hb, ha⟩))

namespace Tight

variable {k : ℕ} {w : List (Fin (k + 2))} {a b : Fin (k + 2)} (M : Tight w a b)

private def Group (r : List (Fin (k + 2))) (x : Fin (k + 2)) : Prop :=
  ∃ s : M.Row, M.label s = x ∧ M.body s = r ++ [otherMark a b x]

private theorem group_row (head : M.Row) (x : Fin (k + 2)) (hx : Marked a b x)
    (front back : List (Fin (k + 2))) (hl : M.label head = x)
    (hb : M.body head = (front ++ back) ++ [otherMark a b x]) :
    ∃ s : M.Row, M.label s = x ∧ M.atStart s = M.atStart head + front.length * (k + 3) ∧
      M.body s = back ++ [otherMark a b x] ++ front := by
  let y := otherMark a b x
  have hy : Marked a b y := other_marked a b x
  have hxy : y ≠ x := other_ne M.distinct hx
  have hn : (M.body head).Nodup := rowBody_nodup head.val
  rw [hb, append_assoc, nodup_append] at hn
  have hmem : y ∉ front := fun h => hn.2.2 h (by simp [y])
  have hh := M.advance head x y hy hxy front back [] hmem hl (by simpa [y] using hb)
  simpa [y] using hh

private theorem every_row_from_group (s : M.Row) :
    ∃ (r : List (Fin (k + 2))) (head : M.Row) (front back : List (Fin (k + 2))),
      r = front ++ back ∧ r ~ ordinaryAlphabet a b ∧ M.label head = M.label s ∧
      M.body head = r ++ [otherMark a b (M.label s)] ∧
      M.atStart head + front.length * (k + 3) = M.atStart s ∧
      M.body s = back ++ [otherMark a b (M.label s)] ++ front := by
  let x := M.label s
  let y := otherMark a b x
  have hx : Marked a b x := M.mark s
  have hy : Marked a b y := other_marked a b x
  have hne : y ≠ x := other_ne M.distinct hx
  obtain ⟨back, front, hd⟩ := List.append_of_mem (rowBody_contains s.val hne)
  change M.body s = back ++ y :: front at hd
  have hnodup : (M.body s).Nodup := rowBody_nodup s.val
  rw [hd, nodup_append, nodup_cons] at hnodup
  have hyf : y ∉ front := hnodup.2.1.1
  have hxb : x ∉ M.body s := rowLabel_not_mem s.val
  have hyb : y ∉ back := fun hm => hnodup.2.2 hm (by simp)
  have hpeople (z : Fin (k + 2)) : z ∈ front ++ back ↔ z ≠ y ∧ z ≠ x := by
    constructor
    · intro hm
      refine ⟨fun h => ?_, fun h => ?_⟩
      · subst z
        exact (mem_append.mp hm).elim hyf hyb
      · subst z
        rw [hd] at hxb
        exact hxb ((mem_append.mp hm).elim (fun he => mem_append_right _
          (mem_cons_of_mem _ he)) (mem_append_left _))
    · rintro ⟨hzy, hzx⟩
      have hm : z ∈ M.body s := rowBody_contains s.val hzx
      rw [hd, List.mem_append, List.mem_cons] at hm
      exact mem_append.mpr (hm.elim Or.inr (fun h => Or.inl (h.resolve_left hzy)))
  have hnodup' : (front ++ back).Nodup := by
    refine List.Nodup.append hnodup.2.1.2 hnodup.1 ?_
    intro z hz₁ hz₂
    exact hnodup.2.2 hz₂ (mem_cons_of_mem _ hz₁)
  have hperm : front ++ back ~ ordinaryAlphabet a b := by
    have ho : (ordinaryAlphabet a b).Nodup := ((nodup_finRange _).erase _).erase _
    rw [List.perm_ext_iff_of_nodup hnodup' ho]
    intro z
    rw [hpeople, mem_ordinaryAlphabet]
    rcases hx with h | h
    · simp [y, otherMark, h]
    · simp [y, otherMark, h, Ne.symm M.distinct, and_comm]
  obtain ⟨head, hhl, hhs, hhb⟩ := M.rewind s x y hy hne front back [] hyf rfl
    (by simpa [append_assoc] using hd)
  exact ⟨front ++ back, head, front, back, rfl, hperm, hhl, by simpa [y] using hhb, hhs,
    by simpa [y, append_assoc] using hd⟩

private theorem group_no_mixed (front back : List (Fin (k + 2))) :
    ¬ (M.Group (front ++ back) a ∧ M.Group (back ++ front) b) := by
  rintro ⟨⟨sa, hla, hba⟩, ⟨sb, hlb, hbb⟩⟩
  obtain ⟨ra, hra, _, ha⟩ := M.group_row sa a (.inl rfl) front back hla hba
  obtain ⟨rb, hrb, _, hb⟩ := M.group_row sb b (.inr rfl) back front hlb hbb
  have ha' : ofFn ra.val = (back ++ [b]) ++ (front ++ [a]) := by
    rw [ofFn_row]
    change M.body ra ++ [M.label ra] = _
    rw [ha, hra, otherMark, if_pos rfl, append_assoc]
  have hb' : ofFn rb.val = (front ++ [a]) ++ (back ++ [b]) := by
    rw [ofFn_row]
    change M.body rb ++ [M.label rb] = _
    rw [hb, hrb, otherMark, if_neg (Ne.symm M.distinct), append_assoc]
  have hrot : ofFn ra.val ~r ofFn rb.val := by
    rw [ha', hb']
    exact List.isRotated_append
  have he := M.same_orbit ra rb (rotated_anchor _ hrot)
  have h := congrArg M.label he
  exact M.distinct (hra.symm.trans (h.trans hrb))

private theorem group_exists {r : List (Fin (k + 2))} (hr : r ~ ordinaryAlphabet a b) :
    M.Group r a ∨ M.Group r b := by
  obtain ⟨p, hp⟩ := exists_perm_ofFn (ordinary_complete M.distinct hr)
  obtain ⟨s, i, hsi⟩ := M.all_windows p
  have hrot : ofFn s.val ~r ofFn p := ⟨i.val, (ofFn_shift s.val i).symm.trans
    (congrArg (fun q : Perm (k + 2) => ofFn q) hsi)⟩
  rcases M.mark s with hs | hs
  · left
    have hpn : rowLabel p = a := by
      have h := congrArg List.getLast? hp
      have ht : [b, a].getLast? = some a := rfl
      simpa only [ofFn_row, List.getLast?_append, List.getLast?_singleton,
        ht, Option.some_or, Option.some.injEq] using h
    have he := rotated_same_label hrot (hs.trans hpn.symm)
    refine ⟨s, hs, ?_⟩
    have he' : M.body s ++ [a] = (r ++ [b]) ++ [a] := by
      calc
        M.body s ++ [a] = M.body s ++ [M.label s] := congrArg (fun x => M.body s ++ [x]) hs.symm
        _ = ofFn s.val := (ofFn_row _).symm
        _ = (r ++ [b]) ++ [a] := by rw [he, hp, List.append_assoc]; rfl
    simpa [otherMark] using List.append_cancel_right he'
  · right
    have ht : ([a] ++ r ++ [b]) ~r ofFn p := by
      rw [hp, show r ++ [b, a] = (r ++ [b]) ++ [a] by simp [append_assoc], append_assoc]
      exact List.isRotated_append
    obtain ⟨q, hq⟩ := exists_perm_ofFn (ht.perm.trans (perm_ofFn_finRange p))
    have hqn : rowLabel q = b := by
      have h := congrArg List.getLast? hq
      simpa only [ofFn_row, List.getLast?_append, List.getLast?_singleton,
        Option.some_or, Option.some.injEq] using h
    have hqp : ofFn q ~r ofFn p := by rw [hq]; exact ht
    have he := rotated_same_label (hrot.trans hqp.symm) (hs.trans hqn.symm)
    have hb : M.body s = a :: r := by
      apply List.append_cancel_right (bs := [b])
      calc
        M.body s ++ [b] = M.body s ++ [M.label s] := congrArg (fun x => M.body s ++ [x]) hs.symm
        _ = ofFn s.val := (ofFn_row _).symm
        _ = (a :: r) ++ [b] := by rw [he, hq]; rfl
    obtain ⟨head, hl, _, hbody⟩ := M.rewind s b a (.inl rfl) M.distinct r [] []
      (fun hm => ((mem_ordinaryAlphabet.mp (hr.mem_iff.mp hm)).2 rfl)) hs (by simpa using hb)
    exact ⟨head, hl, by simpa [otherMark, Ne.symm M.distinct] using hbody⟩

end Tight

end ExactGeometry

section CycleClasses

open List

private def permutationSet [DecidableEq α] (l : List α) : Finset (List α) :=
  l.permutations.toFinset

@[simp] private theorem mem_permutationSet [DecidableEq α] {r l : List α} :
    r ∈ permutationSet l ↔ r ~ l := by
  simp [permutationSet, List.mem_permutations]

private theorem permutationSet_card [DecidableEq α] {l : List α} (hl : l.Nodup) :
    (permutationSet l).card = l.length.factorial := by
  rw [permutationSet, List.toFinset_card_of_nodup (List.nodup_permutations _ hl),
    List.length_permutations]

private def cycleAnchors [DecidableEq α] (l : List α) (z : α) : Finset (List α) :=
  (permutationSet l).filter fun r => r.head? = some z

private def cycleUnion [DecidableEq α] (s : Finset (List α)) : Finset (List α) :=
  s.biUnion fun r => r.cyclicPermutations.toFinset

private theorem mem_cycleUnion [DecidableEq α] {s : Finset (List α)} {r : List α} :
    r ∈ cycleUnion s ↔ ∃ u ∈ s, r ~r u := by
  simp [cycleUnion, List.mem_cyclicPermutations_iff]

private theorem same_head_rotation {α : Type*} {r u : List α} {z : α}
    (hn : r.Nodup) (hr : r.head? = some z) (hu : u.head? = some z)
    (h : r ~r u) : r = u := by
  have hpos : 0 < r.length := by
    cases r with
    | nil => simp at hr
    | cons _ _ => simp
  obtain ⟨i, hi⟩ := h
  rw [← List.rotate_mod] at hi
  have hm : i % r.length < r.length := Nat.mod_lt _ hpos
  have h₁ := (List.head?_rotate hm).symm
  rw [hi, hu] at h₁
  rw [List.head?_eq_getElem?] at hr
  have hh : r[i % r.length] = r[0] := by
    rw [List.getElem?_eq_getElem hm] at h₁
    rw [List.getElem?_eq_getElem hpos] at hr
    exact Option.some.inj (h₁.trans hr.symm)
  have hd := (List.Nodup.getElem_inj_iff hn).mp hh
  rwa [hd, List.rotate_zero] at hi

private theorem cycleAnchors_cover [DecidableEq α] {l r : List α} {z : α}
    (hz : z ∈ l) (hr : r ~ l) : r ∈ cycleUnion (cycleAnchors l z) := by
  obtain ⟨u, v, h⟩ := List.append_of_mem (hr.mem_iff.mpr hz)
  have hrot : r ~r z :: v ++ u := by
    rw [h]
    exact List.isRotated_append (l := u) (l' := z :: v)
  refine mem_cycleUnion.mpr ⟨z :: v ++ u, ?_, hrot⟩
  exact Finset.mem_filter.mpr ⟨mem_permutationSet.mpr (hrot.perm.symm.trans hr), rfl⟩

private theorem cycleUnion_card [DecidableEq α] {l : List α} {s : Finset (List α)} {z : α}
    (hn : l.Nodup) (hz : z ∈ l) (hs : s ⊆ cycleAnchors l z) :
    (cycleUnion s).card = s.card * l.length := by
  have hd : (s : Set (List α)).PairwiseDisjoint (fun r => r.cyclicPermutations.toFinset) := by
    intro r hr q hq he
    apply Finset.disjoint_left.mpr
    intro u hu hv
    have hr' := Finset.mem_filter.mp (hs hr)
    have hq' := Finset.mem_filter.mp (hs hq)
    have hrp := mem_permutationSet.mp hr'.1
    have ht₁ := List.mem_cyclicPermutations_iff.mp (List.mem_toFinset.mp hu)
    have ht₂ := List.mem_cyclicPermutations_iff.mp (List.mem_toFinset.mp hv)
    exact he (same_head_rotation (hrp.nodup_iff.mpr hn) hr'.2 hq'.2 (ht₁.symm.trans ht₂))
  rw [cycleUnion, Finset.card_biUnion hd]
  apply Finset.sum_const_nat
  intro r hr
  have hrp := mem_permutationSet.mp (Finset.mem_filter.mp (hs hr)).1
  have hnr : r.Nodup := hrp.nodup_iff.mpr hn
  have hzr : z ∈ r := hrp.mem_iff.mpr hz
  have hrne : r ≠ [] := by intro h; simp [h] at hzr
  rw [List.toFinset_card_of_nodup hnr.cyclicPermutations,
    List.length_cyclicPermutations_of_ne_nil _ hrne, hrp.length_eq]

private theorem cycleAnchors_card [DecidableEq α] {l : List α} {z : α}
    (hn : l.Nodup) (hz : z ∈ l) :
    (cycleAnchors l z).card = (l.length - 1).factorial := by
  have hsets : cycleUnion (cycleAnchors l z) = permutationSet l := by
    ext r
    rw [mem_permutationSet]
    constructor
    · intro h
      obtain ⟨u, hu, hru⟩ := mem_cycleUnion.mp h
      exact hru.perm.trans (mem_permutationSet.mp (Finset.mem_filter.mp hu).1)
    · exact cycleAnchors_cover hz
  have h := cycleUnion_card hn hz (s := cycleAnchors l z) (by rfl)
  rw [hsets, permutationSet_card hn] at h
  obtain ⟨t, ht⟩ : ∃ t, l.length = t + 1 := by
    have hl : 0 < l.length := List.length_pos_of_ne_nil (by intro e; simp [e] at hz)
    exact ⟨l.length - 1, by omega⟩
  rw [ht, Nat.factorial_succ, Nat.mul_comm (t + 1)] at h
  rw [ht, Nat.add_sub_cancel]
  exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos _) h.symm

private theorem stable_filter_cycleUnion [DecidableEq α] {l : List α} {z : α}
    (hz : z ∈ l) (flipped : List α → Prop) [DecidablePred flipped]
    (stable : ∀ {r u}, r ~ l → r ~r u → (flipped r ↔ flipped u)) :
    (permutationSet l).filter flipped = cycleUnion ((cycleAnchors l z).filter flipped) := by
  ext r
  rw [Finset.mem_filter, mem_permutationSet, mem_cycleUnion]
  constructor
  · rintro ⟨hr, hf⟩
    obtain ⟨u, hu, hru⟩ := mem_cycleUnion.mp (cycleAnchors_cover hz hr)
    exact ⟨u, Finset.mem_filter.mpr ⟨hu, (stable hr hru).mp hf⟩, hru⟩
  · rintro ⟨u, hu, hru⟩
    have hup := mem_permutationSet.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1
    have hr := hru.perm.trans hup
    exact ⟨hr, (stable hr hru).mpr (Finset.mem_filter.mp hu).2⟩

end CycleClasses

section Packing

open List

private theorem reads_take {w v : List α} {s d : ℕ} (h : ReadsAt w s v) :
    ReadsAt w s (v.take d) := by
  intro i hi
  rw [List.length_take] at hi
  rw [List.getElem?_take_of_lt (by omega)]
  exact h i (by omega)

private theorem reads_drop {w v : List α} {s d : ℕ} (h : ReadsAt w s v) :
    ReadsAt w (s + d) (v.drop d) := by
  intro i hi
  rw [List.length_drop] at hi
  rw [List.getElem?_drop, Nat.add_assoc]
  exact h (d+i) (by omega)

private theorem reads_overlap {w u v : List α} {s t : ℕ}
    (hu : ReadsAt w s u) (hv : ReadsAt w t v) (hst : s ≤ t) (hlen : u.length ≤ v.length) :
    u.drop (t - s) <+: v := by
  apply List.prefix_iff_eq_take.mpr
  have hh : ReadsAt w t (u.drop (t-s)) := by
    simpa only [Nat.add_sub_of_le hst] using (reads_drop (d := t-s) hu)
  exact reads_unique hh (reads_take hv) (by rw [List.length_take, List.length_drop]; omega)

private theorem reads_bound {w v : List α} {s : ℕ}
    (h : ReadsAt w s v) (hv : 0 < v.length) : s + v.length ≤ w.length := by
  have hi : v.length - 1 < v.length := by omega
  have hh := h (v.length - 1) hi
  rw [List.getElem?_eq_getElem hi] at hh
  obtain ⟨hh', _⟩ := List.getElem?_eq_some_iff.mp hh
  omega

private theorem infix_reads {w v : List α} (h : v <:+: w) :
    ∃ s, ReadsAt w s v := by
  obtain ⟨u, t, rfl⟩ := h
  refine ⟨u.length, ?_⟩
  intro i hi
  rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hi]

private theorem reads_infix {w v : List α} {s : ℕ} (h : ReadsAt w s v) (hv : 0 < v.length) :
    v <:+: w := by
  have hlen := reads_bound h hv
  have hd : ReadsAt w s (w.drop s) := by
    intro i hi
    rw [List.getElem?_drop]
  have ht : v = (w.drop s).take v.length :=
    reads_unique h (reads_take hd) (by rw [List.length_take, List.length_drop]; omega)
  rw [ht]
  exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

private def pathCost (distance : ι → ι → ℕ) (head : ι) : List ι → ℕ
  | [] => 0
  | next :: tail => distance head next + pathCost distance next tail

private theorem pathCost_bound (st : ι → ℕ) (distance : ι → ι → ℕ) (cap add remove : ℕ)
    (head : ι) (tail : List ι)
    (order : (head :: tail).Pairwise (fun x y => st x < st y))
    (height : ∀ x ∈ head :: tail, st x ≤ cap)
    (step : ∀ x ∈ head :: tail, ∀ y ∈ head :: tail, st x < st y →
      distance x y + remove ≤ st y - st x + add) :
    pathCost distance head tail + st head + tail.length * remove ≤ cap + tail.length * add := by
  induction tail generalizing head with
  | nil => simpa [pathCost] using height head (List.mem_cons_self)
  | cons next tail ih =>
    have hord := (List.pairwise_cons.mp order)
    have hin : ∀ x ∈ next :: tail, x ∈ head :: next :: tail :=
      fun _ hx => List.mem_cons_of_mem _ hx
    have hi := ih next hord.2 (fun x hx => height x (hin x hx))
      (fun x hx y hy => step x (hin x hx) y (hin y hy))
    have hlt := hord.1 next (List.mem_cons_self)
    have hs := step head List.mem_cons_self next (hin _ List.mem_cons_self) hlt
    simp only [pathCost, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- Assemble a prescribed order using certified overlaps. Gaps can be omitted.
For letters absent from every removed suffix, the resulting count is the sum
of the counts in the individual blocks. -/
private theorem pack_words [BEq α] (block : ι → List α) (st : ι → ℕ)
    (distance : ι → ι → ℕ) (len : ℕ) (marked : α → Prop)
    (head : ι) (tail : List ι)
    (order : (head :: tail).Pairwise (fun x y => st x < st y))
    (size : ∀ x ∈ head :: tail, (block x).length = len)
    (overlap : ∀ x ∈ head :: tail, ∀ y ∈ head :: tail, st x < st y →
      (block x).drop (distance x y) <+: block y)
    (noMark : ∀ x ∈ head :: tail, ∀ y ∈ head :: tail, st x < st y →
      ∀ a, marked a → ((block x).drop (distance x y)).count a = 0) :
    ∃ u : List α, block head <+: u ∧ (∀ x ∈ head :: tail, block x <:+: u) ∧
      u.length ≤ len + pathCost distance head tail ∧
      ∀ a, marked a → u.count a = ((head :: tail).map (fun x => (block x).count a)).sum := by
  induction tail generalizing head with
  | nil =>
    refine ⟨block head, ⟨[], by simp⟩, ?_, ?_, ?_⟩
    · intro x hx
      have hx' : x = head := by simpa using hx
      subst x
      exact ⟨[], [], by simp⟩
    · simp [pathCost, size head List.mem_cons_self]
    · simp
  | cons next tail ih =>
    have hord := (List.pairwise_cons.mp order)
    have hin : ∀ x ∈ next :: tail, x ∈ head :: next :: tail :=
      fun _ hx => List.mem_cons_of_mem _ hx
    obtain ⟨v, hv, hcontains, hvlen, hvc⟩ := ih next hord.2 (fun x hx => size x (hin x hx))
      (fun x hx y hy => overlap x (hin x hx) y (hin y hy))
      (fun x hx y hy => noMark x (hin x hx) y (hin y hy))
    let d := distance head next
    have hs := hord.1 next List.mem_cons_self
    have hh := overlap head List.mem_cons_self next (hin _ List.mem_cons_self) hs
    have hp : block head <+: (block head).take d ++ v := by
      obtain ⟨endPart, he⟩ := hh.trans hv
      exact ⟨endPart, by rw [← he, ← List.append_assoc, List.take_append_drop]⟩
    refine ⟨(block head).take d ++ v, hp, ?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with hx | hx
      · rw [hx]
        exact hp.isInfix
      · exact (hcontains x hx).trans (List.suffix_append _ _).isInfix
    · rw [List.length_append, List.length_take, pathCost]
      change min d (block head).length + v.length ≤ len + (d + pathCost distance next tail)
      omega
    · intro a ha
      have hz := noMark head List.mem_cons_self next (hin _ List.mem_cons_self) hs a ha
      have hc := congrArg (List.count a) (List.take_append_drop d (block head))
      rw [List.count_append, hz, Nat.add_zero] at hc
      rw [List.count_append, hc, hvc a ha]
      rfl

private theorem order_by_position [DecidableEq ι] {s : Finset ι} {st : ι → ℕ}
    (hinj : Set.InjOn st (s : Set ι)) :
    ∃ l : List ι, l.Nodup ∧ (∀ x, x ∈ l ↔ x ∈ s) ∧
      l.length = s.card ∧ l.Pairwise (fun x y => st x < st y) := by
  let l := s.toList.mergeSort fun x y => decide (st x ≤ st y)
  have hn : l.Nodup := (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)
  have hm (x) : x ∈ l ↔ x ∈ s :=
    (List.mergeSort_perm _ _).mem_iff.trans Finset.mem_toList
  have hle : l.Pairwise (fun x y => st x ≤ st y) := by
    have h := List.sorted_mergeSort (le := fun x y => decide (st x ≤ st y))
      (fun x y z hxy hyz => decide_eq_true (Nat.le_trans (of_decide_eq_true hxy) (of_decide_eq_true hyz)))
      (fun x y => by
        by_cases h : st x ≤ st y
        · simp [h]
        · simp [Nat.le_of_lt (Nat.lt_of_not_ge h)])
      s.toList
    simpa only [l, decide_eq_true_eq] using h
  have improve (t : List ι) (hnd : t.Nodup) (hmem : ∀ x ∈ t, x ∈ s)
      (hle' : t.Pairwise (fun x y => st x ≤ st y)) : t.Pairwise (fun x y => st x < st y) := by
    induction t with
    | nil => simp
    | cons x xs ih =>
      refine List.pairwise_cons.mpr ⟨?_, ?_⟩
      · intro y hy
        have hh := (List.pairwise_cons.mp hle').1 y hy
        have hxy : x ≠ y := fun he => (List.nodup_cons.mp hnd).1 (he ▸ hy)
        have hsx := hmem x List.mem_cons_self
        have hsy := hmem y (List.mem_cons_of_mem _ hy)
        exact lt_of_le_of_ne hh (fun he => hxy (hinj hsx hsy he))
      · exact ih (List.nodup_cons.mp hnd).2
          (fun z hz => hmem z (List.mem_cons_of_mem _ hz))
          (List.pairwise_cons.mp hle').2
  exact ⟨l, hn, hm, by simp [l], improve l hn (fun x hx => (hm x).mp hx) hle⟩

end Packing

section GroupLayout

open List
namespace Tight

variable {k : ℕ} {w : List (Fin (k + 2))} {a b : Fin (k + 2)} (M : Tight w a b)

private theorem group_exclusive {r : List (Fin (k + 2))} :
    ¬ (M.Group r a ∧ M.Group r b) := by
  simpa using M.group_no_mixed [] r

private theorem group_b_stable (hk : 0 < k) {r u : List (Fin (k + 2))}
    (hr : r ~ ordinaryAlphabet a b) (hrot : r ~r u) :
    M.Group r b ↔ M.Group u b := by
  have oneWay {v t : List (Fin (k + 2))} (ht : t ~ ordinaryAlphabet a b)
      (h : v ~r t) (hv : M.Group v b) : M.Group t b := by
    rcases M.group_exists ht with ha | hb
    · obtain ⟨i, hi⟩ := h.symm
      let cut := i % t.length
      have hpos : 0 < t.length := by rw [ht.length_eq, ordinaryAlphabet_length M.distinct]; exact hk
      have hcut' : cut ≤ t.length := (Nat.mod_lt _ hpos).le
      have h₁ : t = t.take cut ++ t.drop cut := (List.take_append_drop _ _).symm
      have h₂ : v = t.drop cut ++ t.take cut := by
        rw [← List.rotate_eq_drop_append_take hcut']
        exact ((List.rotate_mod _ _).trans hi).symm
      have hbad := M.group_no_mixed (t.take cut) (t.drop cut)
      rw [← h₁, ← h₂] at hbad
      exact False.elim (hbad ⟨ha, hv⟩)
    · exact hb
  exact ⟨oneWay (hrot.perm.symm.trans hr) hrot, oneWay hr hrot.symm⟩

private abbrev Keys (a b : Fin (k + 2)) := ↥(permutationSet (ordinaryAlphabet a b))

private theorem key_perm (r : Keys a b) : r.val ~ ordinaryAlphabet a b :=
  mem_permutationSet.mp r.property

private theorem key_length (hab : a ≠ b) (r : Keys a b) : r.val.length = k :=
  (key_perm r).length_eq.trans (ordinaryAlphabet_length hab)

private theorem key_no_mark (r : Keys a b) {x : Fin (k + 2)} (hx : Marked a b x) :
    x ∉ r.val := by
  intro hm
  have hh := mem_ordinaryAlphabet.mp ((key_perm r).mem_iff.mp hm)
  exact hx.elim hh.2 hh.1

private noncomputable def groupMark (r : Keys a b) : Fin (k + 2) :=
  if M.Group r.val b then b else a

private theorem groupMark_marked (r : Keys a b) : Marked a b (M.groupMark r) := by
  unfold groupMark
  split <;> simp [Marked]

private theorem groupMark_spec (r : Keys a b) : M.Group r.val (M.groupMark r) := by
  unfold groupMark
  split
  · assumption
  · rename_i h
    exact (M.group_exists (key_perm r)).resolve_right h

private theorem groupMark_unique (r : Keys a b) {x : Fin (k + 2)} (hx : Marked a b x)
    (h : M.Group r.val x) : x = M.groupMark r := by
  rcases hx with rfl | rfl
  · unfold groupMark
    simp only [if_neg (fun hb => M.group_exclusive ⟨h,hb⟩)]
  · simp [groupMark, h]

private noncomputable def headRow (r : Keys a b) : M.Row :=
  (M.groupMark_spec r).choose

private theorem head_spec (r : Keys a b) :
    M.label (M.headRow r) = M.groupMark r ∧
      M.body (M.headRow r) = r.val ++ [otherMark a b (M.groupMark r)] :=
  (M.groupMark_spec r).choose_spec

private theorem group_row_spec (r : Keys a b) (i : Fin (k + 1)) :
    ∃ s : M.Row, M.label s = M.groupMark r ∧
      M.atStart s = M.atStart (M.headRow r) + i.val * (k + 3) ∧
      M.body s = r.val.drop i.val ++ [otherMark a b (M.groupMark r)] ++ r.val.take i.val := by
  have hh := (M.head_spec r).2
  nth_rw 1 [← List.take_append_drop i.val r.val] at hh
  obtain ⟨s, hl, hs, hb⟩ := M.group_row (M.headRow r) (M.groupMark r)
    (M.groupMark_marked r) (r.val.take i.val) (r.val.drop i.val) (M.head_spec r).1 hh
  refine ⟨s, hl, ?_, hb⟩
  simpa [key_length M.distinct r, Nat.min_eq_left (Nat.le_of_lt_succ i.isLt)] using hs

private noncomputable def rowAt (r : Keys a b) (i : Fin (k + 1)) : M.Row :=
  (M.group_row_spec r i).choose

private theorem row_spec (r : Keys a b) (i : Fin (k + 1)) :
    M.label (M.rowAt r i) = M.groupMark r ∧
      M.atStart (M.rowAt r i) = M.atStart (M.headRow r) + i.val * (k + 3) ∧
      M.body (M.rowAt r i) = r.val.drop i.val ++ [otherMark a b (M.groupMark r)] ++ r.val.take i.val :=
  (M.group_row_spec r i).choose_spec

private theorem rowAt_zero (r : Keys a b) : M.rowAt r 0 = M.headRow r := by
  apply M.start_inj
  simpa using (M.row_spec r 0).2.1

private theorem rowAt_inj {r q : Keys a b} {i j : Fin (k + 1)}
    (h : M.rowAt r i = M.rowAt q j) : r = q ∧ i = j := by
  have hs₁ := M.row_spec r i
  have hs₂ := M.row_spec q j
  have hlabel : M.groupMark r = M.groupMark q := by
    rw [h] at hs₁
    exact hs₁.1.symm.trans hs₂.1
  let y := otherMark a b (M.groupMark r)
  let s := M.rowAt r i
  have he₁ : M.body s = r.val.drop i.val ++ [y] ++ r.val.take i.val := hs₁.2.2
  have he₂ : M.body s = q.val.drop j.val ++ [y] ++ q.val.take j.val := by
    simpa only [s, h, y, hlabel] using hs₂.2.2
  have hy₁ : (M.body s)[(r.val.drop i.val).length]? = some y := by
    rw [he₁, List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self]
    rfl
  have hy₂ : (M.body s)[(q.val.drop j.val).length]? = some y := by
    rw [he₂, List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self]
    rfl
  obtain ⟨h₁, hh₁⟩ := List.getElem?_eq_some_iff.mp hy₁
  obtain ⟨h₂, hh₂⟩ := List.getElem?_eq_some_iff.mp hy₂
  have hnd : (M.body s).Nodup := rowBody_nodup s.val
  have hlen := (List.Nodup.getElem_inj_iff hnd).mp (hh₁.trans hh₂.symm)
  rw [List.length_drop, List.length_drop, key_length M.distinct r, key_length M.distinct q] at hlen
  have hi := i.isLt
  have hj := j.isLt
  have hij : i = j := Fin.ext (by omega)
  subst j
  refine ⟨Subtype.ext ?_, rfl⟩
  have hlen' : (r.val.drop i.val).length = (q.val.drop i.val).length := by
    rw [List.length_drop, List.length_drop, key_length M.distinct r, key_length M.distinct q]
  have hcat := he₁.symm.trans he₂
  rw [List.append_assoc, List.append_assoc] at hcat
  obtain ⟨hu, hv⟩ := List.append_inj hcat hlen'
  have hv' : r.val.take i.val = q.val.take i.val := by simpa using hv
  calc
    r.val = r.val.take i.val ++ r.val.drop i.val := (List.take_append_drop _ _).symm
    _ = q.val.take i.val ++ q.val.drop i.val := by rw [hu, hv']
    _ = q.val := List.take_append_drop _ _

private theorem rowAt_surj (s : M.Row) : ∃ r i, M.rowAt r i = s := by
  obtain ⟨r, head, front, back, hre, hr, hl, hb, hs, hsb⟩ := M.every_row_from_group s
  let q : Keys a b := ⟨r, mem_permutationSet.mpr hr⟩
  have hm := M.groupMark_unique q (M.mark s) ⟨head, hl, hb⟩
  have hh : M.headRow q = head := by
    apply Subtype.ext
    exact row_inj ((M.head_spec q).2.trans (by simpa only [q, ← hm] using hb.symm))
      ((M.head_spec q).1.trans (hm.symm.trans hl.symm))
  let i : Fin (k + 1) := ⟨front.length, by
    have hlen := key_length M.distinct q
    change r.length = k at hlen
    rw [hre, List.length_append] at hlen
    omega⟩
  refine ⟨q, i, M.start_inj ?_⟩
  have hstep := (M.row_spec q i).2.1
  rw [hh] at hstep
  exact hstep.trans hs

private def overhead (k : ℕ) : ℕ := (k + 1) * (k + 3)

private noncomputable def position (r : Keys a b) : ℕ := M.atStart (M.headRow r)

private theorem positions_injective : Function.Injective M.position := by
  intro r q h
  have hh : M.headRow r = M.headRow q := M.start_inj h
  exact (M.rowAt_inj (i := 0) (j := 0)
    ((M.rowAt_zero r).trans (hh.trans (M.rowAt_zero q).symm))).1

private theorem group_spacing {r q : Keys a b} (h : M.position r < M.position q) :
    M.position r + overhead k ≤ M.position q := by
  by_contra! hsmall
  let d := M.position q - M.position r
  let t := d / (k + 3)
  let s := d % (k + 3)
  have hdecomp : s + (k + 3) * t = d := Nat.mod_add_div _ _
  have hs : s < k + 3 := Nat.mod_lt _ (by omega)
  have hdsmall : d < (k + 1) * (k + 3) := by unfold overhead at hsmall; omega
  have ht : t < k + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hdsmall
  let atRow := M.rowAt r ⟨t, ht⟩
  have hq : M.position q = M.atStart atRow + s := by
    have hr := (M.row_spec r ⟨t, ht⟩).2.1
    change M.atStart atRow = M.position r + t * (k + 3) at hr
    rw [Nat.mul_comm (k + 3) t] at hdecomp
    omega
  by_cases hwithin : s < k + 2
  · let i : Fin (k + 2) := ⟨s, hwithin⟩
    have he : (M.headRow q).val = shift atRow.val i :=
      start_injective M.selected (hq.trans (M.row_index atRow i).symm)
    have hh : M.headRow q = atRow := M.same_orbit _ _ (by rw [he, anchored_shift])
    have hj := M.rowAt_inj ((M.rowAt_zero q).trans hh)
    exact (Nat.ne_of_lt h) (congrArg M.position hj.1).symm
  · have he : s = k + 2 := by omega
    exact M.no_immediately_after atRow (M.headRow q).val (by
      change M.position q = M.atStart atRow + (k + 1) + 1
      omega)

private theorem group_reads (r : Keys a b) :
    ReadsAt w (M.position r) r.val ∧ ReadsAt w (M.position r + overhead k) r.val := by
  have hh := M.row_starts_read (M.headRow r)
  rw [(M.head_spec r).2, List.append_assoc, reads_append] at hh
  refine ⟨hh.1, ?_⟩
  let i := Fin.last k
  let s := M.rowAt r i
  have h := M.row_spec r i
  have hbody : M.body s = [otherMark a b (M.groupMark r)] ++ r.val := by
    have hlen := key_length M.distinct r
    have hd : r.val.drop i.val = [] := List.drop_eq_nil_of_le (by change r.val.length ≤ k; omega)
    have ht : r.val.take i.val = r.val := List.take_of_length_le (by change r.val.length ≤ k; omega)
    simpa only [hd, ht, List.nil_append] using h.2.2
  have hh' := M.row_ends_read s
  rw [hbody, ← List.append_assoc, reads_append] at hh'
  have he : M.atEnd s + ([M.label s] ++ [otherMark a b (M.groupMark r)]).length =
      M.position r + overhead k := by
    change M.atStart s + (k + 1) + 2 = _
    have he' : M.atStart s = M.position r + k * (k + 3) := h.2.1
    rw [he', overhead, Nat.add_mul]
    simp
    omega
  simpa only [he] using hh'.2

end Tight
end GroupLayout

section Shortest

open List

/-- Every permutation of the given alphabet occurs as a contiguous factor. -/
def CoversAlphabet (letters w : List α) : Prop :=
  ∀ r, r ~ letters → r <:+: w

private theorem cover_exists (l : List α) : ∃ w, CoversAlphabet l w := by
  refine ⟨l.permutations.flatten, fun r hr => ?_⟩
  exact List.infix_of_mem_flatten (List.mem_permutations.mpr hr)

private theorem cover_length_exists (l : List α) :
    ∃ j, ∃ w : List α, CoversAlphabet l w ∧ w.length = j := by
  obtain ⟨w, hw⟩ := cover_exists l
  exact ⟨w.length, w, hw, rfl⟩

/-- The smallest length of a word covering all permutations of an alphabet. -/
noncomputable def shortestCoverLength (letters : List α) : ℕ :=
  Nat.find (cover_length_exists letters)

private theorem shortestCover_spec (l : List α) :
    ∃ w, CoversAlphabet l w ∧ w.length = shortestCoverLength l :=
  Nat.find_spec (cover_length_exists l)

private theorem shortestCover_le {l w : List α} (h : CoversAlphabet l w) :
    shortestCoverLength l ≤ w.length :=
  Nat.find_min' (cover_length_exists l) ⟨w,h,rfl⟩

private theorem superperm_iff_covers {n : ℕ} {w : List (Fin n)} (hn : 0 < n) :
    IsSuperpermutation w ↔ CoversAlphabet (finRange n) w := by
  constructor
  · intro h r hr
    obtain ⟨p, rfl⟩ := exists_perm_ofFn hr
    obtain ⟨s, hs⟩ := h p
    exact reads_infix (reads_ofFn.mpr hs) (by simpa using hn)
  · intro h p
    exact ofFn_infix_occurs (h _ (perm_ofFn_finRange p))

/-- The usual shortest superpermutation length, with alphabet `Fin n`. -/
noncomputable def shortestSuperpermutationLength (n : ℕ) : ℕ :=
  shortestCoverLength (finRange n)

/-- The length definition is the minimum for the contiguous-window predicate. -/
theorem shortestSuperpermutationLength_spec {n : ℕ} (hn : 0 < n) :
    IsLeast {len : ℕ | ∃ w : List (Fin n), IsSuperpermutation w ∧ w.length = len}
      (shortestSuperpermutationLength n) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨w, hw, hl⟩ := shortestCover_spec (List.finRange n)
    exact ⟨w, (superperm_iff_covers hn).mpr hw, hl⟩
  · rintro len ⟨w, hw, rfl⟩
    exact shortestCover_le ((superperm_iff_covers hn).mp hw)

private theorem covers_map_leftInverse {l w : List α} {f : α → β} {g : β → α}
    (hf : Function.LeftInverse g f) (hw : CoversAlphabet l w) :
    CoversAlphabet (l.map f) (w.map f) := by
  intro r hr
  have hh : (r.map g) ~ l := by
    have h' := hr.map g
    rwa [List.map_map, show g ∘ f = id from funext hf, List.map_id] at h'
  have hcov := (hw _ hh).map f
  have hfg : (r.map g).map f = r := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id r]
    apply List.map_congr_left
    intro y hy
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp (hr.mem_iff.mp hy)
    exact congrArg f (hf x)
  rwa [hfg] at hcov

private theorem covers_map_rightInverseOn {l : List α} {w : List β} {f : α → β} {g : β → α}
    (hf : Function.LeftInverse g f) (hw : CoversAlphabet (l.map f) w) :
    CoversAlphabet l (w.map g) := by
  intro r hr
  have hc := (hw _ (hr.map f)).map g
  rwa [List.map_map, show g ∘ f = id from funext hf, List.map_id] at hc

private theorem shortestCover_map {l : List α} {f : α → β} {g : β → α}
    (hf : Function.LeftInverse g f) : shortestCoverLength (l.map f) = shortestCoverLength l := by
  apply le_antisymm
  · obtain ⟨w, hw, hlen⟩ := shortestCover_spec l
    have h := shortestCover_le (covers_map_leftInverse hf hw)
    simpa only [List.length_map, hlen] using h
  · obtain ⟨w, hw, hlen⟩ := shortestCover_spec (l.map f)
    have h := shortestCover_le (covers_map_rightInverseOn hf hw)
    simpa only [List.length_map, hlen] using h

private theorem ordinary_min_length {k : ℕ} (hk : 0 < k) {a b : Fin (k + 2)}
    (hab : a ≠ b) :
    shortestCoverLength (ordinaryAlphabet a b) = shortestSuperpermutationLength k := by
  let l := ordinaryAlphabet a b
  have hl : l.length = k := ordinaryAlphabet_length hab
  have hn : l.Nodup := ((nodup_finRange _).erase _).erase _
  let f (i : Fin k) : Fin (k + 2) := l[i.val]'(by rw [hl]; exact i.isLt)
  have hf : Function.Injective f := by
    intro i j he
    exact Fin.ext ((List.Nodup.getElem_inj_iff hn).mp he)
  haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hm : (finRange k).map f = l := by
    rw [← List.ofFn_eq_map]
    apply List.ext_getElem? fun i => ?_
    rw [List.getElem?_ofFn]
    by_cases hi : i < k
    · rw [dif_pos hi, List.getElem?_eq_getElem (by omega)]
    · rw [dif_neg hi, List.getElem?_eq_none (by omega)]
  change shortestCoverLength l = shortestCoverLength (finRange k)
  rw [← hm]
  exact shortestCover_map (Function.leftInverse_invFun hf)

end Shortest

section TightResults

open List
namespace Tight

variable {k : ℕ} {w : List (Fin (k + 2))} {a b : Fin (k + 2)} (M : Tight w a b)

private theorem keys_card (hab : a ≠ b) : Fintype.card (Keys a b) = k.factorial := by
  have hnodup : (ordinaryAlphabet a b).Nodup := ((nodup_finRange _).erase _).erase _
  change Fintype.card ↥(permutationSet (ordinaryAlphabet a b)) = _
  rw [Fintype.card_coe, permutationSet_card hnodup, ordinaryAlphabet_length hab]

private theorem b_rows_count :
    (brokenExcept M.start a).card =
      ((permutationSet (ordinaryAlphabet a b)).filter fun r => M.Group r b).card * (k + 1) := by
  let s := (permutationSet (ordinaryAlphabet a b)).filter fun r => M.Group r b
  let key (r : ↥s) : Keys a b := ⟨r.val, (Finset.mem_filter.mp r.property).1⟩
  let toRow (p : ↥s × Fin (k + 1)) := M.rowAt (key p.1) p.2
  have label_b (p : ↥s × Fin (k + 1)) : M.label (toRow p) = b := by
    exact (M.row_spec _ _).1.trans ((M.groupMark_unique (key p.1) (.inr rfl)
      (Finset.mem_filter.mp p.1.property).2).symm)
  let f (p : ↥s × Fin (k + 1)) : ↥(brokenExcept M.start a) :=
    ⟨(toRow p).val, Finset.mem_filter.mpr ⟨(toRow p).property, by
      change M.label (toRow p) ≠ a
      rw [label_b]
      exact Ne.symm M.distinct⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro p q he
      have hh : toRow p = toRow q := Subtype.ext
        (congrArg (fun x : ↥(brokenExcept M.start a) => x.val) he)
      have h := M.rowAt_inj hh
      exact Prod.ext (Subtype.ext (congrArg (fun x : Keys a b => x.val) h.1)) h.2
    · intro p
      let r : M.Row := ⟨p.val, (Finset.mem_filter.mp p.property).1⟩
      have hne : M.label r ≠ a := (Finset.mem_filter.mp p.property).2
      have hl : M.label r = b := (M.mark r).resolve_left hne
      obtain ⟨q, i, hq⟩ := M.rowAt_surj r
      have he : M.groupMark q = b := (M.row_spec q i).1.symm.trans
        ((congrArg M.label hq).trans hl)
      have hgb := M.groupMark_spec q
      rw [he] at hgb
      let t : ↥s := ⟨q.val, Finset.mem_filter.mpr ⟨q.property, hgb⟩⟩
      refine ⟨(t,i), Subtype.ext ?_⟩
      exact congrArg (fun x : M.Row => x.val) hq
  have he := Fintype.card_congr (Equiv.ofBijective f hf)
  simpa only [s, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] using he.symm

include M in
private theorem profile (hk : 0 < k) :
    ∃ j ≤ (k - 1).factorial,
      w.count a = (k + 1).factorial + k * j ∧
      w.count b = (k + 1).factorial + k.factorial - k * j := by
  let l := ordinaryAlphabet a b
  have hn : l.Nodup := ((nodup_finRange _).erase _).erase _
  have hl : l.length = k := ordinaryAlphabet_length M.distinct
  obtain ⟨z, hz⟩ : ∃ z, z ∈ l := by
    cases h : l with
    | nil => simp only [h, List.length_nil] at hl; omega
    | cons z zs => exact ⟨z, by simp [h]⟩
  let S := (cycleAnchors l z).filter (fun r => M.Group r b)
  have hcount := cycleUnion_card hn hz (s := S) (Finset.filter_subset _ _)
  rw [← stable_filter_cycleUnion hz _ (M.group_b_stable hk), hl] at hcount
  have hbounded : S.card ≤ (k - 1).factorial := by
    calc
      S.card ≤ (cycleAnchors l z).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = (k - 1).factorial := (cycleAnchors_card hn hz).trans
        (congrArg (fun x : ℕ => (x-1).factorial) hl)
  have hbrows := M.b_rows_count
  change (brokenExcept M.start a).card =
    ((permutationSet l).filter fun r => M.Group r b).card * (k + 1) at hbrows
  rw [hcount] at hbrows
  have hcounts := (broken_counts_at_equality M.selected M.distinct M.minimum).2.1
  have he : frequency w a - (k+1).factorial = S.card * k := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _)
    rw [← hcounts, hbrows, Nat.mul_comm (k+1)]
  have hbase : (k + 1).factorial ≤ frequency w a := by
    rw [← used_card M.selected a 0]
    exact Finset.card_le_card (used_subset M.selected a 0)
  refine ⟨S.card, hbounded, ?_, ?_⟩
  · rw [← frequency_eq_count, Nat.mul_comm k]
    omega
  · have hs := M.minimum
    rw [← frequency_eq_count, Nat.mul_comm k]
    omega

private theorem overhead_total (k : ℕ) :
    k.factorial * overhead k = (k + 2).factorial + (k + 1).factorial := by
  rw [overhead, ← Nat.mul_assoc, Nat.mul_comm k.factorial (k + 1), ← Nat.factorial_succ,
    show k + 3 = (k + 2) + 1 by rfl, Nat.mul_add, Nat.mul_one,
    Nat.mul_comm (k + 1).factorial (k + 2), ← Nat.factorial_succ]

include M in
private theorem ordinary_length_lower (hk : 0 < k) :
    (k + 2).factorial + (k + 1).factorial + shortestSuperpermutationLength k ≤ w.length := by
  let keys : Finset (Keys a b) := Finset.univ
  let d (x y : Keys a b) := M.position y - M.position x - overhead k
  obtain ⟨ls, _, hmem, hl, horder⟩ := order_by_position
    (s := keys) (st := M.position) M.positions_injective.injOn
  have hlen : ls.length = k.factorial := by
    rw [hl]
    change (Finset.univ : Finset (Keys a b)).card = _
    rw [Finset.card_univ, keys_card M.distinct]
  cases ls with
  | nil =>
    have hf := Nat.factorial_pos k
    simp only [List.length_nil] at hlen
    omega
  | cons head tail =>
    let cap := w.length - (k + overhead k)
    have height (x : Keys a b) : M.position x ≤ cap := by
      have hs := reads_bound (M.group_reads x).2 (by rw [key_length M.distinct x]; exact hk)
      rw [key_length M.distinct x] at hs
      unfold cap
      omega
    have hd (x y : Keys a b) (hxy : M.position x < M.position y) :
        d x y + overhead k = M.position y - M.position x := by
      have hs := M.group_spacing hxy
      unfold d
      omega
    have overlap (x y : Keys a b) (hxy : M.position x < M.position y) :
        x.val.drop (d x y) <+: y.val := by
      have hh := reads_overlap (M.group_reads x).2 (M.group_reads y).1
        (M.group_spacing hxy) (by rw [key_length M.distinct x, key_length M.distinct y])
      simpa only [d, Nat.sub_sub, Nat.add_comm (M.position x)] using hh
    obtain ⟨u, _, hu, hlenU, _⟩ := pack_words Subtype.val M.position d k
      (fun _ : Fin (k + 2) => False) head tail horder
      (fun x _ => key_length M.distinct x) (fun x _ y _ => overlap x y)
      (fun _ _ _ _ _ _ h => h.elim)
    have hcost := pathCost_bound M.position d cap 0 (overhead k) head tail horder
      (fun x _ => height x) (fun x _ y _ hxy => by rw [hd x y hxy]; simp)
    have hcov : CoversAlphabet (ordinaryAlphabet a b) u := by
      intro r hr
      let x : Keys a b := ⟨r, mem_permutationSet.mpr hr⟩
      exact hu x ((hmem x).mpr (Finset.mem_univ _))
    have hmin := shortestCover_le hcov
    rw [ordinary_min_length hk M.distinct] at hmin
    have hsum : k.factorial * overhead k = tail.length * overhead k + overhead k := by
      rw [← hlen, List.length_cons, Nat.add_mul, Nat.one_mul]
    rw [← overhead_total, hsum]
    have hcap : k + overhead k ≤ w.length := by
      have hraw := reads_bound (M.group_reads head).2 (by rw [key_length M.distinct head]; exact hk)
      rw [key_length M.distinct head] at hraw
      omega
    unfold cap at hcost
    simp only [Nat.mul_zero, Nat.add_zero] at hcost
    omega

end Tight

/-- All frequency pairs at equality have the required factorial profile. -/
theorem pair_frequency_profile_necessary {k : ℕ} (hk : 2 ≤ k)
    {w : List (Fin (k + 2))} (hw : IsSuperpermutation w) {a b : Fin (k + 2)} (hab : a ≠ b)
    (h : w.count a + w.count b = 2 * (k + 1).factorial + k.factorial) :
    ∃ j ≤ (k - 1).factorial, w.count a = (k + 1).factorial + k * j ∧
      w.count b = (k + 1).factorial + k.factorial - k * j := by
  choose start selected using hw
  exact (Tight.mk hab start selected (by simpa only [frequency_eq_count] using h)).profile (by omega)

/-- The length lower bound holds for every word at the extremal frequency sum. -/
theorem pair_frequency_length_lower_bound {k : ℕ} (hk : 2 ≤ k)
    {w : List (Fin (k + 2))} (hw : IsSuperpermutation w) {a b : Fin (k + 2)} (hab : a ≠ b)
    (h : w.count a + w.count b = 2 * (k + 1).factorial + k.factorial) :
    (k + 2).factorial + (k + 1).factorial + shortestSuperpermutationLength k ≤ w.length := by
  choose start selected using hw
  exact (Tight.mk hab start selected
    (by simpa only [frequency_eq_count] using h)).ordinary_length_lower (by omega)

end TightResults

section LiftConstruction

open List

private theorem cluster_prefix (x y : α) (r : List α) : r <+: cluster x y r [] := by
  unfold cluster
  simp only [List.append_nil, List.append_assoc]
  exact List.prefix_append _ _

private theorem cluster_suffix_aux (x y : α) (todo done : List α) :
    done ++ todo <:+ cluster x y todo done := by
  induction todo generalizing done with
  | nil =>
    simp only [List.append_nil, cluster, clusterExtension]
    exact (List.suffix_append [y] done).trans (List.suffix_append _ _)
  | cons z todo ih =>
    have hnext : cluster x y todo (done ++ [z]) <:+ cluster x y (z :: todo) done := by
      refine ⟨(z :: (todo ++ [y] ++ done)) ++ [x, z], ?_⟩
      simp [cluster, clusterExtension, List.append_assoc]
    simpa only [List.append_assoc, List.singleton_append] using (ih (done ++ [z])).trans hnext

private theorem cluster_suffix (x y : α) (r : List α) : r <:+ cluster x y r [] := by
  simpa only [List.nil_append] using cluster_suffix_aux x y r []

private theorem clusterExtension_length (x y : α) (todo done : List α)
    {k : ℕ} (h : todo.length + done.length = k) :
    (clusterExtension x y todo done).length = todo.length * (k + 3) := by
  induction todo generalizing done with
  | nil => simp [clusterExtension]
  | cons z zs ih =>
    have h' : zs.length + (done ++ [z]).length = k := by
      simp only [List.length_cons, List.length_nil, List.length_append, List.length_singleton] at h ⊢
      omega
    simp only [clusterExtension, List.length_append, List.length_cons, List.length_nil,
      List.length_singleton, Nat.add_mul, Nat.one_mul, ih _ h']
    simp only [List.length_cons, List.length_nil, List.length_append, List.length_singleton] at h ⊢
    omega

private theorem cluster_length (x y : α) (r : List α) {k : ℕ} (h : r.length = k) :
    (cluster x y r []).length = k + Tight.overhead k := by
  have hh := clusterExtension_length x y r [] (by simpa only [length_nil, Nat.add_zero] using h)
  simp only [cluster, List.length_append, List.length_singleton, List.length_nil, hh, h,
    Nat.add_zero, Tight.overhead, Nat.add_mul, Nat.one_mul]
  omega

private theorem rotate_infix_row (q : List α) (x : α) {p : List α}
    (h : p ~r (q ++ [x])) : p <:+: q ++ [x] ++ q := by
  obtain ⟨i, hi⟩ := h.symm
  let d := i % (q ++ [x]).length
  have hd : d ≤ q.length := by
    have h' : d < (q ++ [x]).length := Nat.mod_lt _ (by simp)
    exact Nat.le_of_lt_succ (by simpa only [List.length_append, List.length_singleton] using h')
  have hp : p = q.drop d ++ [x] ++ q.take d := by
    have hm := (List.rotate_mod (q ++ [x]) i).trans hi
    change (q ++ [x]).rotate d = p at hm
    rw [List.rotate_eq_drop_append_take (by simp; omega),
      List.drop_append_of_le_length hd, List.take_append_of_le_length hd] at hm
    exact hm.symm
  refine ⟨q.take d, q.drop d, ?_⟩
  rw [hp]
  have hq := List.take_append_drop d q
  calc
    q.take d ++ (q.drop d ++ [x] ++ q.take d) ++ q.drop d =
        (q.take d ++ q.drop d) ++ [x] ++ (q.take d ++ q.drop d) := by simp only [List.append_assoc]
    _ = q ++ [x] ++ q := by rw [hq]

private theorem key_coverage {k : ℕ} {a b : Fin (k + 2)} (hab : a ≠ b)
    (flip : List (Fin (k + 2)) → Prop) [DecidablePred flip]
    (stable : ∀ {r u}, r ~r u → (flip r ↔ flip u)) (p : Perm (k + 2)) :
    ∃ r, r ~ ordinaryAlphabet a b ∧
      ofFn p <:+: (if flip r then cluster b a r [] else cluster a b r []) := by
  have hp := perm_ofFn_finRange p
  obtain ⟨u,v,hpa⟩ := List.append_of_mem (hp.mem_iff.mpr (mem_finRange a))
  have hq : ofFn p ~r a :: v ++ u := by
    rw [hpa]
    exact List.isRotated_append (l := u) (l' := a :: v)
  have hpb : b ∈ v ++ u := by
    have hh := (hq.perm.symm.trans hp).mem_iff.mpr (mem_finRange b)
    simpa [Ne.symm hab] using hh
  obtain ⟨back,front,hbf⟩ := List.append_of_mem hpb
  have hA : ofFn p ~r (a :: back) ++ (b :: front) := by
    simpa only [List.cons_append, hbf] using hq
  have hB : ofFn p ~r (b :: front) ++ (a :: back) :=
    hA.trans List.isRotated_append
  have hA' : ofFn p ~r (back ++ [b] ++ front) ++ [a] := by
    apply hA.trans
    change [a] ++ (back ++ (b :: front)) ~r _
    rw [List.append_assoc back [b] front]
    exact List.isRotated_append
  have hB' : ofFn p ~r (front ++ [a] ++ back) ++ [b] := by
    apply hB.trans
    change [b] ++ (front ++ (a :: back)) ~r _
    rw [List.append_assoc front [a] back]
    exact List.isRotated_append
  have hc : a :: b :: (front ++ back) ~ finRange (k + 2) := by
    apply List.Perm.trans _ (hA.perm.symm.trans hp)
    change a :: ((b :: front) ++ back) ~ a :: (back ++ (b :: front))
    exact (List.perm_append_comm (l₁ := b :: front) (l₂ := back)).cons a
  have hkey : front ++ back ~ ordinaryAlphabet a b := by
    simpa [ordinaryAlphabet] using (hc.erase a).erase b
  by_cases hf : flip (front ++ back)
  · have hf' := (stable (List.isRotated_append (l := front) (l' := back))).mp hf
    refine ⟨back ++ front, List.perm_append_comm.trans hkey, ?_⟩
    rw [if_pos hf']
    have hrow := row_infix_cluster b a back front []
    simp only [List.nil_append] at hrow
    exact (rotate_infix_row (front ++ [a] ++ back) b hB').trans hrow
  · refine ⟨front ++ back, hkey, ?_⟩
    rw [if_neg hf]
    have hrow := row_infix_cluster a b front back []
    simp only [List.nil_append] at hrow
    exact (rotate_infix_row (back ++ [b] ++ front) a hA').trans hrow

private theorem sum_choice_counts {ι : Type*} (l : List ι) (P : ι → Prop)
    [DecidablePred P] (base : ℕ) :
    (l.map (fun x => base + if P x then 1 else 0)).sum =
      l.length * base + (l.filter (fun x => decide (P x))).length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases h : P x <;> simp [h, ih, Nat.add_mul] <;> omega

private theorem sum_two_counts {ι : Type*} (l : List ι) (f g : ι → ℕ) (base : ℕ)
    (h : ∀ x ∈ l, f x + g x = base) :
    (l.map f).sum + (l.map g).sum = l.length * base := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := h x List.mem_cons_self
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

end LiftConstruction

section ExtremalWords

open List

private theorem exact_word_from_cycles {k : ℕ} (hk : 0 < k) {a b : Fin (k + 2)} (hab : a ≠ b)
    (j : ℕ) (hj : j ≤ (k - 1).factorial) :
    ∃ w : List (Fin (k + 2)), IsSuperpermutation w ∧
      w.count a = (k + 1).factorial + k * j ∧
      w.count b = (k + 1).factorial + k.factorial - k * j ∧
      w.length ≤ (k + 2).factorial + (k + 1).factorial + shortestSuperpermutationLength k := by
  classical
  let l := ordinaryAlphabet a b
  let keys := permutationSet l
  have hln : l.length = k := ordinaryAlphabet_length hab
  have hdn : l.Nodup := ((nodup_finRange _).erase _).erase _
  have hkc : keys.card = k.factorial := (permutationSet_card hdn).trans (congrArg Nat.factorial hln)
  have hlen (r : List (Fin (k + 2))) (hr : r ∈ keys) : r.length = k :=
    (mem_permutationSet.mp hr).length_eq.trans hln
  have hno (r : List (Fin (k + 2))) (hr : r ∈ keys) (x : Fin (k + 2))
      (hx : x = a ∨ x = b) : x ∉ r := by
    intro hm
    have hh := mem_ordinaryAlphabet.mp ((mem_permutationSet.mp hr).mem_iff.mp hm)
    exact hx.elim hh.2 hh.1
  obtain ⟨z, hz⟩ : ∃ z, z ∈ l := by
    cases h : l with
    | nil => simp only [h, List.length_nil] at hln; omega
    | cons z zs => exact ⟨z, by simp [h]⟩
  obtain ⟨chosen, hsub, hchosen⟩ := Finset.exists_subset_card_eq
    (s := cycleAnchors l z) (n := j) (by rwa [cycleAnchors_card hdn hz, hln])
  let flip (r : List (Fin (k + 2))) : Prop := r ∈ cycleUnion chosen
  let block (r : List (Fin (k + 2))) :=
    if flip r then cluster b a r [] else cluster a b r []
  have hstable {r u} (hrot : r ~r u) : flip r ↔ flip u := by
    change _ ∈ cycleUnion chosen ↔ _ ∈ cycleUnion chosen
    rw [mem_cycleUnion, mem_cycleUnion]
    constructor
    · rintro ⟨v, hv, hrv⟩
      exact ⟨v, hv, hrot.symm.trans hrv⟩
    · rintro ⟨v, hv, huv⟩
      exact ⟨v, hv, hrot.trans huv⟩
  have hflip_sub : cycleUnion chosen ⊆ keys := by
    intro r hr
    obtain ⟨u, hu, hru⟩ := mem_cycleUnion.mp hr
    exact mem_permutationSet.mpr (hru.perm.trans
      (mem_permutationSet.mp (Finset.mem_filter.mp (hsub hu)).1))
  have hflip_card : (cycleUnion chosen).card = k * j := by
    rw [cycleUnion_card hdn hz hsub, hchosen, hln, Nat.mul_comm]
  obtain ⟨v, hv, hvl⟩ := shortestCover_spec l
  have hread (r : List (Fin (k + 2))) (hr : r ∈ keys) : ∃ s, ReadsAt v s r :=
    infix_reads (hv r (mem_permutationSet.mp hr))
  let st (r : List (Fin (k + 2))) : ℕ := if h : r ∈ keys then (hread r h).choose else 0
  have hst (r) (hr : r ∈ keys) : ReadsAt v (st r) r := by
    simp only [st, dif_pos hr]
    exact (hread r hr).choose_spec
  have hinj : Set.InjOn st (keys : Set (List (Fin (k + 2)))) := by
    intro r hr u hu he
    have ht := hst u hu
    rw [← he] at ht
    exact reads_unique (hst r hr) ht ((hlen r hr).trans (hlen u hu).symm)
  obtain ⟨ls, hnd, hmem, hls, horder⟩ := order_by_position hinj
  have hls' := hls.trans hkc
  cases ls with
  | nil =>
    have hf := Nat.factorial_pos k
    simp only [List.length_nil] at hls'
    omega
  | cons head tail =>
    let d (r u : List (Fin (k + 2))) := st u - st r + Tight.overhead k
    have hblen (r) (hr : r ∈ keys) : (block r).length = k + Tight.overhead k := by
      have h := hlen r hr
      unfold block
      split
      · exact cluster_length b a r h
      · exact cluster_length a b r h
    have hpre (r) : r <+: block r := by
      unfold block
      split
      · exact cluster_prefix b a r
      · exact cluster_prefix a b r
    have hsuf (r) : r <:+ block r := by
      unfold block
      split
      · exact cluster_suffix b a r
      · exact cluster_suffix a b r
    have drop_block (r u) (hr : r ∈ keys) :
        (block r).drop (d r u) = r.drop (st u - st r) := by
      obtain ⟨extra, he⟩ := hsuf r
      have hh := congrArg List.length he
      simp only [length_append, hblen r hr, hlen r hr] at hh
      have hd : extra.length = Tight.overhead k := by omega
      simp only [← he, d, ← hd, Nat.add_comm (st u - st r), List.drop_append]
    have overlap (r u) (hr : r ∈ keys) (hu : u ∈ keys) (hru : st r < st u) :
        (block r).drop (d r u) <+: block u := by
      rw [drop_block r u hr]
      exact (reads_overlap (hst r hr) (hst u hu) hru.le
        (by rw [hlen r hr, hlen u hu])).trans (hpre u)
    have hm (x) (hx : x ∈ head :: tail) : x ∈ keys := (hmem x).mp hx
    obtain ⟨w, _, hcontains, hwlen, hwcount⟩ := pack_words block st d (k + Tight.overhead k)
      (fun x => x = a ∨ x = b) head tail horder
      (fun r hr => hblen r (hm r hr)) (fun r hr u hu => overlap r u (hm r hr) (hm u hu))
      (fun r hr u _ _ x hx => by
        rw [drop_block r u (hm r hr)]
        apply List.count_eq_zero_of_not_mem
        exact fun hh => hno r (hm r hr) x hx (List.mem_of_mem_drop hh))
    have hsuper : IsSuperpermutation w := by
      intro p
      obtain ⟨r, hr, h⟩ := key_coverage hab flip hstable p
      exact ofFn_infix_occurs (h.trans (hcontains r ((hmem r).mpr (mem_permutationSet.mpr hr))))
    have block_counts (r) (hr : r ∈ keys) :
        (block r).count a = (k + 1) + (if flip r then 1 else 0) ∧
          (block r).count a + (block r).count b = 2 * (k + 1) + 1 := by
      have ha := hno r hr a (.inl rfl)
      have hb := hno r hr b (.inr rfl)
      have hl := hlen r hr
      by_cases hf : flip r
      · have hcounts := cluster_counts hab.symm r hb ha
        simp only [block, if_pos hf, hl] at hcounts ⊢
        omega
      · have hcounts := cluster_counts hab r ha hb
        simp only [block, if_neg hf, hl] at hcounts ⊢
        omega
    have hselected_count :
        ((head :: tail).filter (fun r => decide (flip r))).length = k * j := by
      have hset : ((head :: tail).filter (fun r => decide (flip r))).toFinset = cycleUnion chosen := by
        ext r
        rw [List.mem_toFinset, List.mem_filter, hmem]
        simp only [decide_eq_true_eq, flip]
        exact ⟨And.right, fun hr => ⟨hflip_sub hr, hr⟩⟩
      rw [← List.toFinset_card_of_nodup (hnd.filter _), hset, hflip_card]
    have ha := hwcount a (.inl rfl)
    have hb := hwcount b (.inr rfl)
    have hfreq_a : w.count a = (k + 1).factorial + k * j := by
      rw [ha]
      have he : (head :: tail).map (fun x => (block x).count a) =
          (head :: tail).map (fun x => (k+1) + if flip x then 1 else 0) := by
        exact List.map_congr_left (fun r hr => (block_counts r (hm r hr)).1)
      rw [he, sum_choice_counts, hselected_count, hls', Nat.mul_comm k.factorial, ← Nat.factorial_succ]
    have htotal : w.count a + w.count b = 2 * (k + 1).factorial + k.factorial := by
      rw [ha, hb, sum_two_counts _ _ _ _ (fun r hr => (block_counts r (hm r hr)).2),
        hls', Nat.mul_add, Nat.mul_one, Nat.mul_left_comm k.factorial 2,
        Nat.mul_comm k.factorial (k+1), ← Nat.factorial_succ]
    have hfreq_b : w.count b = (k + 1).factorial + k.factorial - k*j := by omega
    refine ⟨w, hsuper, hfreq_a, hfreq_b, ?_⟩
    let cap := v.length - k
    have height (r) (hr : r ∈ head :: tail) : st r ≤ cap := by
      have hh := reads_bound (hst r (hm r hr)) (by rw [hlen r (hm r hr)]; exact hk)
      rw [hlen r (hm r hr)] at hh
      unfold cap
      omega
    have hc := pathCost_bound st d cap (Tight.overhead k) 0 head tail horder height
      (fun r _ u _ _ => by simp [d])
    have hcap : k ≤ v.length := by
      have hh := reads_bound (hst head (hm head List.mem_cons_self)) (by
        rw [hlen head (hm head List.mem_cons_self)]; exact hk)
      rw [hlen head (hm head List.mem_cons_self)] at hh
      omega
    have hbudget : k.factorial * Tight.overhead k =
        tail.length * Tight.overhead k + Tight.overhead k := by
      rw [← hls', List.length_cons, Nat.add_mul, Nat.one_mul]
    have hcoverLength : v.length = shortestSuperpermutationLength k :=
      hvl.trans (ordinary_min_length hk hab)
    rw [← Tight.overhead_total, hbudget, ← hcoverLength]
    simp only [Nat.mul_zero, Nat.add_zero, cap] at hc
    omega

/-- The complete two-letter frequency theorem for `n = k + 2 ≥ 4`.

* The smallest frequency sum is `2 * (k + 1)! + k!`.
* At that sum every ordered pair is parametrized by `0 ≤ j ≤ (k - 1)!`.
* For every allowed parameter the shortest length is
  `(k + 2)! + (k + 1)! + S(k)`. -/
theorem pair_frequency_exact {k : ℕ} (hk : 2 ≤ k) {a b : Fin (k + 2)} (hab : a ≠ b) :
    IsLeast {c : ℕ | ∃ w : List (Fin (k + 2)), IsSuperpermutation w ∧
      w.count a + w.count b = c} (2 * (k + 1).factorial + k.factorial) ∧
    (∀ w : List (Fin (k + 2)), IsSuperpermutation w →
      w.count a + w.count b = 2 * (k + 1).factorial + k.factorial →
      ∃ j ≤ (k - 1).factorial,
        w.count a = (k + 1).factorial + k * j ∧
        w.count b = (k + 1).factorial + k.factorial - k * j) ∧
    ∀ j ≤ (k - 1).factorial,
      IsLeast {len : ℕ | ∃ w : List (Fin (k + 2)), IsSuperpermutation w ∧
        w.count a = (k + 1).factorial + k * j ∧
        w.count b = (k + 1).factorial + k.factorial - k * j ∧ w.length = len}
        ((k + 2).factorial + (k + 1).factorial + shortestSuperpermutationLength k) := by
  refine ⟨pair_frequency_minimum hab, ?_, ?_⟩
  · exact fun _ hw h => pair_frequency_profile_necessary hk hw hab h
  · intro j hj
    have hsum : k * j ≤ k.factorial := by
      obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k-1, by omega⟩
      rw [Nat.factorial_succ]
      exact Nat.mul_le_mul_left _ (by simpa using hj)
    refine ⟨?_, ?_⟩
    · obtain ⟨w, hw, ha, hb, hlen⟩ := exact_word_from_cycles (by omega) hab j hj
      have hl := pair_frequency_length_lower_bound hk hw hab (by omega)
      exact ⟨w, hw, ha, hb, le_antisymm hlen hl⟩
    · rintro len ⟨w, hw, ha, hb, rfl⟩
      exact pair_frequency_length_lower_bound hk hw hab (by omega)

end ExtremalWords

section SevenWitnesses

/-- The set of literal length-`n` windows, including short suffixes which cannot
match any permutation when `n > 0`. -/
private def windows {n : ℕ} (w : List (Fin n)) : List (List (Fin n)) :=
  (List.range w.length).map fun i => (w.drop i).take n

private def verifiesCoverage {n : ℕ} (w : List (Fin n)) : Bool :=
  let table := Std.HashSet.ofList (windows w)
  (List.finRange n).permutations.all table.contains

private theorem verifiesCoverage_sound {n : ℕ} {w : List (Fin n)}
    (h : verifiesCoverage w = true) : IsSuperpermutation w := by
  intro p
  have hp : List.ofFn p ∈ (List.finRange n).permutations := by
    rw [List.mem_permutations, List.ofFn_eq_map]
    exact p.map_finRange_perm
  have hw := List.all_eq_true.mp h _ hp
  rw [Std.HashSet.contains_ofList, List.contains_iff_mem] at hw
  obtain ⟨s, _, hwindow⟩ := List.mem_map.mp hw
  refine ⟨s, fun i => ?_⟩
  have hi : ((w.drop s).take n)[i.val]? = (List.ofFn p)[i.val]? :=
    congrArg (fun l : List (Fin n) => l[i.val]?) hwindow
  simpa [List.getElem?_take_of_lt i.isLt, List.getElem?_drop, List.getElem?_ofFn, i.isLt] using hi

private def join [BEq α] (limit : ℕ) (left right : List α) : List α :=
  let maxOverlap := min limit (min left.length right.length)
  let overlap := ((List.range (maxOverlap + 1)).reverse.find?
    fun size => left.drop (left.length - size) == right.take size).getD 0
  left ++ right.drop overlap

private def rotations (word : List α) : List (List α) :=
  (List.range word.length).map fun i => word.drop i ++ word.take i

private def ordinaryPermutations : List (List (Fin 7)) :=
  let donor : List (Fin 7) :=
    (include_str "ordinary-five.txt").toList.filterMap fun c =>
      if '0'.toNat ≤ c.toNat ∧ c.toNat ≤ '4'.toNat
      then some (Fin.ofNat' 7 (c.toNat - '0'.toNat)) else none
  ((List.range (donor.length - 4)).filterMap fun i =>
    let r := (donor.drop i).take 5
    if r.eraseDups.length == 5 then some r else none).eraseDups

private def cycleKey (r : List (Fin 7)) : List (Fin 7) :=
  ((rotations r).find? fun q => q.head? == some 0).getD []

private def sevenWitness (j : ℕ) : List (Fin 7) :=
  let flipped := (ordinaryPermutations.map cycleKey).eraseDups.take j
  ordinaryPermutations.foldl (fun w r =>
    let (x, y) : Fin 7 × Fin 7 := if flipped.contains (cycleKey r) then (6, 5) else (5, 6)
    join 5 w (cluster x y r [])) []

set_option maxRecDepth 50000 in
private theorem verifiesSevenWitnesses :
    (List.range 25).all (fun j =>
      let w := sevenWitness j
      verifiesCoverage w && w.length == 5913 &&
        w.count 5 == 720 + 5*j && w.count 6 == 840 - 5*j) = true := by
  native_decide

/-- A word of length 5913 realizes each of the 25 proposed frequency pairs. -/
theorem seven_frequency_witnesses (j : ℕ) (hj : j ≤ 24) :
    ∃ w : List (Fin 7), IsSuperpermutation w ∧ w.length = 5913 ∧
      w.count 5 = 720 + 5*j ∧ w.count 6 = 840 - 5*j := by
  refine ⟨sevenWitness j, ?_⟩
  have h := List.all_eq_true.mp verifiesSevenWitnesses j (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨verifiesCoverage_sound h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- Exactly 1560 appearances are necessary and achievable for any pair of
distinct letters in a seven-letter superpermutation. -/
theorem seven_frequency_minimum {a b : Fin 7} (hab : a ≠ b) :
    IsLeast {c : ℕ | ∃ w : List (Fin 7), IsSuperpermutation w ∧
      w.count a + w.count b = c} 1560 :=
  pair_frequency_minimum (k := 5) hab

/-- Specializing the general theorem to seven letters and the known value
`S(5) = 153` gives the shortest length for all 25 profiles. -/
theorem seven_frequency_exact_of_five (hfive : shortestSuperpermutationLength 5 = 153)
    {a b : Fin 7} (hab : a ≠ b) (j : ℕ) (hj : j ≤ 24) :
    IsLeast {len : ℕ | ∃ w : List (Fin 7), IsSuperpermutation w ∧
      w.count a = 720 + 5 * j ∧ w.count b = 840 - 5 * j ∧ w.length = len} 5913 := by
  have h := (pair_frequency_exact (k := 5) (by decide) hab).2.2 j hj
  rw [hfive] at h
  exact h

end SevenWitnesses
end Superpermutation

#print axioms Superpermutation.pair_frequency_exact
#print axioms Superpermutation.pair_frequency_minimum
#print axioms Superpermutation.pair_frequency_equality_structure
#print axioms Superpermutation.pair_frequency_equality_row
#print axioms Superpermutation.pair_frequency_equality_gap
#print axioms Superpermutation.two_step_overlap
#print axioms Superpermutation.pair_frequency_lower_bound
#print axioms Superpermutation.seven_frequency_witnesses
#print axioms Superpermutation.seven_frequency_minimum
#print axioms Superpermutation.seven_frequency_exact_of_five
