module

public import MaskDefs

/-! The masks below 2^n are in bijection with the subsets of the represented vertices. -/
@[expose] public section

namespace MaskBridge
open Finset

private theorem bit_zero_iff (a i : ℕ) : a &&& 2 ^ i = 0 ↔ a.testBit i = false := by
  constructor
  · intro he
    have h := congrArg (fun t : ℕ => t.testBit i) he
    simpa [Nat.testBit_two_pow] using h
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hij : i = j
    · subst j
      simp [h]
    · simp [hij]

/-- Removing a submask cannot cause a borrow between binary digits. -/
private theorem bit_clear (s m i : ℕ) :
    (s - (s &&& m)).testBit i = true ↔ s.testBit i = true ∧ m.testBit i ≠ true := by
  induction i generalizing s m with
  | zero =>
    simp only [Nat.testBit_zero, ne_eq, decide_eq_true_eq]
    have ha : s &&& m ≤ s := Nat.and_le_left
    have hb : (s &&& m) % 2 = 1 ↔ s % 2 = 1 ∧ m % 2 = 1 := Nat.and_mod_two_eq_one
    omega
  | succ i ih =>
    have ha : s &&& m ≤ s := Nat.and_le_left
    have hb : (s &&& m) % 2 = 1 ↔ s % 2 = 1 ∧ m % 2 = 1 := Nat.and_mod_two_eq_one
    have ht : (s - (s &&& m)) / 2 = s / 2 - (s &&& m) / 2 := by omega
    simp only [Nat.testBit_succ, ht, Nat.and_div_two, ih]

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {n : ℕ}
  {g : List (ℕ × ℕ)} {U : Finset V} {d : ℕ → Finset V}

private theorem fresh_bit {x : V} (h : Rep G n g U d) (hx : x ∉ U) (s : ℕ) :
    x ∈ pushBit n x d s ↔ s.testBit n = true := by
  have hx' : x ∉ d s := fun h' => hx (h.sub s h')
  simp only [pushBit, bit_zero_iff]
  cases h : s.testBit n <;> simp [hx']

private theorem old_bit {x y : V} (hy : y ≠ x) (s : ℕ) :
    y ∈ pushBit n x d s ↔ y ∈ d s := by
  unfold pushBit
  split <;> simp [hy]

private theorem Rep.index (h : Rep G n g U d) {y : V} (hy : y ∈ U) :
    ∃ i : ℕ, ∀ s : ℕ, y ∈ d s ↔ s.testBit i = true := by
  induction h with
  | nil => simp at hy
  | @step n g U d x m h hx _ _ ih =>
    rcases mem_insert.mp hy with rfl | hmem
    · exact ⟨n, fresh_bit h hx⟩
    obtain ⟨i, hi⟩ := ih hmem
    exact ⟨i, fun s => (old_bit (show y ≠ x by rintro rfl; contradiction) s).trans (hi s)⟩

private theorem Rep.vertex (h : Rep G n g U d) {i : ℕ} (hi : i < n) :
    ∃ y ∈ U, ∀ s : ℕ, y ∈ d s ↔ s.testBit i = true := by
  induction h with
  | nil => omega
  | @step n g U d x m h hx _ _ ih =>
    by_cases he : i = n
    · subst i
      exact ⟨x, mem_insert_self _ _, fresh_bit h hx⟩
    obtain ⟨y, hy, hb⟩ := ih (by omega)
    have hyx : y ≠ x := by rintro rfl; contradiction
    exact ⟨y, mem_insert_of_mem hy, fun s => (old_bit hyx s).trans (hb s)⟩

theorem Rep.inj (h : Rep G n g U d) {a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (hab : d a = d b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · obtain ⟨y, _, hy⟩ := h.vertex hi
    exact Bool.eq_iff_iff.mpr (by rw [← hy, ← hy, hab])
  have hlo : 2 ^ n ≤ (2 : ℕ) ^ i := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.testBit_lt_two_pow (ha.trans_le hlo), Nat.testBit_lt_two_pow (hb.trans_le hlo)]

theorem Rep.diff (h : Rep G n g U d) (s m : ℕ) : d (s - (s &&& m)) = d s \ d m := by
  ext y
  by_cases hy : y ∈ U
  · obtain ⟨i, hi⟩ := h.index hy
    simp only [mem_sdiff, hi, bit_clear]
  have hno (a : ℕ) : y ∉ d a := fun h' => hy (h.sub a h')
  simp [hno]

theorem Rep.all (h : Rep G n g U d) : (range (2 ^ n)).image d = U.powerset := by
  apply eq_of_subset_of_card_le
  · intro S hS
    obtain ⟨s, _, rfl⟩ := mem_image.mp hS
    exact mem_powerset.mpr (h.sub s)
  · have hinj : Set.InjOn d ↑(range (2 ^ n)) :=
      fun _ ha _ hb hab => h.inj (mem_range.mp ha) (mem_range.mp hb) hab
    rw [card_image_of_injOn hinj, card_range, card_powerset, h.size]

end MaskBridge
