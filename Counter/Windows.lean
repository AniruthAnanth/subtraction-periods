module
public import Counter.Grundy

/-!
# How long can different games agree?

Prefix m zeros to the loss indicators. A repeated m-bit window
within this extended string can be reused for any other game with
the same initial outcomes and moves bounded by m.
-/

@[expose] public section

namespace Subtraction

def padded (m : Nat) (L : Nat → Prop) (x : Nat) : Prop := m ≤ x ∧ L (x-m)

private theorem padded_rule {m : Nat} {S : List Nat} {L : Nat → Prop}
    (hm : ∀ s ∈ S, 0 < s ∧ s ≤ m) (hL : IsOutcome S L)
    {x : Nat} (hx : m ≤ x) :
    padded m L x ↔ ∀ s ∈ S, ¬ padded m L (x-s) := by
  rw [padded, and_iff_right hx, hL]
  constructor
  · rintro h s hs ⟨hle, hl⟩
    have := hm s hs
    rw [Nat.sub_right_comm] at hl
    exact h s hs (by omega) hl
  · intro h s hs hle hl
    apply h s hs
    exact ⟨by omega, by rw [Nat.sub_right_comm]; exact hl⟩

private theorem padded_extend {m a b : Nat} {S : List Nat} {L : Nat → Prop}
    (hm : ∀ s ∈ S, 0 < s ∧ s ≤ m) (hL : IsOutcome S L)
    (hw : ∀ i < m, padded m L (a+i) ↔ padded m L (b+i)) (i : Nat) :
    padded m L (a+i) ↔ padded m L (b+i) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : i < m
    · exact hw i h
    rw [padded_rule hm hL (show m ≤ a+i by omega),
        padded_rule hm hL (show m ≤ b+i by omega)]
    have he (s : Nat) (hs : s ∈ S) : padded m L (a+i-s) ↔ padded m L (b+i-s) := by
      have := hm s hs
      rw [Nat.add_sub_assoc (by omega : s ≤ i), Nat.add_sub_assoc (by omega : s ≤ i)]
      exact ih (i-s) (by omega)
    exact ⟨fun ha s hs hb => ha s hs ((he s hs).mpr hb),
      fun hb s hs ha => hb s hs ((he s hs).mp ha)⟩

theorem window_repeat {m a b : Nat} {S : List Nat} {L : Nat → Prop}
    (hm : ∀ s ∈ S, 0 < s ∧ s ≤ m) (hL : IsOutcome S L)
    (hab : a < b) (hw : ∀ i < m, padded m L (a+i) ↔ padded m L (b+i)) :
    Repeats L a (b-a) := by
  refine ⟨by omega, ?_⟩
  intro x hx
  have h := padded_extend hm hL hw (m+x-a)
  unfold padded at h
  rw [and_iff_right (by omega), and_iff_right (by omega),
    show a+(m+x-a)-m = x by omega, show b+(m+x-a)-m = x+(b-a) by omega] at h
  exact h.symm

theorem binary_windows (m : Nat) (L : Nat → Prop) :
    ∃ a b, a < b ∧ b ≤ 2^m ∧ ∀ i < m, padded m L (a+i) ↔ padded m L (b+i) := by
  classical
  let g := fun x => if padded m L x then 1 else 0
  have hg (x : Nat) : g x < 2 := by unfold g; split <;> decide
  obtain ⟨a,b,hab,hb,he⟩ := equal_windows hg m
  refine ⟨a,b,hab,hb,?_⟩
  intro i hi
  have h := he i hi
  by_cases ha : padded m L (a+i) <;> by_cases hb' : padded m L (b+i) <;>
    simp [g, ha, hb'] at h ⊢

theorem prefix_eq {m a b : Nat} {T : List Nat} {L K : Nat → Prop}
    (hab : a < b) (hb : b ≤ 2^m)
    (hw : ∀ i < m, padded m L (a+i) ↔ padded m L (b+i))
    (hr : Repeats L a (b-a))
    (ht : ∀ s ∈ T, 0 < s ∧ s ≤ m) (hK : IsOutcome T K)
    (hp : ∀ x < 2^m, L x ↔ K x) : L = K := by
  have shared (x : Nat) (hx : x < b+m) : padded m L x ↔ padded m K x := by
    by_cases h : m ≤ x
    · simp only [padded, and_iff_right h, hp (x-m) (by omega)]
    · simp [padded, h]
  have hs : Repeats K a (b-a) := by
    apply window_repeat ht hK hab
    intro i hi
    rw [← shared (a+i) (by omega), ← shared (b+i) (by omega)]
    exact hw i hi
  funext x
  apply propext
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : x < b
    · exact hp x (by omega)
    have hl : a ≤ x-(b-a) := by omega
    have eq : x-(b-a)+(b-a) = x := by omega
    have r := hr.2 _ hl
    have s := hs.2 _ hl
    rw [eq] at r s
    exact r.trans ((ih _ (by omega)).trans s.symm)

end Subtraction
