module
public import Counter.Game

/-!
# Taking the heap to zero or below

Zero is terminal. Each heap from one to the maximum move m can go straight
to zero. From m+1 onward, the outcome sequence is the ordinary game
shifted by m+1 heaps.
-/

@[expose] public section

namespace Subtraction

private def shifted (m : Nat) (L : Nat → Prop) (x : Nat) : Prop :=
  x = 0 ∨ (m < x ∧ L (x-(m+1)))

private theorem shift_at (m : Nat) (L : Nat → Prop) (x : Nat) :
    shifted m L (m+1+x) ↔ L x := by
  rw [shifted, Nat.add_sub_cancel_left]
  exact ⟨fun h => (h.resolve_left (by omega)).2, fun h => Or.inr ⟨by omega,h⟩⟩

private theorem shift_valid {S : List Nat} {m : Nat} {L : Nat → Prop}
    (hmax : m ∈ S) (hb : ∀ s ∈ S, 0 < s ∧ s ≤ m) (hL : IsOutcome S L) :
    IsSink S (shifted m L) := by
  refine ⟨Or.inl rfl, ?_⟩
  intro x hx
  by_cases h : x ≤ m
  · constructor
    · intro v
      rcases v with e|e
      · omega
      · have := e.1
        omega
    · intro v
      exact False.elim (v m hmax (Or.inl (by omega)))
  · rw [shifted, or_iff_right (by omega : ¬ x = 0), and_iff_right (by omega : m < x),
        hL (x-(m+1))]
    constructor
    · intro H s hs he
      have := hb s hs
      obtain ⟨hs', hl⟩ := he.resolve_left (by omega)
      rw [Nat.sub_right_comm] at hl
      exact H s hs (by omega) hl
    · intro H s hs hl hg
      exact H s hs (Or.inr ⟨by omega, by rw [Nat.sub_right_comm]; exact hg⟩)

private theorem sink_unique {S : List Nat} {L K : Nat → Prop}
    (hp : ∀ s ∈ S, 0 < s) (hl : IsSink S L) (hk : IsSink S K) : L = K := by
  funext x
  apply propext
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hx : x = 0
    · subst x
      exact ⟨fun _ => hk.1, fun _ => hl.1⟩
    rw [hl.2 x (by omega), hk.2 x (by omega)]
    constructor
    · intro h s hs h'
      exact h s hs ((ih (x-s) (by have := hp s hs; omega)).mpr h')
    · intro h s hs h'
      exact h s hs ((ih (x-s) (by have := hp s hs; omega)).mp h')

theorem sink_period {S : List Nat} {m p : Nat} (hmax : m ∈ S)
    (hb : ∀ s ∈ S, 0 < s ∧ s ≤ m) (hp : 0 < p) (h : Exact S 0 p) :
    (∃ K, IsSink S K) ∧ ∀ K, IsSink S K → Repeats K (m+1) p ∧
      ∀ b d, Repeats K b d → p ∣ d := by
  obtain ⟨⟨L,hL⟩,hr⟩ := h
  have hs := shift_valid hmax hb hL
  refine ⟨⟨_,hs⟩, ?_⟩
  intro K hK
  rw [sink_unique (fun s h => (hb s h).1) hK hs]
  constructor
  · refine ⟨hp, ?_⟩
    intro x hx
    have H := (hr L hL 0 p).mpr ⟨by omega,hp,Nat.dvd_refl p⟩
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hx
    rw [Nat.add_assoc, shift_at, shift_at]
    exact H.2 t (Nat.zero_le _)
  · intro b d hd
    apply ((hr L hL b d).mp _).2.2
    refine ⟨hd.1, ?_⟩
    intro x hx
    have tmp := hd.2 (m+1+x) (by omega)
    rw [Nat.add_assoc, shift_at, shift_at] at tmp
    exact tmp

end Subtraction
