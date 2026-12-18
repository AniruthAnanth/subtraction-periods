module
public import Counter.Layout
public import Counter.Stream

/-!
# From the local certificate to ordinary subtraction

The equation for a heap of size 256t+i is proved directly, including
every boundary where a subtraction would make the heap negative.
-/

@[expose] public section

namespace Subtraction

/-- The predicted losing positions in a sequence of tiles. -/
def marked (f : Nat → Tile) (x : Nat) : Prop :=
  (f (x / 256)).mask.testBit (x % 256) = true

theorem marked_at (f : Nat → Tile) (t : Nat) {i : Nat} (hi : i < 256) :
    marked f (256*t+i) ↔ (f t).mask.testBit i = true := by
  simp [marked, Nat.mul_add_div (by decide : 0 < 256), Nat.mod_eq_of_lt hi,
    Nat.div_eq_of_lt hi]

private theorem past_bit (f : Nat → Tile) (t d : Nat) {i : Nat} (hi : i < 256) :
    (past f t d).mask.testBit i = true ↔
      d ≤ t ∧ marked f (256*(t-d)+i) := by
  rw [marked_at f _ hi]
  by_cases h : d ≤ t
  · simp [past, h]
  · simp [past, h, Tile.mask, Tile.live]

private theorem spread_bit (w k : Nat) (ss : List Nat) :
    (spread w ss).testBit k = true ↔ ∃ s ∈ ss, (w <<< s).testBit k = true := by
  induction ss with
  | nil => simp [spread]
  | cons s ss ih =>
    rw [spread, Nat.testBit_or, Bool.or_eq_true, ih]
    simp only [List.mem_cons]
    constructor
    · rintro (h | ⟨d, hd, hp⟩)
      · exact ⟨s, Or.inl rfl, h⟩
      · exact ⟨d, Or.inr hd, hp⟩
    · rintro ⟨d, hd | hd, hp⟩
      · subst d
        exact Or.inl hp
      · exact Or.inr ⟨d, hd, hp⟩

private theorem one_short (f : Nat → Tile) (t : Nat) {i s : Nat}
    (hi : i < 256) (hs : s < 256) :
    (((past f t 1).mask ||| ((f t).mask <<< 256)) <<< s).testBit (256+i) = true ↔
      s ≤ 256*t+i ∧ marked f (256*t+i-s) := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_or,
    Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
  by_cases h : s ≤ i
  · have h1 : 256 ≤ 256+i-s := by omega
    have h2 : 256+i-s-256 = i-s := by omega
    have h3 : 256*t+i-s = 256*t+(i-s) := by omega
    rw [high_zero _ h1, h2, h3, marked_at f t (show i-s < 256 by omega)]
    simp only [show 256+i ≥ s by omega, h1, show s ≤ 256*t+i by omega,
      Bool.false_eq_true, false_or, true_and]
  · have h1 : 256+i-s < 256 := by omega
    rw [past_bit f t 1 h1]
    by_cases ht : 1 ≤ t
    · have he : 256*(t-1)+(256+i-s) = 256*t+i-s := by omega
      rw [he]
      simp [ht, show 256+i ≥ s by omega, show s ≤ 256*t+i by omega,
        show ¬ 256+i-s ≥ 256 by omega]
    · simp [ht, show ¬ s ≤ 256*t+i by omega, show ¬ 256+i-s ≥ 256 by omega]

theorem short_range (z : Bool) : ∀ s ∈ shortMoves z, 0 < s ∧ s < 256 := by
  have hv : (shortMoves z).all (fun s => decide (0 < s ∧ s < 256)) = true := by
    cases z <;> decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using hv

private theorem from_short (z : Bool) (f : Nat → Tile) (t : Nat) {i : Nat} (hi : i < 256) :
    (spread ((past f t 1).mask ||| ((f t).mask <<< 256)) (shortMoves z) >>> 256).testBit i = true ↔
      ∃ s ∈ shortMoves z, s ≤ 256*t+i ∧ marked f (256*t+i-s) := by
  rw [Nat.testBit_shiftRight, spread_bit]
  constructor
  · rintro ⟨s, hs, h⟩
    exact ⟨s, hs, (one_short f t hi (short_range z s hs).2).mp h⟩
  · rintro ⟨s, hs, h⟩
    exact ⟨s, hs, (one_short f t hi (short_range z s hs).2).mpr h⟩

private theorem from_long (f : Nat → Tile) (t : Nat) {n i : Nat}
    (hn : 2 ≤ n) (hi : i < 256) :
    ((past f t n).mask >>> 122).testBit i = true ∨
    ((past f t (n-1)).mask <<< 134).testBit i = true ↔
    longMove n ≤ 256*t+i ∧ marked f (256*t+i-longMove n) := by
  rw [Nat.testBit_shiftRight, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
  unfold longMove
  by_cases h : i < 134
  · rw [past_bit f t n (show 122+i < 256 by omega)]
    by_cases hnt : n ≤ t
    · have he : 256*(t-n)+(122+i) = 256*t+i-(256*n-122) := by omega
      rw [he]
      simp [hnt, show ¬i ≥ 134 by omega, show 256*n-122 ≤ 256*t+i by omega]
    · simp [hnt, show ¬i ≥ 134 by omega, show ¬ 256*n-122 ≤ 256*t+i by omega]
  · rw [high_zero _ (show 256 ≤ 122+i by omega),
      past_bit f t (n-1) (show i-134 < 256 by omega)]
    by_cases hnt : n-1 ≤ t
    · have he : 256*(t-(n-1))+(i-134) = 256*t+i-(256*n-122) := by omega
      rw [he]
      simp [hnt, show i ≥ 134 by omega, show 256*n-122 ≤ 256*t+i by omega]
    · simp [hnt, show ¬ 256*n-122 ≤ 256*t+i by omega]

theorem incoming_iff (z : Bool) (f : Nat → Tile) (t : Nat) {n i : Nat}
    (hn : 2 ≤ n) (hi : i < 256) :
    (incoming z (past f t 1) (past f t n) (f t) (past f t (n-1))).testBit i = true ↔
    ∃ s ∈ longMove n :: shortMoves z, s ≤ 256*t+i ∧ marked f (256*t+i-s) := by
  rw [incoming, hits, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_or, Bool.or_eq_true,
    or_assoc, from_long f t hn hi, from_short z f t hi]
  simp only [List.mem_cons]
  constructor
  · rintro (⟨s, hs, hp⟩ | h)
    · exact ⟨s, Or.inr hs, hp⟩
    · exact ⟨longMove n, Or.inl rfl, h⟩
  · rintro ⟨s, hs | hs, hp⟩
    · subst s
      exact Or.inr hp
    · exact Or.inl ⟨s, hs, hp⟩

/-- There is no arbitrary initial history. Every tested predecessor
is exactly a nonnegative heap obtained by a move of this game. -/
theorem outcome (z : Bool) {n : Nat} (hn : 2 ≤ n) :
    IsOutcome (longMove n :: shortMoves z) (marked (stream z n)) := by
  intro x
  have solve (t i : Nat) (hi : i < 256) :
      marked (stream z n) (256*t+i) ↔
        ∀ s ∈ longMove n :: shortMoves z, s ≤ 256*t+i → ¬ marked (stream z n) (256*t+i-s) := by
    rw [marked_at _ t hi, partition_bit (stream_rule z hn t)
      (past (stream z n) t (n-1)) hi, incoming_iff z (stream z n) t hn hi]
    simp only [not_exists, not_and]
  have h := solve (x/256) (x%256) (Nat.mod_lt _ (by decide))
  rw [Nat.div_add_mod] at h
  exact h

theorem outcome_unique {S : List Nat} (pos : ∀ s ∈ S, 0 < s)
    {L L' : Nat → Prop} (hL : IsOutcome S L) (hL' : IsOutcome S L') : L = L' := by
  funext x
  apply propext
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rw [hL x, hL' x]
    constructor
    · intro h s hs hx h'
      exact h s hs hx ((ih (x-s) (by have := pos s hs; omega)).mpr h')
    · intro h s hs hx h'
      exact h s hs hx ((ih (x-s) (by have := pos s hs; omega)).mp h')

end Subtraction
