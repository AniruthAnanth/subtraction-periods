module
public import Counter.Timing
public import Counter.Grundy
public import Counter.Padding
public import Counter.Sink
public import Counter.Windows

/-!
# Exponential periods and preperiods

The argument uses only Lean core. The theorem statements and definitions
are repeated independently in the Challenge module.
-/

public section

namespace Subtraction

private theorem fixed_ok :
    (98 :: base).Nodup ∧ ∀ s ∈ 98 :: base, 0 < s ∧ s < 256 := by
  refine ⟨by decide +kernel, ?_⟩
  exact short_range true

private theorem bound_long {n : Nat} (hn : 2 ≤ n) : 256 < longMove n := by
  unfold longMove
  omega

private theorem unique_game (z : Bool) {n : Nat} (hn : 2 ≤ n)
    {L : Nat → Prop} (h : IsOutcome (longMove n :: shortMoves z) L) :
    L = marked (stream z n) := by
  apply outcome_unique _ h (outcome z hn)
  intro s hs
  rcases List.mem_cons.mp hs with e | hs
  · rw [e]
    exact Nat.lt_trans (by decide) (bound_long hn)
  · exact (short_range z s hs).1

private theorem running_exact {n : Nat} (hn : 2 ≤ n) :
    Exact (longMove n :: base) 0 (turn n) := by
  refine ⟨⟨_, outcome false hn⟩, ?_⟩
  intro L h b p
  rw [unique_game false hn h]
  simpa only [Nat.zero_le, true_and] using (cycle_minimal hn).iff_repeats b p

private theorem stopped_exact {n : Nat} (hn : 2 ≤ n) :
    Exact (longMove n :: 98 :: base) (turn n + 178) (256*n) := by
  refine ⟨⟨_, outcome true hn⟩, ?_⟩
  intro L h b p
  rw [unique_game true hn h]
  exact last_difference (tail_minimal hn) (settled hn) (last_change hn) b p

/-- For every n ≥ 2, both move sets consist of distinct positive
integers and have largest member 256n − 122. Without move 98 the
outcomes repeat from zero with least period 256n·2^n. Adding 98 changes
the least preperiod to 256n·2^n + 178 and the least period to 256n. -/
theorem exact_timings (n : Nat) (hn : 2 ≤ n) :
    (longMove n :: 98 :: base).Nodup ∧
    (∀ s ∈ longMove n :: 98 :: base, 0 < s ∧ s ≤ longMove n) ∧
    Exact (longMove n :: base) 0 (turn n) ∧
    Exact (longMove n :: 98 :: base) (turn n + 178) (256*n) := by
  have hl := bound_long hn
  refine ⟨List.nodup_cons.mpr ⟨?_, fixed_ok.1⟩, ?_, running_exact hn, stopped_exact hn⟩
  · intro h
    have := (fixed_ok.2 _ h).2
    omega
  · intro s hs
    rcases List.mem_cons.mp hs with rfl | hr
    · omega
    · have := fixed_ok.2 s hr
      omega

/-- Flammenkamp's exponential-period conjecture, with a single varying
largest move. The same base plus one fixed move also gives exponential
preperiod. The exponent is an integer lower bound in terms of that maximum. -/
theorem exponential_growth :
    ∃ (S : List Nat) (d : Nat), (d :: S).Nodup ∧
      (∀ s ∈ d :: S, 0 < s) ∧
      ∀ bound : Nat, ∃ c p b r : Nat, bound < c ∧ (∀ s ∈ d :: S, s < c) ∧
        2^(c / 256) ≤ p ∧ 2^(c / 256) ≤ b ∧ 0 < r ∧
        Exact (c :: S) 0 p ∧ Exact (c :: d :: S) b r := by
  refine ⟨base, 98, fixed_ok.1, fun s hs => (fixed_ok.2 s hs).1, ?_⟩
  intro bound
  let n := bound + 2
  have hn : 2 ≤ n := by omega
  have hc : longMove n / 256 ≤ n := by unfold longMove; omega
  have ht : 2^(longMove n / 256) ≤ turn n := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) hc
    exact Nat.le_trans h (Nat.le_trans
      (Nat.le_mul_of_pos_left (2^n) (by omega : 0 < n))
      (Nat.le_mul_of_pos_left (n*2^n) (by decide : 0 < 256)))
  refine ⟨longMove n, turn n, turn n+178, 256*n, ?_, ?_, ht, by omega,
    by omega, running_exact hn, stopped_exact hn⟩
  · unfold longMove n
    omega
  · intro s hs
    exact Nat.lt_trans (fixed_ok.2 s hs).2 (bound_long hn)

/-- Every eventual period of the first Grundy sequence is a multiple
of 256n·2^n. The second sequence cannot start repeating before
heap 256n·2^n + 178. Both sequences exist and eventually repeat. -/
theorem grundy_bounds (n : Nat) (hn : 2 ≤ n) :
    GrundyBounds (longMove n :: base) (longMove n) 0 (turn n) ∧
    GrundyBounds (longMove n :: 98 :: base) (longMove n) (turn n + 178) (256*n) := by
  obtain ⟨_,hm,h0,h1⟩ := exact_timings n hn
  refine ⟨transfer ?_ h0, transfer hm h1⟩
  intro s hs
  apply hm
  rcases List.mem_cons.mp hs with he|he
  · exact List.mem_cons.mpr (Or.inl he)
  · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr he)))

/-- No fixed polynomial scale bounds periods even at 91 moves.
The extra fixed move gives the same obstruction for preperiods. -/
theorem beyond_polynomial (C d N : Nat) :
    ∃ n : Nat, 2 ≤ n ∧ N < longMove n ∧
      (longMove n :: base).length = 91 ∧ C * (longMove n)^d < turn n ∧
      Exact (longMove n :: base) 0 (turn n) ∧
      Exact (longMove n :: 98 :: base) (turn n + 178) (256*n) := by
  let j := N + C + 3*d + 8
  let a := 2^j
  let n := a*a
  have hj : j < a := Nat.lt_two_pow_self
  have ha : 0 < a := by omega
  have han : a ≤ n := Nat.le_mul_of_pos_left _ ha
  have hn : 2 ≤ n := by omega
  have h1 : 8 + (j+j) ≤ a*3 := by omega
  have h2 : 1 + 3*d < a := by omega
  have he : C + (8 + (j+j))*d < n := by
    calc
      _ ≤ a + a*3*d := Nat.add_le_add (by omega) (Nat.mul_le_mul_right d h1)
      _ = a * (1+3*d) := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
      _ < n := Nat.mul_lt_mul_of_pos_left h2 ha
  have hc : longMove n ≤ 2^(8+(j+j)) := by
    have hpow : 2^(8+(j+j)) = 256*n := by
      rw [Nat.pow_add, Nat.pow_add 2 j j]
    rw [hpow]
    exact Nat.sub_le _ _
  have ht : C * (longMove n)^d < turn n := by
    calc
      _ ≤ 2^C * (2^(8+(j+j)))^d :=
        Nat.mul_le_mul (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left hc d)
      _ = 2^(C + (8+(j+j))*d) := by rw [← Nat.pow_mul, ← Nat.pow_add]
      _ < 2^n := Nat.pow_lt_pow_right (by decide) he
      _ ≤ turn n := Nat.le_trans (Nat.le_mul_of_pos_left (2^n) (by omega : 0 < n))
        (Nat.le_mul_of_pos_left (n*2^n) (by decide : 0 < 256))
  refine ⟨n, hn, ?_, ?_, ht, (exact_timings n hn).2.2⟩
  · unfold longMove
    omega
  · rfl

/-- Each move from any of 127 residue classes can be added freely,
even in combination, without changing a single win or loss. -/
theorem extra_moves :
    freeResidues.Nodup ∧ freeResidues.length = 127 ∧ 0 ∉ freeResidues ∧
    ∀ n : Nat, 2 ≤ n → ∀ E : List Nat, (∀ s ∈ E, s%256 ∈ freeResidues) →
      ∀ L : Nat → Prop,
        (IsOutcome (longMove n :: base) L ↔
          IsOutcome (longMove n :: (base ++ E)) L) ∧
        (IsOutcome (longMove n :: 98 :: base) L ↔
          IsOutcome (longMove n :: 98 :: (base ++ E)) L) := by
  refine ⟨residue_count.1, residue_count.2.1, residue_count.2.2.1, ?_⟩
  intro n hn E he L
  exact ⟨with_extras false hn he L, with_extras true hn he L⟩

/-- Each fixed number of moves at least 91 admits exponential periods.
For the stopped variant the corresponding threshold here is 92. -/
theorem fixed_cardinality (k n : Nat) (hn : k+2 ≤ n) :
    let S := base ++ padding k
    (longMove n :: 98 :: S).Nodup ∧
    (∀ s ∈ longMove n :: 98 :: S, 0 < s ∧ s ≤ longMove n) ∧
    (longMove n :: S).length = 91+k ∧
    Exact (longMove n :: S) 0 (turn n) ∧
    Exact (longMove n :: 98 :: S) (turn n + 178) (256*n) := by
  have hn' : 2 ≤ n := by omega
  obtain ⟨hlen,hd,hp⟩ := padding_facts k
  have hm (s : Nat) (hs : s ∈ padding k) : s < longMove n := by
    have := hp s hs
    unfold longMove
    omega
  have he (s : Nat) (hs : s ∈ padding k) := (hp s hs).2.2
  obtain ⟨hd0,hb,h0,h1⟩ := exact_timings n hn'
  have ext := extra_moves.2.2.2 n hn' (padding k) he
  change ((longMove n :: 98 :: base) ++ padding k).Nodup ∧
    (∀ s ∈ (longMove n :: 98 :: base) ++ padding k, 0 < s ∧ s ≤ longMove n) ∧
    (longMove n :: (base ++ padding k)).length = 91+k ∧ _
  refine ⟨List.nodup_append.mpr ⟨hd0,hd,?_⟩, ?_, ?_,
    transport h0 (fun L => (ext L).1), transport h1 (fun L => (ext L).2)⟩
  · intro a ha b hb'
    rcases List.mem_cons.mp ha with eq | hy
    · have := hm b hb'
      omega
    · have := fixed_ok.2 a hy
      have := hp b hb'
      omega
  · intro s hs
    rcases List.mem_append.mp hs with hx|hx
    · exact hb s hx
    · exact ⟨Nat.lt_trans (by decide) (hp s hx).1, Nat.le_of_lt (hm s hx)⟩
  · rw [List.length_cons, List.length_append, hlen, show base.length = 90 by rfl]
    omega

private theorem first_tile (n : Nat) (hn : 2 ≤ n) :
    stream false n (n*2^n) = .wrap := by
  rw [show n*2^n = 0+n*2^n from (Nat.zero_add _).symm, stream_period hn]
  simp [stream, cell, run]

private theorem low_match {i : Nat} (hi : i < 74) :
    Tile.wrap.mask.testBit i = Tile.halt.mask.testBit i := by
  have h : Tile.wrap.mask % 2^74 = Tile.halt.mask % 2^74 := by decide +kernel
  have e := congrArg (fun x => x.testBit i) h
  simpa only [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and] using e

/-- The first difference caused by move 98 occurs exactly here. -/
theorem first_difference (n : Nat) (hn : 2 ≤ n)
    (L K : Nat → Prop) (hL : IsOutcome (longMove n :: base) L)
    (hK : IsOutcome (longMove n :: 98 :: base) K) :
    (∀ x < turn n + 74, L x ↔ K x) ∧ L (turn n + 74) ∧ ¬ K (turn n + 74) := by
  rw [unique_game false hn hL, unique_game true hn hK]
  unfold turn
  constructor
  · intro x hx
    unfold marked
    by_cases he : x/256 < n*2^n
    · have hq : (x/256)/n < 2^n := by
        apply (Nat.div_lt_iff_lt_mul (by omega : 0 < n)).mpr
        rwa [Nat.mul_comm]
      rw [stream, stream, cell_running (Or.inr hq), cell_running (Or.inr hq)]
    · have he' : x/256 = n*2^n := by omega
      rw [he', first_tile n hn, stream_halt hn, low_match (by omega : x%256 < 74)]
  · rw [marked_at _ _ (by decide : 74 < 256), marked_at _ _ (by decide : 74 < 256),
        first_tile n hn, stream_halt hn]
    decide +kernel

/-- The first 2^m outcomes determine the whole sequence for any
game with moves at most m. Some repeat has onset plus period at most 2^m. -/
theorem finite_test (m : Nat) (S : List Nat) (L : Nat → Prop)
    (hm : ∀ s ∈ S, 0 < s ∧ s ≤ m) (hL : IsOutcome S L) :
    (∃ b p, b+p ≤ 2^m ∧ Repeats L b p) ∧
    ∀ (T : List Nat) (K : Nat → Prop), (∀ s ∈ T, 0 < s ∧ s ≤ m) →
      IsOutcome T K → (∀ x < 2^m, L x ↔ K x) → L = K := by
  obtain ⟨a,b,hab,hb,hw⟩ := binary_windows m L
  have hr := window_repeat hm hL hab hw
  exact ⟨⟨a,b-a,by omega,hr⟩, fun _ _ => prefix_eq hab hb hw hr⟩

private theorem seventeen : 17 ∈ freeResidues := by decide +kernel

/-- Althöfer and Flammenkamp's question with an exact power of two.
There are arbitrarily large maxima m = 257e giving least eventual
period 2^e for both normal and sink play on the same 92 moves. -/
theorem dagstuhl (N : Nat) :
    ∃ (S : List Nat) (e : Nat), S.Nodup ∧ S.length = 92 ∧
      N < 257*e ∧ 257*e ∈ S ∧ (∀ s ∈ S, 0 < s ∧ s ≤ 257*e) ∧
      Exact S 0 (2^e) ∧ (∃ L, IsSink S L) ∧
      ∀ L, IsSink S L → Repeats L (257*e+1) (2^e) ∧
        ∀ b p, Repeats L b p → 2^e ∣ p := by
  let j := 256*N + 9
  let n := 2^j
  let e := n + (j+8)
  let m := 257*e
  have hj : 8 ≤ j := by unfold j; omega
  have hn : 2 ≤ n := by
    have hlt : j < n := Nat.lt_two_pow_self
    omega
  have hd : 256 ∣ n := Nat.pow_dvd_pow 2 hj
  have hr : m % 256 = 17 := by
    have h0 := Nat.mod_eq_zero_of_dvd hd
    unfold m e j
    omega
  have hM : N < m := by unfold m e j; omega
  have hbig : longMove n < m := by unfold m e longMove; omega
  have hp : turn n = 2^e := by
    unfold e turn
    rw [Nat.pow_add, Nat.pow_add 2 j 8]
    change 256 * (n * 2^n) = 2^n * (n * 256)
    rw [Nat.mul_comm n 256, ← Nat.mul_assoc, Nat.mul_comm (2^n) (256*n)]
  obtain ⟨hd0,hb,h0,_⟩ := exact_timings n hn
  have hmem : ∀ s ∈ longMove n :: base, 0 < s ∧ s < m := by
    intro s hs
    have hh := hb s (by simp only [List.mem_cons] at hs ⊢; exact hs.imp_right Or.inr)
    omega
  have hnd : (longMove n :: base).Nodup := by
    obtain ⟨hh,hd'⟩ := List.nodup_cons.mp hd0
    exact List.nodup_cons.mpr ⟨fun h => hh (List.mem_cons_of_mem _ h),
      (List.nodup_cons.mp hd').2⟩
  let S := (longMove n :: base) ++ [m]
  have hsafe (s : Nat) (hs : s ∈ [m]) : s%256 ∈ freeResidues := by
    rw [List.mem_singleton.mp hs, hr]
    exact seventeen
  have hex : Exact S 0 (2^e) := by
    rw [← hp]
    exact transport h0 (with_extras false hn hsafe)
  have hm : m ∈ S := List.mem_append.mpr (Or.inr (by simp))
  have hb' : ∀ s ∈ S, 0 < s ∧ s ≤ m := by
    intro s hs
    rcases List.mem_append.mp hs with h | h
    · have := hmem s h
      omega
    · rw [List.mem_singleton.mp h]
      omega
  refine ⟨S,e,List.nodup_append.mpr ⟨hnd, by simp, ?_⟩,rfl,hM,hm,hb',hex,
    sink_period hm hb' (Nat.two_pow_pos e) hex⟩
  intro a ha b hb''
  rw [List.mem_singleton.mp hb'']
  exact Nat.ne_of_lt (hmem _ ha).2

end Subtraction
