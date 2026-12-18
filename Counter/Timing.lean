module
public import Counter.Game

/-!
# Exact periods and onset of periodicity

A period of a tail of a purely periodic sequence is already a period
from zero. For a sequence agreeing eventually with such a reference,
its last disagreement determines the exact onset.
-/

@[expose] public section

namespace Subtraction

def Global (L : Nat → Prop) (p : Nat) : Prop := ∀ x, L (x+p) ↔ L x

def PrimitivePeriod (L : Nat → Prop) (p : Nat) : Prop :=
  0 < p ∧ Global L p ∧ ∀ d, Global L d → p ∣ d

theorem Global.multiple {L : Nat → Prop} {p : Nat} (hp : Global L p)
    {d : Nat} (h : p ∣ d) : Global L d := by
  obtain ⟨k, rfl⟩ := h
  intro x
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, hp]
    exact ih

theorem PrimitivePeriod.iff_repeats {L : Nat → Prop} {p : Nat} (hp : PrimitivePeriod L p)
    (b d : Nat) : Repeats L b d ↔ 0 < d ∧ p ∣ d := by
  obtain ⟨hpos,hg,hm⟩ := hp
  constructor
  · rintro ⟨hd,hs⟩
    refine ⟨hd, hm d ?_⟩
    intro x
    have hbig : b ≤ x + p*b := Nat.le_trans (Nat.le_mul_of_pos_left b hpos)
      (Nat.le_add_left _ _)
    have lift := hg.multiple (Nat.dvd_mul_right p b)
    have hx := hs (x+p*b) hbig
    rw [Nat.add_right_comm x (p*b) d, lift (x+d), lift x] at hx
    exact hx
  · rintro ⟨hd,hdiv⟩
    exact ⟨hd, fun x _ => hg.multiple hdiv x⟩

theorem last_difference {L U : Nat → Prop} {p a : Nat} (hu : PrimitivePeriod U p)
    (tail : ∀ x, a+1 ≤ x → (L x ↔ U x))
    (last : ¬(L a ↔ U a)) (b d : Nat) :
    Repeats L b d ↔ a+1 ≤ b ∧ 0 < d ∧ p ∣ d := by
  constructor
  · rintro ⟨hd,hr⟩
    have hu' : Repeats U (b+a+1) d := by
      refine ⟨hd, ?_⟩
      intro x hx
      rw [← tail (x+d) (by omega), ← tail x (by omega)]
      exact hr x (by omega)
    have hdiv := ((hu.iff_repeats _ _).mp hu').2
    refine ⟨?_, hd, hdiv⟩
    by_cases h : b ≤ a
    · have eq : L a ↔ U a :=
        (hr a h).symm.trans ((tail (a+d) (by omega)).trans (hu.2.1.multiple hdiv a))
      exact False.elim (last eq)
    · omega
  · rintro ⟨hb,hd,hdiv⟩
    refine ⟨hd, ?_⟩
    intro x hx
    rw [tail (x+d) (by omega), tail x (by omega)]
    exact hu.2.1.multiple hdiv x

/-- Within a live tile, consecutive losses occur only at offsets 0 and 1. -/
private theorem pair_mask (u : Tile) :
    u.mask &&& (u.mask >>> 1) = mark u.live 0 := by
  have h : (tiles.all fun a =>
    decide (a.mask &&& (a.mask >>> 1) = mark a.live 0)) = true := by decide +kernel
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  exact h u (mem_tiles u)

private theorem last_clear (u : Tile) : u.mask.testBit 255 = false := by
  have h : (tiles.all fun a => !a.mask.testBit 255) = true := by decide +kernel
  simp only [List.all_eq_true, Bool.not_eq_true'] at h
  exact h u (mem_tiles u)

private theorem pair_iff (u : Tile) (i : Nat) :
    u.mask.testBit i = true ∧ u.mask.testBit (i+1) = true ↔ u.live = true ∧ i = 0 := by
  have h := congrArg (fun x : Nat => x.testBit i) (pair_mask u)
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.add_comm 1 i] at h
  rw [← Bool.and_eq_true, h]
  cases u.live
  · change (0 : Nat).testBit i = true ↔ false = true ∧ i = 0
    simp
  · change (2^0 : Nat).testBit i = true ↔ true = true ∧ i = 0
    rw [Nat.testBit_two_pow, decide_eq_true_eq]
    exact ⟨fun e => ⟨rfl, e.symm⟩, fun h => h.2.symm⟩

private theorem aligned {f : Nat → Tile} (h0 : (f 0).live = true)
    {d : Nat} (hd : Global (marked f) d) : 256 ∣ d := by
  have hh := (pair_iff (f 0) 0).mpr ⟨h0,rfl⟩
  have h₀ : marked f 0 := (marked_at f 0 (by decide : 0 < 256)).mpr hh.1
  have h₁ : marked f 1 := (marked_at f 0 (by decide : 1 < 256)).mpr hh.2
  have u : marked f d := by simpa using (hd 0).mpr h₀
  have v : marked f (d+1) := by simpa [Nat.add_comm] using (hd 1).mpr h₁
  unfold marked at u
  have hi : d % 256 < 255 := by
    have hi' := Nat.mod_lt d (by decide : 0 < 256)
    by_cases e : d%256 = 255
    · rw [e, last_clear] at u
      contradiction
    · omega
  have vi : (f (d/256)).mask.testBit (d%256+1) = true := by
    apply (marked_at _ _ (show d%256+1 < 256 by omega)).mp
    rw [← Nat.add_assoc, Nat.div_add_mod]
    exact v
  exact Nat.dvd_of_mod_eq_zero ((pair_iff _ _).mp ⟨u,vi⟩).2

/-- A uniquely occurring marker in every k tiles certifies minimality.
The consecutive pair excludes all nonaligned candidate periods. -/
theorem tiled_period {f : Nat → Tile} {k r : Nat}
    (hk : 0 < k) (hr : r < 256) (h0 : (f 0).live = true)
    (hf : ∀ t, f (t+k) = f t)
    (tag : ∀ t, (f t).mask.testBit r = true ↔ k ∣ t) :
    PrimitivePeriod (marked f) (256*k) := by
  refine ⟨by omega, ?_, ?_⟩
  · intro x
    simp only [marked, Nat.add_mul_div_left _ _ (by decide : 0 < 256),
      Nat.add_mul_mod_self_left, hf]
  · intro d hd
    obtain ⟨t, rfl⟩ := aligned h0 hd
    have at0 : marked f (256*0+r) :=
      (marked_at f 0 hr).mpr ((tag 0).mpr (Nat.dvd_zero k))
    have atT := (hd (256*0+r)).mpr at0
    have ha : 256*0+r+256*t = 256*t+r := by omega
    rw [ha, marked_at f t hr, tag] at atT
    exact Nat.mul_dvd_mul_left 256 atT

private theorem reset_bit (u : Tile) : u.mask.testBit 24 = u.reset := by
  have h : (tiles.all fun a => decide (a.mask.testBit 24 = a.reset)) = true := by
    decide +kernel
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  exact h u (mem_tiles u)

theorem cycle_minimal {n : Nat} (hn : 2 ≤ n) :
    PrimitivePeriod (marked (stream false n)) (turn n) := by
  apply tiled_period (r := 24) (Nat.mul_pos (by omega) (Nat.two_pow_pos n)) (by decide)
  · simp [stream, cell, run, Tile.live]
  · exact stream_period hn
  · intro t
    rw [reset_bit, stream_reset hn]

theorem tail_minimal {n : Nat} (hn : 2 ≤ n) :
    PrimitivePeriod (marked (tailTile n)) (256*n) := by
  apply tiled_period (r := 177) (by omega) (by decide)
  · rfl
  · intro t
    simp [tailTile]
  · intro t
    unfold tailTile
    rw [Nat.dvd_iff_mod_eq_zero]
    by_cases h : t % n = 0
    · simp only [h, decide_true]
      decide +kernel
    · simp only [h, decide_false]
      decide +kernel

private theorem high_match {i : Nat} (hi : 178 ≤ i) :
    Tile.halt.mask.testBit i = (Tile.body true false).mask.testBit i := by
  have he : Tile.halt.mask >>> 178 = (Tile.body true false).mask >>> 178 := by
    decide +kernel
  have h := congrArg (fun x : Nat => x.testBit (i-178)) he
  simpa only [Nat.testBit_shiftRight, Nat.add_sub_of_le hi] using h

theorem settled {n : Nat} (hn : 2 ≤ n) (x : Nat) (hx : turn n + 178 ≤ x) :
    marked (stream true n) x ↔ marked (tailTile n) x := by
  unfold turn at hx
  unfold marked
  by_cases ht : n*2^n < x/256
  · rw [stream_tail hn ht]
  · have he : x/256 = n*2^n := by omega
    have hi : 178 ≤ x%256 := by omega
    rw [he, stream_halt hn, high_match hi]
    simp [tailTile]

theorem last_change {n : Nat} (hn : 2 ≤ n) :
    ¬ (marked (stream true n) (turn n + 177) ↔ marked (tailTile n) (turn n + 177)) := by
  unfold turn
  rw [marked_at _ _ (by decide : 177 < 256), marked_at _ _ (by decide : 177 < 256),
    stream_halt hn]
  have he : tailTile n (n*2^n) = .body true false := by simp [tailTile]
  rw [he]
  decide +kernel

end Subtraction
