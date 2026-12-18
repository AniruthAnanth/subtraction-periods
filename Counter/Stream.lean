module
public import Counter.Transition

/-!
# Reading the tiles in time order

The two sources for time `t` are the preceding tile and the tile `n`
steps back. Both are blank if the corresponding time would be negative.
-/

@[expose] public section

namespace Subtraction

def stream (stop : Bool) (n t : Nat) : Tile := cell stop n (t / n) (t % n)

def past (f : Nat → Tile) (t d : Nat) : Tile :=
  if d ≤ t then f (t-d) else .blank

theorem stream_at (stop : Bool) {n j : Nat} (hj : j < n) (q : Nat) :
    stream stop n (n*q+j) = cell stop n q j := by
  have hn : 0 < n := by omega
  simp [stream, Nat.mul_add_div hn, Nat.mod_eq_of_lt hj,
    Nat.div_eq_of_lt hj]

private theorem one_back (stop : Bool) {n j : Nat} (hj : j < n) (q : Nat) :
    past (stream stop n) (n*q+j) 1 = left stop n q j := by
  have hn : 0 < n := by omega
  cases j with
  | zero =>
    cases q with
    | zero => simp [past, left]
    | succ q =>
      have hs : n*(q+1) = n*q+n := Nat.mul_succ n q
      have h : 1 ≤ n*(q+1) := by omega
      have he : n*(q+1)-1 = n*q+(n-1) := by omega
      simp [past, h, he, stream_at stop (show n-1 < n by omega), left]
  | succ j =>
    have hj' : j < n := by omega
    simp [past, left, stream_at stop hj', Nat.add_sub_assoc (Nat.succ_pos j)]

private theorem word_back (stop : Bool) {n j : Nat} (hj : j < n) (q : Nat) :
    past (stream stop n) (n*q+j) n = above stop n q j := by
  cases q with
  | zero => simp [past, above, Nat.not_le_of_lt hj]
  | succ q =>
    have hs : n*(q+1) = n*q+n := Nat.mul_succ n q
    have h : n ≤ n*(q+1)+j := by omega
    have he : n*(q+1)+j-n = n*q+j := by omega
    simp only [past, h, ↓reduceIte, he, stream_at stop hj, above, Nat.succ_ne_zero,
      Nat.add_sub_cancel]

theorem stream_rule (stop : Bool) {n : Nat} (hn : 2 ≤ n) (t : Nat) :
    Tile.follows stop (past (stream stop n) t 1) (past (stream stop n) t n)
      (stream stop n t) := by
  have hj := Nat.mod_lt t (show 0 < n by omega)
  have h := local_rule (q := t/n) stop hn hj
  rw [← one_back stop hj, ← word_back stop hj, ← stream_at stop hj,
    Nat.div_add_mod] at h
  exact h

theorem stream_period {n : Nat} (hn : 2 ≤ n) (t : Nat) :
    stream false n (t + n*2^n) = stream false n t := by
  have hn' : 0 < n := by omega
  simp only [stream, Nat.add_mul_div_left _ _ hn', Nat.add_mul_mod_self_left,
    cell_running (stop := false) (Or.inl rfl), run_period (Nat.mod_lt t hn')]

/-- One reset per complete turn of the binary counter. -/
theorem stream_reset {n : Nat} (hn : 2 ≤ n) (t : Nat) :
    (stream false n t).reset = true ↔ n*2^n ∣ t := by
  have hn' : 0 < n := by omega
  simp only [stream, cell_running (stop := false) (Or.inl rfl)]
  by_cases h : t % n = 0
  · have hh : n*(t/n) = t := by simpa [h] using Nat.div_add_mod t n
    have hdiv : n * 2^n ∣ t ↔ 2^n ∣ t/n := by
      simpa only [hh] using (Nat.mul_dvd_mul_iff_left (b := 2^n) (c := t/n) hn')
    rw [hdiv]
    by_cases hq : 2^n ∣ t/n <;> simp [run, h, hq, Tile.reset]
  · have h' : ¬n*2^n ∣ t := fun hc =>
      h (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_mul_right _ _) hc))
    simp [run, h, h', Tile.reset]

/-- The limiting word in stop mode has just one set bit. -/
def tailTile (n t : Nat) : Tile := .body (decide (t%n = 0)) false

theorem stream_halt {n : Nat} (hn : 2 ≤ n) :
    stream true n (n*2^n) = .halt := by
  simpa using (stream_at true (show 0 < n by omega) (2^n)).trans (cell_end n)

theorem stream_tail {n t : Nat} (hn : 2 ≤ n) (ht : n*2^n < t) :
    stream true n t = tailTile n t := by
  have hn' : 0 < n := by omega
  have hle : 2^n ≤ t / n := (Nat.le_div_iff_mul_le hn').mpr
    (by rw [Nat.mul_comm]; omega)
  unfold stream tailTile
  by_cases he : t/n = 2^n
  · have hrem : t%n ≠ 0 := by
      have ha := Nat.div_add_mod t n
      rw [he] at ha
      omega
    simp [cell, he, hrem]
  · exact cell_late (show 2^n < t/n by omega) _

end Subtraction
