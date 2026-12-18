module
public import Counter.Game

/-!
# Enlarging a subtraction set

If a new move never connects two losing positions then it preserves
every outcome. The sparse set of possible losing offsets makes this
criterion uniform in the size of the game.
-/

@[expose] public section

namespace Subtraction

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem residue_count :
    freeResidues.Nodup ∧ freeResidues.length = 127 ∧
    0 ∉ freeResidues ∧ 2 ∈ freeResidues := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem support (u : Tile) {i : Nat} (hi : i < 256) (h : u.mask.testBit i = true) :
    i ∈ offsets := by
  have ok : (tiles.all fun t => (List.range 256).all fun r =>
      decide (t.mask.testBit r = true → r ∈ offsets)) = true := by
    decide +kernel
  simp only [List.all_eq_true, decide_eq_true_eq] at ok
  exact ok u (mem_tiles u) i (List.mem_range.mpr hi) h

theorem separated (f : Nat → Tile) {s x : Nat} (hs : s%256 ∈ freeResidues)
    (hx : s ≤ x) (h : marked f x) : ¬ marked f (x-s) := by
  intro h'
  have ha := support _ (Nat.mod_lt _ (by decide : 0 < 256)) h
  have hb := support _ (Nat.mod_lt _ (by decide : 0 < 256)) h'
  have hm := (List.mem_filter.mp hs).2
  have he := List.all_eq_true.mp hm _ hb
  have hmem : offsets.contains (((x-s)%256 + s%256)%256) = true := by
    rw [← Nat.add_mod, Nat.sub_add_cancel hx]
    exact List.contains_iff_mem.mpr ha
  rw [hmem] at he
  contradiction

theorem add_safe {S E : List Nat} {f : Nat → Tile}
    (hs : ∀ s ∈ S, 0 < s) (he : ∀ s ∈ E, s%256 ∈ freeResidues)
    (hg : IsOutcome S (marked f)) (L : Nat → Prop) :
    IsOutcome S L ↔ IsOutcome (S ++ E) L := by
  have hnew : IsOutcome (S ++ E) (marked f) := by
    intro x
    constructor
    · intro h s hmem hx
      rcases List.mem_append.mp hmem with hm | hm
      · exact (hg x).mp h s hm hx
      · exact separated f (he _ hm) hx h
    · intro h
      exact (hg x).mpr fun s hm => h s (List.mem_append.mpr (Or.inl hm))
  have hp : ∀ s ∈ S ++ E, 0 < s := by
    intro s hm
    rcases List.mem_append.mp hm with h | h
    · exact hs s h
    · by_cases hz : s = 0
      · subst s
        exact False.elim (residue_count.2.2.1 (he 0 h))
      · omega
  constructor
  · intro h
    rw [outcome_unique hs h hg]
    exact hnew
  · intro h
    rw [outcome_unique hp h hnew]
    exact hg

theorem with_extras (z : Bool) {n : Nat} (hn : 2 ≤ n) {E : List Nat}
    (he : ∀ s ∈ E, s%256 ∈ freeResidues) (L : Nat → Prop) :
    IsOutcome (longMove n :: shortMoves z) L ↔
    IsOutcome (longMove n :: (shortMoves z ++ E)) L := by
  apply add_safe (E := E) _ he (outcome z hn) L
  intro s hs
  rcases List.mem_cons.mp hs with h | h
  · rw [h]
    unfold longMove
    omega
  · exact (short_range z s h).1

theorem padding_facts (k : Nat) :
    (padding k).length = k ∧ (padding k).Nodup ∧
    ∀ s ∈ padding k, 256 < s ∧ s ≤ 256*k+2 ∧ s%256 ∈ freeResidues := by
  induction k with
  | zero => simp [padding]
  | succ k ih =>
    obtain ⟨hlen,hd,hb⟩ := ih
    rw [padding, List.length_cons, hlen, List.nodup_cons]
    refine ⟨rfl, ⟨?_,hd⟩, ?_⟩
    · intro h
      have := hb _ h
      omega
    · intro s hs
      rcases List.mem_cons.mp hs with he | he
      · rw [he]
        refine ⟨by omega, Nat.le_refl _, ?_⟩
        rw [Nat.mul_add_mod]
        exact residue_count.2.2.2
      · obtain ⟨a,b,c⟩ := hb _ he
        exact ⟨a, by omega, c⟩

theorem transport {S S' : List Nat} {a p : Nat} (h : Exact S a p)
    (he : ∀ L, IsOutcome S L ↔ IsOutcome S' L) : Exact S' a p := by
  obtain ⟨⟨L,hL⟩,hper⟩ := h
  exact ⟨⟨L,(he L).mp hL⟩, fun K hK => hper K ((he K).mpr hK)⟩

end Subtraction
