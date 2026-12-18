module
public import Counter.Spec

/-!
# Sprague-Grundy values

We construct the mex sequence, prove eventual periodicity by finding
a repeated window, then project to its zero positions. This proves
the lower bounds for the full sequence without assuming existence
of either the values or an eventual period.
-/

@[expose] public section

namespace Subtraction

/-- Search through 0,...,k in order, staying at the first gap. -/
private def seek (xs : List Nat) : Nat → Nat
  | 0 => 0
  | k+1 => if seek xs k ∈ xs then seek xs k + 1 else seek xs k

private theorem seek_spec (xs : List Nat) (k : Nat) :
    (∀ i < seek xs k, i ∈ xs) ∧ (seek xs k ∈ xs → seek xs k = k) := by
  induction k with
  | zero => simp [seek]
  | succ k ih =>
    rw [seek]
    split
    · rename_i h
      constructor
      · intro i hi
        by_cases e : i = seek xs k
        · exact e.symm ▸ h
        · exact ih.1 i (by omega)
      · intro _
        rw [ih.2 h]
    · rename_i h
      exact ⟨ih.1, fun he => False.elim (h he)⟩

private theorem gap (xs : List Nat) : seek xs xs.length ∉ xs := by
  intro h
  obtain ⟨below, hit⟩ := seek_spec xs xs.length
  have he := hit h
  have hall : List.range (xs.length + 1) ⊆ xs := by
    intro i hi
    have hi' := List.mem_range.mp hi
    by_cases e : i = seek xs xs.length
    · exact e.symm ▸ h
    · exact below i (by omega)
  have hle := List.nodup_range.length_le_of_subset hall
  rw [List.length_range] at hle
  omega

private def options (S : List Nat) (g : Nat → Nat) (x : Nat) : List Nat :=
  S.filterMap (fun s => if 0 < s ∧ s ≤ x then some (g (x-s)) else none)

private theorem mem_options {S : List Nat} {g : Nat → Nat} {x v : Nat}
    (pos : ∀ s ∈ S, 0 < s) :
    v ∈ options S g x ↔ ∃ s ∈ S, s ≤ x ∧ g (x-s) = v := by
  rw [options, List.mem_filterMap]
  constructor
  · rintro ⟨s, hs, hg⟩
    refine ⟨s, hs, ?_⟩
    simpa [pos s hs] using hg
  · rintro ⟨s, hs, hx, hv⟩
    exact ⟨s, hs, by simp [pos s hs, hx, hv]⟩

private def value (S : List Nat) (x : Nat) : Nat :=
  let vs := S.filterMap fun s =>
    if _h : 0 < s ∧ s ≤ x then some (value S (x-s)) else none
  seek vs vs.length
termination_by x
decreasing_by omega

private theorem value_eq (S : List Nat) (x : Nat) :
    value S x = seek (options S (value S) x) (options S (value S) x).length := by
  rw [value]
  simp only [options, dite_eq_ite]

theorem grundy_exists {S : List Nat} (pos : ∀ s ∈ S, 0 < s) :
    ∃ g, IsGrundy S g := by
  refine ⟨value S, ?_⟩
  intro x
  constructor
  · intro s hs hx he
    have hm : value S x ∈ options S (value S) x :=
      (mem_options pos).mpr ⟨s, hs, hx, he⟩
    rw [value_eq S x] at hm
    exact gap _ hm
  · intro v hv
    apply (mem_options pos).mp
    rw [value_eq S x] at hv
    exact (seek_spec _ _).1 _ hv

private theorem small_value {S : List Nat} {g : Nat → Nat}
    (pos : ∀ s ∈ S, 0 < s) (h : IsGrundy S g) (x : Nat) : g x < S.length+1 := by
  have hs : List.range (g x) ⊆ options S g x := by
    intro i hi
    exact (mem_options pos).mpr ((h x).2 i (List.mem_range.mp hi))
  have hl := List.nodup_range.length_le_of_subset hs
  rw [List.length_range] at hl
  have he : (options S g x).length ≤ S.length := List.length_filterMap_le _ _
  omega

/-- A length-k window as an integer in base r. -/
private def pack (r : Nat) (g : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, x => r * pack r g k (x+1) + g x

private theorem pack_lt {r : Nat} {g : Nat → Nat} (hg : ∀ x, g x < r)
    (k x : Nat) : pack r g k x < r^k := by
  induction k generalizing x with
  | zero => simp [pack]
  | succ k ih =>
    have h := Nat.mul_le_mul_left r (Nat.succ_le_of_lt (ih (x+1)))
    rw [Nat.mul_succ] at h
    rw [pack, Nat.pow_succ, Nat.mul_comm (r^k)]
    have := hg x
    omega

private theorem unpack {r : Nat} {g : Nat → Nat} (hg : ∀ x, g x < r)
    {k a b : Nat} (he : pack r g k a = pack r g k b) :
    ∀ i < k, g (a+i) = g (b+i) := by
  have hr : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le _) (hg 0)
  induction k generalizing a b with
  | zero => simp
  | succ k ih =>
    rw [pack, pack] at he
    intro i hi
    cases i with
    | zero =>
      have hz := congrArg (fun v => v % r) he
      simpa only [Nat.mul_add_mod, Nat.mod_eq_of_lt (hg a), Nat.mod_eq_of_lt (hg b),
        Nat.add_zero] using hz
    | succ i =>
      have hz := congrArg (fun v => v / r) he
      have hk : pack r g k (a+1) = pack r g k (b+1) := by
        simpa only [Nat.mul_add_div hr, Nat.div_eq_of_lt (hg a),
          Nat.div_eq_of_lt (hg b), Nat.add_zero] using hz
      simpa only [Nat.add_assoc, Nat.add_comm 1 i] using ih hk i (by omega)

private theorem map_nodup_of_inj (f : Nat → Nat) (l : List Nat)
    (h : l.Nodup) (hi : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp h
    rw [List.map_cons, List.nodup_cons]
    constructor
    · intro hm
      obtain ⟨b,hb,he⟩ := List.mem_map.mp hm
      have e := hi b (by simp [hb]) a (by simp) he
      exact ha (e ▸ hb)
    · exact ih hl (fun x hx y hy => hi x (by simp [hx]) y (by simp [hy]))

private theorem pigeon {m : Nat} (f : Nat → Nat) (h : ∀ i, f i < m) :
    ∃ a b, a < b ∧ b ≤ m ∧ f a = f b := by
  apply Classical.byContradiction
  intro hc
  have hinj : ∀ a ∈ List.range (m+1), ∀ b ∈ List.range (m+1), f a = f b → a = b := by
    intro a ha b hb he
    have h1 := List.mem_range.mp ha
    have h2 := List.mem_range.mp hb
    rcases Nat.lt_trichotomy a b with hlt | heq | hgt
    · exact False.elim (hc ⟨a,b,hlt,by omega,he⟩)
    · exact heq
    · exact False.elim (hc ⟨b,a,hgt,by omega,he.symm⟩)
  have sub : (List.range (m+1)).map f ⊆ List.range m := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
    exact List.mem_range.mpr (h j)
  have hz := (map_nodup_of_inj f _ List.nodup_range hinj).length_le_of_subset sub
  rw [List.length_map, List.length_range, List.length_range] at hz
  omega

/-- Two equal windows in any infinite word on r symbols. -/
theorem equal_windows {r : Nat} {g : Nat → Nat} (hg : ∀ x, g x < r) (m : Nat) :
    ∃ a b, a < b ∧ b ≤ r^m ∧ ∀ i < m, g (a+i) = g (b+i) := by
  obtain ⟨a,b,hab,hb,he⟩ := pigeon _ (pack_lt hg m)
  exact ⟨a,b,hab,hb,unpack hg he⟩

/-- Two equal windows of length c determine identical futures. -/
private theorem extend_window {S : List Nat} {g : Nat → Nat} {a b c : Nat}
    (moves : ∀ s ∈ S, 0 < s ∧ s ≤ c) (hg : IsGrundy S g)
    (init : ∀ i < c, g (a+i) = g (b+i)) (i : Nat) : g (a+i) = g (b+i) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases hi : i < c
    · exact init i hi
    have opt (s : Nat) (hs : s ∈ S) :
        s ≤ a+i ∧ s ≤ b+i ∧ g (a+i-s) = g (b+i-s) := by
      have := moves s hs
      have hsi : s ≤ i := by omega
      rw [Nat.add_sub_assoc hsi, Nat.add_sub_assoc hsi]
      exact ⟨by omega, by omega, ih _ (by omega)⟩
    rcases Nat.lt_trichotomy (g (a+i)) (g (b+i)) with h | h | h
    · obtain ⟨s,hs,_,he⟩ := (hg (b+i)).2 _ h
      obtain ⟨ha,_,eq⟩ := opt s hs
      exact False.elim ((hg (a+i)).1 s hs ha (eq.trans he))
    · exact h
    · obtain ⟨s,hs,_,he⟩ := (hg (a+i)).2 _ h
      obtain ⟨_,hb,eq⟩ := opt s hs
      exact False.elim ((hg (b+i)).1 s hs hb (eq.symm.trans he))

theorem grundy_periodic {S : List Nat} {g : Nat → Nat} {c : Nat}
    (moves : ∀ s ∈ S, 0 < s ∧ s ≤ c) (hg : IsGrundy S g) :
    ∃ b p, b+p ≤ (S.length+1)^c ∧ GrundyRepeats g b p := by
  have hsmall := small_value (fun s hs => (moves s hs).1) hg
  obtain ⟨a,b,hab,hb,he⟩ := equal_windows hsmall c
  refine ⟨a, b-a, by omega, by omega, ?_⟩
  intro x hx
  have h := extend_window moves hg he (x-a)
  rw [Nat.add_sub_of_le hx, show b+(x-a) = x+(b-a) by omega] at h
  exact h.symm

theorem project_zero {S : List Nat} {g : Nat → Nat} (h : IsGrundy S g) :
    IsOutcome S (fun x => g x = 0) := by
  intro x
  constructor
  · intro hx s hs he hh
    exact (h x).1 s hs he (hh.trans hx.symm)
  · intro hc
    by_cases hu : g x = 0
    · exact hu
    · obtain ⟨s,hs,hx,he⟩ := (h x).2 0 (by omega)
      exact False.elim (hc s hs hx he)

theorem transfer {S : List Nat} {c a p : Nat}
    (moves : ∀ s ∈ S, 0 < s ∧ s ≤ c) (h : Exact S a p) :
    GrundyBounds S c a p := by
  refine ⟨grundy_exists (fun s hs => (moves s hs).1), ?_⟩
  intro g hg
  refine ⟨grundy_periodic moves hg, ?_⟩
  intro b d hd
  have hr : Repeats (fun x => g x = 0) b d := by
    refine ⟨hd.1, ?_⟩
    intro x hx
    change g (x+d) = 0 ↔ g x = 0
    rw [hd.2 x hx]
  have hh := (h.2 _ (project_zero hg) b d).mp hr
  exact ⟨hh.1, hh.2.2⟩

end Subtraction
