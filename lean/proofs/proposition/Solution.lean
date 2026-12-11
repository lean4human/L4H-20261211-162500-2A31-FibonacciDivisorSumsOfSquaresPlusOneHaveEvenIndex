import Target

open Finset Nat

private theorem shifted_fib_strict : StrictMono (fun i : ℕ => fib (i + 2)) :=
  strictMono_nat_of_lt_succ fun i => fib_lt_fib_succ (by omega)

private theorem shifted_fib_sum (n : ℕ) :
    (∑ i ∈ range n, fib (i + 2)) + 2 = fib (n + 3) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [sum_range_succ, show n + 1 + 3 = (n + 2) + 2 by omega, fib_add_two (n := n + 2)]
    have heq : n + 2 + 1 = n + 3 := by omega
    rw [heq]
    omega

private theorem index_at_least_two {d : ℕ} (hpos : 0 < d) (hd : ∃ i, fib i = d) :
    ∃ i : ℕ, fib (i + 2) = d := by
  obtain ⟨i, rfl⟩ := hd
  cases i with
  | zero => simp at hpos
  | succ i =>
    cases i with
    | zero => exact ⟨0, by decide⟩
    | succ i => exact ⟨i, rfl⟩

-- Any member besides one contributes at most the sum with one removed.
private theorem member_lt_sum {S : Finset ℕ} {d : ℕ} (h1 : 1 ∈ S) (hd : d ∈ S)
    (hne : d ≠ 1) : d < ∑ x ∈ S, x := by
  have hmem : d ∈ S.erase 1 := mem_erase.mpr ⟨hne, hd⟩
  have hle := single_le_sum (f := id) (fun x _ => Nat.zero_le x) hmem
  have hsum := sum_erase_add S id h1
  change d ≤ ∑ x ∈ S.erase 1, x at hle
  change (∑ x ∈ S.erase 1, x) + 1 = ∑ x ∈ S, x at hsum
  omega

private theorem odd_fib_obstruction (q : ℕ) (S : Finset ℕ)
    (h1 : 1 ∈ S) (hs : ∀ d ∈ S, 0 < d ∧ ∃ i : ℕ, fib i = d) :
    (∑ d ∈ S, d) ≠ fib (2 * q + 3) := by
  induction q generalizing S with
  | zero =>
    intro h
    have hsmall : ∑ d ∈ S, d = 2 := by rw [h]; decide
    have heq : S = {1} := by
      ext d
      simp only [mem_singleton]
      constructor
      · intro hd
        by_contra hne
        have := member_lt_sum h1 hd hne
        have := (hs d hd).1
        omega
      · rintro rfl
        exact h1
    simp [heq] at hsmall
  | succ q ih =>
    intro h
    let m := 2 * q + 4
    have hm : 2 * (q + 1) + 3 = m + 1 := by dsimp [m]; omega
    change (∑ d ∈ S, d) = fib (2 * (q + 1) + 3) at h
    rw [hm] at h
    have hlarge : 1 < fib m := by
      have h := shifted_fib_strict (show 0 < 2 * q + 2 by omega)
      change fib (0 + 2) < fib (2 * q + 2 + 2) at h
      simpa [m, Nat.add_assoc] using h
    have hmem : fib m ∈ S := by
      by_contra hmiss
      let full := (range (m - 2)).image (fun i => fib (i + 2))
      have hsubset : S ⊆ full := by
        intro d hd
        obtain ⟨i, rfl⟩ := index_at_least_two (hs d hd).1 (hs d hd).2
        apply mem_image.mpr
        refine ⟨i, mem_range.mpr ?_, rfl⟩
        by_contra hlargei
        have hge : m ≤ i + 2 := by omega
        have hgt : m < i + 2 := by
          by_contra hle
          have heq : m = i + 2 := by omega
          exact hmiss (heq ▸ hd)
        have hn1 : fib (i + 2) ≠ 1 := by
          have hmid := fib_mono hge
          omega
        have hlt := member_lt_sum h1 hd hn1
        have hrv := fib_mono (show m + 1 ≤ i + 2 by omega)
        omega
      have hle : (∑ d ∈ S, d) ≤ ∑ d ∈ full, d :=
        sum_le_sum_of_subset hsubset
      have hfull : (∑ d ∈ full, d) + 2 = fib (m + 1) := by
        dsimp [full]
        rw [sum_image (fun a _ b _ hab => shifted_fib_strict.injective hab)]
        have hm' : m - 2 + 3 = m + 1 := by dsimp [m]; omega
        exact (shifted_fib_sum (m - 2)).trans (congrArg fib hm')
      omega
    have hsum := sum_erase_add S id hmem
    have hfib : fib (m + 1) = fib (2 * q + 3) + fib m :=
      fib_add_two (n := 2 * q + 3)
    apply ih (S.erase (fib m)) (mem_erase.mpr ⟨by omega, h1⟩)
      (fun d hd => hs d (mem_of_mem_erase hd))
    change (∑ d ∈ S.erase (fib m), d) + fib m = ∑ d ∈ S, d at hsum
    omega

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro m
  let n := m ^ 2 + 1
  let S := n.divisors.filter (fun d => ∃ i : ℕ, fib i = d)
  change (∃ r : ℕ, (∑ d ∈ S, d) = fib r) →
    ∃ q : ℕ, 0 < q ∧ (∑ d ∈ S, d) = fib (2 * q)
  intro ⟨r, hr⟩
  have hn : n ≠ 0 := by dsimp [n]; omega
  have h1 : 1 ∈ S := mem_filter.mpr
    ⟨(Nat.mem_divisors).mpr ⟨one_dvd n, hn⟩, ⟨2, by decide⟩⟩
  have hs (d : ℕ) (hd : d ∈ S) : 0 < d ∧ ∃ i : ℕ, fib i = d := by
    obtain ⟨hd, h⟩ := mem_filter.mp hd
    exact ⟨Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (Nat.pos_of_ne_zero hn), h⟩
  have hpositive : 1 ≤ ∑ d ∈ S, d :=
    single_le_sum (f := id) (fun d _ => Nat.zero_le d) h1
  by_cases hr1 : r = 1
  · subst r
    exact ⟨1, by decide, hr⟩
  have hr2 : 2 ≤ r := by
    by_contra hsmall
    have hr0 : r = 0 := by omega
    subst r
    rw [Nat.fib_zero] at hr
    omega
  by_cases heven : r % 2 = 0
  · refine ⟨r / 2, by omega, ?_⟩
    convert hr using 2
    omega
  · have hodd : r = 2 * ((r - 3) / 2) + 3 := by omega
    exact (odd_fib_obstruction ((r - 3) / 2) S h1 hs) (hodd ▸ hr) |> False.elim
