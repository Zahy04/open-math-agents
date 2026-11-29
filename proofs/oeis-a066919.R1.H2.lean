import OMAReductions.R_oeis_a066919_R1

/-! For odd `n`, `sigma n` is odd exactly when `n` is a square. Every divisor of an odd `n` is odd,
so modulo `2` the divisor sum counts the divisors. The involution `d ↦ n / d` pairs them up; its only
possible fixed point is the square root of `n`. -/

open OMA.S_oeis_a066919

/-- Divisors of an odd number are odd, so they are `1` in `ZMod 2`. -/
lemma OMA.cast_divisor_of_odd {n d : ℕ} (hn : Odd n) (hd : d ∈ n.divisors) : (d : ZMod 2) = 1 := by
  have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
  exact (ZMod.natCast_eq_one_iff_odd).mpr (hn.of_dvd_nat hdvd)

/-- Over a set of divisors closed under `d ↦ n / d` and free of its fixed points, the divisors
sum to `0` in `ZMod 2`. -/
lemma OMA.sum_pairs_zero {n : ℕ} (hn : Odd n) (s : Finset ℕ) (hs : s ⊆ n.divisors)
    (hclosed : ∀ d ∈ s, n / d ∈ s) (hfix : ∀ d ∈ s, n / d ≠ d) :
    ∑ d ∈ s, (d : ZMod 2) = 0 := by
  refine Finset.sum_involution (fun d _ => n / d) ?_ ?_ ?_ ?_
  · intro d hd
    have hd' := hs hd
    have hq : n / d ∈ n.divisors := by
      rw [Nat.mem_divisors] at hd' ⊢
      exact ⟨Nat.div_dvd_of_dvd hd'.1, hd'.2⟩
    rw [OMA.cast_divisor_of_odd hn hd', OMA.cast_divisor_of_odd hn hq]
    decide
  · intro d hd _
    exact hfix d hd
  · intro d hd
    exact hclosed d hd
  · intro d hd
    have hd' := Nat.mem_divisors.mp (hs hd)
    exact Nat.div_div_self hd'.1 hd'.2

theorem OMA.solution : OMA.R_oeis_a066919_R1.H2 := by
  intro n hn
  have hn0 : n ≠ 0 := by rintro rfl; exact absurd hn (by decide)
  have hcast : ((sigma n : ℕ) : ZMod 2) = ∑ d ∈ n.divisors, (d : ZMod 2) := by
    unfold sigma; push_cast; rfl
  rw [← ZMod.natCast_eq_one_iff_odd, hcast]
  have hdiv : ∀ d ∈ n.divisors, n / d ∈ n.divisors := by
    intro d hd
    rw [Nat.mem_divisors] at hd ⊢
    exact ⟨Nat.div_dvd_of_dvd hd.1, hd.2⟩
  by_cases hsq : IsSquare n
  · obtain ⟨r, hr⟩ := hsq
    have hr0 : 0 < r := by
      rcases Nat.eq_zero_or_pos r with h | h
      · subst h; simp at hr; exact absurd hr hn0
      · exact h
    have hrmem : r ∈ n.divisors := by
      rw [Nat.mem_divisors]; exact ⟨⟨r, hr⟩, hn0⟩
    have hnr : n / r = r := by
      rw [hr, Nat.mul_div_cancel _ hr0]
    rw [← Finset.add_sum_erase _ _ hrmem, OMA.cast_divisor_of_odd hn hrmem]
    have hzero : ∑ d ∈ n.divisors.erase r, (d : ZMod 2) = 0 := by
      refine OMA.sum_pairs_zero hn _ (Finset.erase_subset _ _) ?_ ?_
      · intro d hd
        obtain ⟨hne, hd'⟩ := Finset.mem_erase.mp hd
        refine Finset.mem_erase.mpr ⟨?_, hdiv d hd'⟩
        intro h
        apply hne
        have hdn := Nat.mem_divisors.mp hd'
        have := Nat.div_div_self hdn.1 hdn.2
        rw [h, hnr] at this
        exact this.symm
      · intro d hd h
        obtain ⟨hne, hd'⟩ := Finset.mem_erase.mp hd
        have hdn := Nat.mem_divisors.mp hd'
        have hd0 : 0 < d := Nat.pos_of_mem_divisors hd'
        have hdd : d * d = r * r := by
          have := Nat.div_mul_cancel hdn.1
          rw [h] at this
          rw [this, hr]
        exact hne (Nat.mul_self_inj.mp hdd)
    rw [hzero]
    simp only [add_zero, true_iff]
    exact ⟨r, hr⟩
  · have hzero : ∑ d ∈ n.divisors, (d : ZMod 2) = 0 := by
      refine OMA.sum_pairs_zero hn _ subset_rfl hdiv ?_
      intro d hd h
      apply hsq
      have hdn := Nat.mem_divisors.mp hd
      refine ⟨d, ?_⟩
      have := Nat.div_mul_cancel hdn.1
      rw [h] at this
      exact this.symm
    rw [hzero]
    simp only [zero_ne_one, false_iff]
    exact hsq
