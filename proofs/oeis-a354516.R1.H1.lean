import OMAReductions.R_oeis_a354516_R1

open OMA.S_oeis_a354516

private theorem gpf_mem {m : ℕ} (hm : 2 ≤ m) : gpf m ∈ m.primeFactors := by
  -- uses note #831917
  have hnonempty : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  obtain ⟨q, hq, h⟩ := Finset.exists_mem_eq_sup m.primeFactors hnonempty id
  change gpf m = q at h
  exact h.symm ▸ hq

/-- The positive fibers correspond to their greatest prime factors, as in the
comment on OEIS A354516. The zero fiber contains all primes. -/
theorem OMA.solution : OMA.R_oeis_a354516_R1.H1 := by
  intro k
  unfold numSol
  split_ifs with hk
  · subst k
    apply Set.Infinite.encard_eq
    apply Set.Infinite.mono _ Nat.infinite_setOfPred_prime
    intro p hp
    change 2 ≤ p ∧ p - gpf p = 0
    exact ⟨hp.two_le, by simp [gpf, hp.primeFactors]⟩
  · let S : Set ℕ := {p | p.Prime ∧ p ∣ k ∧ gpf (k + p) = p}
    have hImage : (fun p : ℕ => k + p) '' S = {m | 2 ≤ m ∧ m - gpf m = k} := by
      ext m
      constructor
      · rintro ⟨p, hp, rfl⟩
        change p.Prime ∧ p ∣ k ∧ gpf (k + p) = p at hp
        change 2 ≤ k + p ∧ k + p - gpf (k + p) = k
        exact ⟨by have := hp.1.two_le; omega, by rw [hp.2.2]; omega⟩
      · intro hm
        change 2 ≤ m ∧ m - gpf m = k at hm
        have hspec := Nat.mem_primeFactors.mp (gpf_mem hm.1)
        have hle := Nat.le_of_dvd (by omega : 0 < m) hspec.2.1
        have hm_eq : k + gpf m = m := by omega
        refine ⟨gpf m, ?_, hm_eq⟩
        exact ⟨hspec.1, by rw [← hm.2]; exact Nat.dvd_sub hspec.2.1 (dvd_refl _),
          congrArg gpf hm_eq⟩
    rw [← hImage]
    have hinj : Function.Injective (fun p : ℕ => k + p) := fun _ _ h => Nat.add_left_cancel h
    exact hinj.encard_image S
