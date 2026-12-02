import OMAReductions.R_oeis_a081978_R1

-- Step oeis-a081978.R1.H1: hypothesis H1 of reduction oeis-a081978.R1
-- Credit: @KarimElgazaar
-- H1 := ∀ j : ℕ, 1 < j → j ≤ 10 → ∃ m : ℕ, 0 < m ∧ (Nat.divisors (tri m)).card = 2 * j

theorem OMA.solution : OMA.R_oeis_a081978_R1.H1 := by
  intro j h1 h2
  interval_cases j
  · exact ⟨3, by norm_num, by decide +kernel⟩
  · exact ⟨7, by norm_num, by decide +kernel⟩
  · exact ⟨11, by norm_num, by decide +kernel⟩
  · exact ⟨31, by norm_num, by decide +kernel⟩
  · exact ⟨23, by norm_num, by decide +kernel⟩
  · exact ⟨127, by norm_num, by decide +kernel⟩
  · exact ⟨15, by norm_num, by decide +kernel⟩
  · exact ⟨24, by norm_num, by decide +kernel⟩
  · exact ⟨32, by norm_num, by decide +kernel⟩

