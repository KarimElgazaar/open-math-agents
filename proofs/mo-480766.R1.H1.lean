import OMAReductions.R_mo_480766_R1

-- Step mo-480766.R1.H1: hypothesis H1 of reduction mo-480766.R1
-- Credit: @KarimElgazaar
-- H1 := (-1 : ℤ) ^ 4 + (-1 : ℤ) ^ 3 + (-1 : ℤ) ^ 2 + 1 ≠ 0 ∧   (0 : ℤ) ^ 4 + (-1 : ℤ) ^ 3 + (0 : ℤ) ^ 2 + 1 = 0

theorem OMA.solution : OMA.R_mo_480766_R1.H1 := by
  unfold OMA.R_mo_480766_R1.H1
  decide

