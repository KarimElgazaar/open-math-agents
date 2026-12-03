import OMAReductions.R_oeis_a210480_R1

/-! Finite range 3 < n <= 3000 of A210480. Practical-number certificates via the Stewart step
lemmas copied from proofs/oeis-a294200.R1.H2.lean (credit @krgrocon). -/

namespace OMA.B210480
open OMA.S_oeis_a210480 ArithmeticFunction

open ArithmeticFunction

def subsetSums (A : Set ℕ) : Set ℕ :=
  {m | ∃ s : Finset ℕ, (s : Set ℕ) ⊆ A ∧ m = ∑ i ∈ s, i}
lemma covered_digit_split {m a b p : ℕ} (hp : 0 < p) (hg : p ≤ a + 1)
    (hm : m ≤ a + p * b) : ∃ x ≤ a, ∃ y ≤ b, m = x + p * y := by
  by_cases h : m / p ≤ b
  · have hr := Nat.mod_lt m hp
    have he := Nat.div_add_mod m p
    exact ⟨m % p, by omega, m / p, h, by omega⟩
  · have hle := Nat.mul_le_mul_left p (show b ≤ m / p by omega)
    have he := Nat.mul_div_le m p
    exact ⟨m - p * b, by omega, b, le_rfl, by omega⟩

lemma covered_union_image (A B : Finset ℕ) {p : ℕ} (hp : 0 < p)
    (hd : Disjoint A (B.image (p * ·))) (hg : p ≤ (∑ a ∈ A, a) + 1)
    (hA : ∀ x, x ≤ ∑ a ∈ A, a → x ∈ subsetSums (A : Set ℕ))
    (hB : ∀ x, x ≤ ∑ b ∈ B, b → x ∈ subsetSums (B : Set ℕ)) :
    ∀ m, m ≤ ∑ d ∈ A ∪ (B.image (p * ·)), d →
      m ∈ subsetSums ((A ∪ (B.image (p * ·)) : Finset ℕ) : Set ℕ) := by
  have hsum (s : Finset ℕ) : (∑ d ∈ s.image (p * ·), d) = p * ∑ i ∈ s, i := by
    rw [Finset.sum_image, Finset.mul_sum]
    intro u hu v hv he
    exact Nat.mul_left_cancel hp he
  intro m hm
  rw [Finset.sum_union hd, hsum] at hm
  obtain ⟨x, hx, y, hy, he⟩ := covered_digit_split hp hg hm
  obtain ⟨s, hs, es⟩ := hA x hx
  obtain ⟨t, ht, et⟩ := hB y hy
  have hs' : s ⊆ A := hs
  have ht' : t.image (p * ·) ⊆ B.image (p * ·) := Finset.image_subset_image ht
  refine ⟨s ∪ t.image (p * ·), ?_, ?_⟩
  · exact Finset.union_subset_union hs' ht'
  · rw [Finset.sum_union (hd.mono hs' ht'), hsum, ← es, ← et]
    exact he

lemma practical_prime_layer {c p : ℕ} (hc : 0 < c) (hp : p.Prime) (e : ℕ) :
    (c * p ^ (e + 1)).divisors =
      c.divisors ∪ ((c * p ^ e).divisors.image (p * ·)) := by
  have hn : c * p ^ (e + 1) ≠ 0 := Nat.mul_ne_zero hc.ne' (pow_ne_zero _ hp.ne_zero)
  have hn' : c * p ^ e ≠ 0 := Nat.mul_ne_zero hc.ne' (pow_ne_zero _ hp.ne_zero)
  have he : c * p ^ (e + 1) = p * (c * p ^ e) := by rw [pow_succ]; ac_rfl
  ext d
  simp only [Finset.mem_union, Nat.mem_divisors, hn, hn', hc.ne', ne_eq,
    not_false_eq_true, and_true, Finset.mem_image]
  constructor
  · intro h
    by_cases hpd : p ∣ d
    · obtain ⟨u, rfl⟩ := hpd
      rw [he] at h
      exact Or.inr ⟨u, Nat.dvd_of_mul_dvd_mul_left hp.pos h, rfl⟩
    · exact Or.inl (((hp.coprime_iff_not_dvd.mpr hpd).symm.pow_right _).dvd_of_dvd_mul_right h)
  · rintro (h | ⟨u, hu, rfl⟩)
    · exact dvd_mul_of_dvd_left h _
    · rw [he]
      exact Nat.mul_dvd_mul_left p hu

lemma cover_mul_prime_pow {c p : ℕ} (hc : 0 < c) (hp : p.Prime) (hcp : c.Coprime p)
    (hgap : p ≤ (∑ d ∈ c.divisors, d) + 1)
    (hcover : ∀ m, m ≤ ∑ d ∈ c.divisors, d → m ∈ subsetSums (c.divisors : Set ℕ))
    (e : ℕ) : ∀ m, m ≤ ∑ d ∈ (c * p ^ e).divisors, d →
      m ∈ subsetSums ((c * p ^ e).divisors : Set ℕ) := by
  induction e with
  | zero => simpa using hcover
  | succ e ih =>
    rw [practical_prime_layer hc hp e]
    apply covered_union_image _ _ hp.pos _ hgap hcover ih
    apply Finset.disjoint_left.mpr
    intro d hd hdp
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hdp
    exact (hp.coprime_iff_not_dvd.mp hcp.symm)
      ((dvd_mul_right p t).trans (Nat.mem_divisors.mp hd).1)

/-- `c` is practical with divisor sum `s`. -/
def PS (c s : ℕ) : Prop := Practical c ∧ ∑ d ∈ c.divisors, d = s

theorem PS_one : PS 1 1 := by
  refine ⟨⟨by norm_num, ?_⟩, by simp⟩
  intro k hk
  simp only [Nat.divisors_one, Finset.sum_singleton] at hk
  interval_cases k
  · exact ⟨∅, by simp, by simp⟩
  · exact ⟨{1}, by simp, by simp⟩

theorem PS_step {c s : ℕ} (p e s' : ℕ) (h : PS c s) (hp : p.Prime) (hcp : Nat.gcd c p = 1)
    (hgap : p ≤ s + 1) (hs' : s' = s * ∑ i ∈ Finset.range (e + 1), p ^ i) : PS (c * p ^ e) s' := by
  obtain ⟨⟨hc, hcov⟩, hs⟩ := h
  have hcover : ∀ m, m ≤ ∑ d ∈ c.divisors, d → m ∈ subsetSums (c.divisors : Set ℕ) := by
    intro m hm
    obtain ⟨t, ht, et⟩ := hcov m hm
    exact ⟨t, by exact_mod_cast ht, et.symm⟩
  have key := cover_mul_prime_pow hc hp hcp (by rw [hs]; exact hgap) hcover e
  refine ⟨⟨Nat.mul_pos hc (pow_pos hp.pos _), ?_⟩, ?_⟩
  · intro k hk
    obtain ⟨t, ht, et⟩ := key k hk
    exact ⟨t, by exact_mod_cast ht, et.symm⟩
  · have hcop : Nat.Coprime c (p ^ e) := Nat.Coprime.pow_right e hcp
    rw [Nat.Coprime.sum_divisors_mul hcop, hs, Nat.sum_divisors_prime_pow hp, hs']

theorem PS.practical {c s : ℕ} (h : PS c s) : Practical c := h.1

theorem PS.cast {c s N : ℕ} (h : PS c s) (hN : c = N) : Practical N := hN ▸ h.1


theorem pr1 : Practical 1 :=
  PS_one.cast (by decide)

theorem pr2 : Practical 2 :=
  (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr4 : Practical 4 :=
  (PS_step 2 2 7 PS_one (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr6 : Practical 6 :=
  (PS_step 3 1 12 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr8 : Practical 8 :=
  (PS_step 2 3 15 PS_one (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr12 : Practical 12 :=
  (PS_step 3 1 28 (PS_step 2 2 7 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr16 : Practical 16 :=
  (PS_step 2 4 31 PS_one (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr18 : Practical 18 :=
  (PS_step 3 2 39 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr20 : Practical 20 :=
  (PS_step 5 1 42 (PS_step 2 2 7 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr28 : Practical 28 :=
  (PS_step 7 1 56 (PS_step 2 2 7 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr30 : Practical 30 :=
  (PS_step 5 1 72 (PS_step 3 1 12 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr32 : Practical 32 :=
  (PS_step 2 5 63 PS_one (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr40 : Practical 40 :=
  (PS_step 5 1 90 (PS_step 2 3 15 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr42 : Practical 42 :=
  (PS_step 7 1 96 (PS_step 3 1 12 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr48 : Practical 48 :=
  (PS_step 3 1 124 (PS_step 2 4 31 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr54 : Practical 54 :=
  (PS_step 3 3 120 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr66 : Practical 66 :=
  (PS_step 11 1 144 (PS_step 3 1 12 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr72 : Practical 72 :=
  (PS_step 3 2 195 (PS_step 2 3 15 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr78 : Practical 78 :=
  (PS_step 13 1 168 (PS_step 3 1 12 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr80 : Practical 80 :=
  (PS_step 5 1 186 (PS_step 2 4 31 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr88 : Practical 88 :=
  (PS_step 11 1 180 (PS_step 2 3 15 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr90 : Practical 90 :=
  (PS_step 5 1 234 (PS_step 3 2 39 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr100 : Practical 100 :=
  (PS_step 5 2 217 (PS_step 2 2 7 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr112 : Practical 112 :=
  (PS_step 7 1 248 (PS_step 2 4 31 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr120 : Practical 120 :=
  (PS_step 5 1 360 (PS_step 3 1 60 (PS_step 2 3 15 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr126 : Practical 126 :=
  (PS_step 7 1 312 (PS_step 3 2 39 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr128 : Practical 128 :=
  (PS_step 2 7 255 PS_one (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr150 : Practical 150 :=
  (PS_step 5 2 372 (PS_step 3 1 12 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr160 : Practical 160 :=
  (PS_step 5 1 378 (PS_step 2 5 63 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr168 : Practical 168 :=
  (PS_step 7 1 480 (PS_step 3 1 60 (PS_step 2 3 15 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr180 : Practical 180 :=
  (PS_step 5 1 546 (PS_step 3 2 91 (PS_step 2 2 7 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr192 : Practical 192 :=
  (PS_step 3 1 508 (PS_step 2 6 127 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr196 : Practical 196 :=
  (PS_step 7 2 399 (PS_step 2 2 7 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr198 : Practical 198 :=
  (PS_step 11 1 468 (PS_step 3 2 39 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr200 : Practical 200 :=
  (PS_step 5 2 465 (PS_step 2 3 15 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr210 : Practical 210 :=
  (PS_step 7 1 576 (PS_step 5 1 72 (PS_step 3 1 12 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr220 : Practical 220 :=
  (PS_step 11 1 504 (PS_step 5 1 42 (PS_step 2 2 7 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr228 : Practical 228 :=
  (PS_step 19 1 560 (PS_step 3 1 28 (PS_step 2 2 7 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr240 : Practical 240 :=
  (PS_step 5 1 744 (PS_step 3 1 124 (PS_step 2 4 31 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr252 : Practical 252 :=
  (PS_step 7 1 728 (PS_step 3 2 91 (PS_step 2 2 7 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr264 : Practical 264 :=
  (PS_step 11 1 720 (PS_step 3 1 60 (PS_step 2 3 15 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr270 : Practical 270 :=
  (PS_step 5 1 720 (PS_step 3 3 120 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr272 : Practical 272 :=
  (PS_step 17 1 558 (PS_step 2 4 31 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr280 : Practical 280 :=
  (PS_step 7 1 720 (PS_step 5 1 90 (PS_step 2 3 15 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr306 : Practical 306 :=
  (PS_step 17 1 702 (PS_step 3 2 39 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr308 : Practical 308 :=
  (PS_step 11 1 672 (PS_step 7 1 56 (PS_step 2 2 7 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr320 : Practical 320 :=
  (PS_step 5 1 762 (PS_step 2 6 127 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr330 : Practical 330 :=
  (PS_step 11 1 864 (PS_step 5 1 72 (PS_step 3 1 12 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr342 : Practical 342 :=
  (PS_step 19 1 780 (PS_step 3 2 39 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr360 : Practical 360 :=
  (PS_step 5 1 1170 (PS_step 3 2 195 (PS_step 2 3 15 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr368 : Practical 368 :=
  (PS_step 23 1 744 (PS_step 2 4 31 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr378 : Practical 378 :=
  (PS_step 7 1 960 (PS_step 3 3 120 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr380 : Practical 380 :=
  (PS_step 19 1 840 (PS_step 5 1 42 (PS_step 2 2 7 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr390 : Practical 390 :=
  (PS_step 13 1 1008 (PS_step 5 1 72 (PS_step 3 1 12 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr400 : Practical 400 :=
  (PS_step 5 2 961 (PS_step 2 4 31 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr408 : Practical 408 :=
  (PS_step 17 1 1080 (PS_step 3 1 60 (PS_step 2 3 15 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr420 : Practical 420 :=
  (PS_step 7 1 1344 (PS_step 5 1 168 (PS_step 3 1 28 (PS_step 2 2 7 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr432 : Practical 432 :=
  (PS_step 3 3 1240 (PS_step 2 4 31 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr440 : Practical 440 :=
  (PS_step 11 1 1080 (PS_step 5 1 90 (PS_step 2 3 15 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr448 : Practical 448 :=
  (PS_step 7 1 1016 (PS_step 2 6 127 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr450 : Practical 450 :=
  (PS_step 5 2 1209 (PS_step 3 2 39 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr460 : Practical 460 :=
  (PS_step 23 1 1008 (PS_step 5 1 42 (PS_step 2 2 7 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr462 : Practical 462 :=
  (PS_step 11 1 1152 (PS_step 7 1 96 (PS_step 3 1 12 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr464 : Practical 464 :=
  (PS_step 29 1 930 (PS_step 2 4 31 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr480 : Practical 480 :=
  (PS_step 5 1 1512 (PS_step 3 1 252 (PS_step 2 5 63 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr496 : Practical 496 :=
  (PS_step 31 1 992 (PS_step 2 4 31 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr520 : Practical 520 :=
  (PS_step 13 1 1260 (PS_step 5 1 90 (PS_step 2 3 15 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr522 : Practical 522 :=
  (PS_step 29 1 1170 (PS_step 3 2 39 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr528 : Practical 528 :=
  (PS_step 11 1 1488 (PS_step 3 1 124 (PS_step 2 4 31 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr552 : Practical 552 :=
  (PS_step 23 1 1440 (PS_step 3 1 60 (PS_step 2 3 15 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr588 : Practical 588 :=
  (PS_step 7 2 1596 (PS_step 3 1 28 (PS_step 2 2 7 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr600 : Practical 600 :=
  (PS_step 5 2 1860 (PS_step 3 1 60 (PS_step 2 3 15 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr612 : Practical 612 :=
  (PS_step 17 1 1638 (PS_step 3 2 91 (PS_step 2 2 7 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr620 : Practical 620 :=
  (PS_step 31 1 1344 (PS_step 5 1 42 (PS_step 2 2 7 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr630 : Practical 630 :=
  (PS_step 7 1 1872 (PS_step 5 1 234 (PS_step 3 2 39 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr640 : Practical 640 :=
  (PS_step 5 1 1530 (PS_step 2 7 255 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr660 : Practical 660 :=
  (PS_step 11 1 2016 (PS_step 5 1 168 (PS_step 3 1 28 (PS_step 2 2 7 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr680 : Practical 680 :=
  (PS_step 17 1 1620 (PS_step 5 1 90 (PS_step 2 3 15 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr700 : Practical 700 :=
  (PS_step 7 1 1736 (PS_step 5 2 217 (PS_step 2 2 7 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr702 : Practical 702 :=
  (PS_step 13 1 1680 (PS_step 3 3 120 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr714 : Practical 714 :=
  (PS_step 17 1 1728 (PS_step 7 1 96 (PS_step 3 1 12 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr720 : Practical 720 :=
  (PS_step 5 1 2418 (PS_step 3 2 403 (PS_step 2 4 31 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr726 : Practical 726 :=
  (PS_step 11 2 1596 (PS_step 3 1 12 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr728 : Practical 728 :=
  (PS_step 13 1 1680 (PS_step 7 1 120 (PS_step 2 3 15 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr750 : Practical 750 :=
  (PS_step 5 3 1872 (PS_step 3 1 12 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr760 : Practical 760 :=
  (PS_step 19 1 1800 (PS_step 5 1 90 (PS_step 2 3 15 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr768 : Practical 768 :=
  (PS_step 3 1 2044 (PS_step 2 8 511 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr792 : Practical 792 :=
  (PS_step 11 1 2340 (PS_step 3 2 195 (PS_step 2 3 15 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr810 : Practical 810 :=
  (PS_step 5 1 2178 (PS_step 3 4 363 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr812 : Practical 812 :=
  (PS_step 29 1 1680 (PS_step 7 1 56 (PS_step 2 2 7 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr820 : Practical 820 :=
  (PS_step 41 1 1764 (PS_step 5 1 42 (PS_step 2 2 7 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr840 : Practical 840 :=
  (PS_step 7 1 2880 (PS_step 5 1 360 (PS_step 3 1 60 (PS_step 2 3 15 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr858 : Practical 858 :=
  (PS_step 13 1 2016 (PS_step 11 1 144 (PS_step 3 1 12 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr860 : Practical 860 :=
  (PS_step 43 1 1848 (PS_step 5 1 42 (PS_step 2 2 7 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr870 : Practical 870 :=
  (PS_step 29 1 2160 (PS_step 5 1 72 (PS_step 3 1 12 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr880 : Practical 880 :=
  (PS_step 11 1 2232 (PS_step 5 1 186 (PS_step 2 4 31 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr882 : Practical 882 :=
  (PS_step 7 2 2223 (PS_step 3 2 39 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr900 : Practical 900 :=
  (PS_step 5 2 2821 (PS_step 3 2 91 (PS_step 2 2 7 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr912 : Practical 912 :=
  (PS_step 19 1 2480 (PS_step 3 1 124 (PS_step 2 4 31 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr918 : Practical 918 :=
  (PS_step 17 1 2160 (PS_step 3 3 120 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr920 : Practical 920 :=
  (PS_step 23 1 2160 (PS_step 5 1 90 (PS_step 2 3 15 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr928 : Practical 928 :=
  (PS_step 29 1 1890 (PS_step 2 5 63 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr930 : Practical 930 :=
  (PS_step 31 1 2304 (PS_step 5 1 72 (PS_step 3 1 12 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr960 : Practical 960 :=
  (PS_step 5 1 3048 (PS_step 3 1 508 (PS_step 2 6 127 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr966 : Practical 966 :=
  (PS_step 23 1 2304 (PS_step 7 1 96 (PS_step 3 1 12 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr968 : Practical 968 :=
  (PS_step 11 2 1995 (PS_step 2 3 15 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr990 : Practical 990 :=
  (PS_step 11 1 2808 (PS_step 5 1 234 (PS_step 3 2 39 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr992 : Practical 992 :=
  (PS_step 31 1 2016 (PS_step 2 5 63 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr1000 : Practical 1000 :=
  (PS_step 5 3 2340 (PS_step 2 3 15 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr1020 : Practical 1020 :=
  (PS_step 17 1 3024 (PS_step 5 1 168 (PS_step 3 1 28 (PS_step 2 2 7 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr1036 : Practical 1036 :=
  (PS_step 37 1 2128 (PS_step 7 1 56 (PS_step 2 2 7 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr1050 : Practical 1050 :=
  (PS_step 7 1 2976 (PS_step 5 2 372 (PS_step 3 1 12 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr1064 : Practical 1064 :=
  (PS_step 19 1 2400 (PS_step 7 1 120 (PS_step 2 3 15 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr1080 : Practical 1080 :=
  (PS_step 5 1 3600 (PS_step 3 3 600 (PS_step 2 3 15 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr1110 : Practical 1110 :=
  (PS_step 37 1 2736 (PS_step 5 1 72 (PS_step 3 1 12 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr1134 : Practical 1134 :=
  (PS_step 7 1 2904 (PS_step 3 4 363 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr1144 : Practical 1144 :=
  (PS_step 13 1 2520 (PS_step 11 1 180 (PS_step 2 3 15 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr1152 : Practical 1152 :=
  (PS_step 3 2 3315 (PS_step 2 7 255 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr1170 : Practical 1170 :=
  (PS_step 13 1 3276 (PS_step 5 1 234 (PS_step 3 2 39 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr1184 : Practical 1184 :=
  (PS_step 37 1 2394 (PS_step 2 5 63 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr1200 : Practical 1200 :=
  (PS_step 5 2 3844 (PS_step 3 1 124 (PS_step 2 4 31 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr1216 : Practical 1216 :=
  (PS_step 19 1 2540 (PS_step 2 6 127 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr1218 : Practical 1218 :=
  (PS_step 29 1 2880 (PS_step 7 1 96 (PS_step 3 1 12 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr1230 : Practical 1230 :=
  (PS_step 41 1 3024 (PS_step 5 1 72 (PS_step 3 1 12 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr1232 : Practical 1232 :=
  (PS_step 11 1 2976 (PS_step 7 1 248 (PS_step 2 4 31 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr1242 : Practical 1242 :=
  (PS_step 23 1 2880 (PS_step 3 3 120 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr1254 : Practical 1254 :=
  (PS_step 19 1 2880 (PS_step 11 1 144 (PS_step 3 1 12 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr1288 : Practical 1288 :=
  (PS_step 23 1 2880 (PS_step 7 1 120 (PS_step 2 3 15 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr1290 : Practical 1290 :=
  (PS_step 43 1 3168 (PS_step 5 1 72 (PS_step 3 1 12 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr1300 : Practical 1300 :=
  (PS_step 13 1 3038 (PS_step 5 2 217 (PS_step 2 2 7 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr1302 : Practical 1302 :=
  (PS_step 31 1 3072 (PS_step 7 1 96 (PS_step 3 1 12 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr1320 : Practical 1320 :=
  (PS_step 11 1 4320 (PS_step 5 1 360 (PS_step 3 1 60 (PS_step 2 3 15 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr1350 : Practical 1350 :=
  (PS_step 5 2 3720 (PS_step 3 3 120 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr1360 : Practical 1360 :=
  (PS_step 17 1 3348 (PS_step 5 1 186 (PS_step 2 4 31 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr1392 : Practical 1392 :=
  (PS_step 29 1 3720 (PS_step 3 1 124 (PS_step 2 4 31 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr1408 : Practical 1408 :=
  (PS_step 11 1 3060 (PS_step 2 7 255 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr1410 : Practical 1410 :=
  (PS_step 47 1 3456 (PS_step 5 1 72 (PS_step 3 1 12 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr1416 : Practical 1416 :=
  (PS_step 59 1 3600 (PS_step 3 1 60 (PS_step 2 3 15 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr1458 : Practical 1458 :=
  (PS_step 3 6 3279 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr1464 : Practical 1464 :=
  (PS_step 61 1 3720 (PS_step 3 1 60 (PS_step 2 3 15 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr1470 : Practical 1470 :=
  (PS_step 7 2 4104 (PS_step 5 1 72 (PS_step 3 1 12 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr1472 : Practical 1472 :=
  (PS_step 23 1 3048 (PS_step 2 6 127 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr1480 : Practical 1480 :=
  (PS_step 37 1 3420 (PS_step 5 1 90 (PS_step 2 3 15 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr1482 : Practical 1482 :=
  (PS_step 19 1 3360 (PS_step 13 1 168 (PS_step 3 1 12 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr1484 : Practical 1484 :=
  (PS_step 53 1 3024 (PS_step 7 1 56 (PS_step 2 2 7 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr1530 : Practical 1530 :=
  (PS_step 17 1 4212 (PS_step 5 1 234 (PS_step 3 2 39 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr1540 : Practical 1540 :=
  (PS_step 11 1 4032 (PS_step 7 1 336 (PS_step 5 1 42 (PS_step 2 2 7 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr1566 : Practical 1566 :=
  (PS_step 29 1 3600 (PS_step 3 3 120 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr1568 : Practical 1568 :=
  (PS_step 7 2 3591 (PS_step 2 5 63 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr1632 : Practical 1632 :=
  (PS_step 17 1 4536 (PS_step 3 1 252 (PS_step 2 5 63 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr1650 : Practical 1650 :=
  (PS_step 11 1 4464 (PS_step 5 2 372 (PS_step 3 1 12 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr1656 : Practical 1656 :=
  (PS_step 23 1 4680 (PS_step 3 2 195 (PS_step 2 3 15 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr1664 : Practical 1664 :=
  (PS_step 13 1 3570 (PS_step 2 7 255 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr1674 : Practical 1674 :=
  (PS_step 31 1 3840 (PS_step 3 3 120 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr1700 : Practical 1700 :=
  (PS_step 17 1 3906 (PS_step 5 2 217 (PS_step 2 2 7 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr1720 : Practical 1720 :=
  (PS_step 43 1 3960 (PS_step 5 1 90 (PS_step 2 3 15 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr1722 : Practical 1722 :=
  (PS_step 41 1 4032 (PS_step 7 1 96 (PS_step 3 1 12 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr1736 : Practical 1736 :=
  (PS_step 31 1 3840 (PS_step 7 1 120 (PS_step 2 3 15 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr1740 : Practical 1740 :=
  (PS_step 29 1 5040 (PS_step 5 1 168 (PS_step 3 1 28 (PS_step 2 2 7 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr1770 : Practical 1770 :=
  (PS_step 59 1 4320 (PS_step 5 1 72 (PS_step 3 1 12 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr1840 : Practical 1840 :=
  (PS_step 23 1 4464 (PS_step 5 1 186 (PS_step 2 4 31 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr1888 : Practical 1888 :=
  (PS_step 59 1 3780 (PS_step 2 5 63 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr1890 : Practical 1890 :=
  (PS_step 7 1 5760 (PS_step 5 1 720 (PS_step 3 3 120 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr1944 : Practical 1944 :=
  (PS_step 3 5 5460 (PS_step 2 3 15 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr1950 : Practical 1950 :=
  (PS_step 13 1 5208 (PS_step 5 2 372 (PS_step 3 1 12 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr1952 : Practical 1952 :=
  (PS_step 61 1 3906 (PS_step 2 5 63 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr1998 : Practical 1998 :=
  (PS_step 37 1 4560 (PS_step 3 3 120 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr2000 : Practical 2000 :=
  (PS_step 5 3 4836 (PS_step 2 4 31 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr2010 : Practical 2010 :=
  (PS_step 67 1 4896 (PS_step 5 1 72 (PS_step 3 1 12 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr2040 : Practical 2040 :=
  (PS_step 17 1 6480 (PS_step 5 1 360 (PS_step 3 1 60 (PS_step 2 3 15 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr2064 : Practical 2064 :=
  (PS_step 43 1 5456 (PS_step 3 1 124 (PS_step 2 4 31 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr2072 : Practical 2072 :=
  (PS_step 37 1 4560 (PS_step 7 1 120 (PS_step 2 3 15 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr2080 : Practical 2080 :=
  (PS_step 13 1 5292 (PS_step 5 1 378 (PS_step 2 5 63 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr2100 : Practical 2100 :=
  (PS_step 7 1 6944 (PS_step 5 2 868 (PS_step 3 1 28 (PS_step 2 2 7 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr2120 : Practical 2120 :=
  (PS_step 53 1 4860 (PS_step 5 1 90 (PS_step 2 3 15 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr2124 : Practical 2124 :=
  (PS_step 59 1 5460 (PS_step 3 2 91 (PS_step 2 2 7 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr2128 : Practical 2128 :=
  (PS_step 19 1 4960 (PS_step 7 1 248 (PS_step 2 4 31 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr2130 : Practical 2130 :=
  (PS_step 71 1 5184 (PS_step 5 1 72 (PS_step 3 1 12 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr2142 : Practical 2142 :=
  (PS_step 17 1 5616 (PS_step 7 1 312 (PS_step 3 2 39 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr2190 : Practical 2190 :=
  (PS_step 73 1 5328 (PS_step 5 1 72 (PS_step 3 1 12 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr2200 : Practical 2200 :=
  (PS_step 11 1 5580 (PS_step 5 2 465 (PS_step 2 3 15 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr2220 : Practical 2220 :=
  (PS_step 37 1 6384 (PS_step 5 1 168 (PS_step 3 1 28 (PS_step 2 2 7 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr2232 : Practical 2232 :=
  (PS_step 31 1 6240 (PS_step 3 2 195 (PS_step 2 3 15 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr2256 : Practical 2256 :=
  (PS_step 47 1 5952 (PS_step 3 1 124 (PS_step 2 4 31 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr2262 : Practical 2262 :=
  (PS_step 29 1 5040 (PS_step 13 1 168 (PS_step 3 1 12 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr2300 : Practical 2300 :=
  (PS_step 23 1 5208 (PS_step 5 2 217 (PS_step 2 2 7 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr2310 : Practical 2310 :=
  (PS_step 11 1 6912 (PS_step 7 1 576 (PS_step 5 1 72 (PS_step 3 1 12 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr2352 : Practical 2352 :=
  (PS_step 7 2 7068 (PS_step 3 1 124 (PS_step 2 4 31 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr2368 : Practical 2368 :=
  (PS_step 37 1 4826 (PS_step 2 6 127 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr2392 : Practical 2392 :=
  (PS_step 23 1 5040 (PS_step 13 1 210 (PS_step 2 3 15 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr2394 : Practical 2394 :=
  (PS_step 19 1 6240 (PS_step 7 1 312 (PS_step 3 2 39 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr2400 : Practical 2400 :=
  (PS_step 5 2 7812 (PS_step 3 1 252 (PS_step 2 5 63 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr2408 : Practical 2408 :=
  (PS_step 43 1 5280 (PS_step 7 1 120 (PS_step 2 3 15 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr2440 : Practical 2440 :=
  (PS_step 61 1 5580 (PS_step 5 1 90 (PS_step 2 3 15 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr2442 : Practical 2442 :=
  (PS_step 37 1 5472 (PS_step 11 1 144 (PS_step 3 1 12 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr2484 : Practical 2484 :=
  (PS_step 23 1 6720 (PS_step 3 3 280 (PS_step 2 2 7 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr2548 : Practical 2548 :=
  (PS_step 13 1 5586 (PS_step 7 2 399 (PS_step 2 2 7 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr2550 : Practical 2550 :=
  (PS_step 17 1 6696 (PS_step 5 2 372 (PS_step 3 1 12 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr2552 : Practical 2552 :=
  (PS_step 29 1 5400 (PS_step 11 1 180 (PS_step 2 3 15 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr2632 : Practical 2632 :=
  (PS_step 47 1 5760 (PS_step 7 1 120 (PS_step 2 3 15 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr2640 : Practical 2640 :=
  (PS_step 11 1 8928 (PS_step 5 1 744 (PS_step 3 1 124 (PS_step 2 4 31 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr2680 : Practical 2680 :=
  (PS_step 67 1 6120 (PS_step 5 1 90 (PS_step 2 3 15 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr2728 : Practical 2728 :=
  (PS_step 31 1 5760 (PS_step 11 1 180 (PS_step 2 3 15 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr2730 : Practical 2730 :=
  (PS_step 13 1 8064 (PS_step 7 1 576 (PS_step 5 1 72 (PS_step 3 1 12 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr2736 : Practical 2736 :=
  (PS_step 19 1 8060 (PS_step 3 2 403 (PS_step 2 4 31 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr2752 : Practical 2752 :=
  (PS_step 43 1 5588 (PS_step 2 6 127 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr2754 : Practical 2754 :=
  (PS_step 17 1 6534 (PS_step 3 4 363 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr2772 : Practical 2772 :=
  (PS_step 11 1 8736 (PS_step 7 1 728 (PS_step 3 2 91 (PS_step 2 2 7 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr2790 : Practical 2790 :=
  (PS_step 31 1 7488 (PS_step 5 1 234 (PS_step 3 2 39 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr2800 : Practical 2800 :=
  (PS_step 7 1 7688 (PS_step 5 2 961 (PS_step 2 4 31 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr2832 : Practical 2832 :=
  (PS_step 59 1 7440 (PS_step 3 1 124 (PS_step 2 4 31 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr2840 : Practical 2840 :=
  (PS_step 71 1 6480 (PS_step 5 1 90 (PS_step 2 3 15 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr2860 : Practical 2860 :=
  (PS_step 13 1 7056 (PS_step 11 1 504 (PS_step 5 1 42 (PS_step 2 2 7 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr2862 : Practical 2862 :=
  (PS_step 53 1 6480 (PS_step 3 3 120 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr2880 : Practical 2880 :=
  (PS_step 5 1 9906 (PS_step 3 2 1651 (PS_step 2 6 127 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr2904 : Practical 2904 :=
  (PS_step 11 2 7980 (PS_step 3 1 60 (PS_step 2 3 15 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr2940 : Practical 2940 :=
  (PS_step 7 2 9576 (PS_step 5 1 168 (PS_step 3 1 28 (PS_step 2 2 7 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr2952 : Practical 2952 :=
  (PS_step 41 1 8190 (PS_step 3 2 195 (PS_step 2 3 15 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr2968 : Practical 2968 :=
  (PS_step 53 1 6480 (PS_step 7 1 120 (PS_step 2 3 15 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr2970 : Practical 2970 :=
  (PS_step 11 1 8640 (PS_step 5 1 720 (PS_step 3 3 120 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr2982 : Practical 2982 :=
  (PS_step 71 1 6912 (PS_step 7 1 96 (PS_step 3 1 12 (PS_step 2 1 3 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pr2992 : Practical 2992 :=
  (PS_step 17 1 6696 (PS_step 11 1 372 (PS_step 2 4 31 PS_one (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)).cast (by decide)

theorem pos (n p : ℕ) (h : P n p) : 0 < a n :=
  (Set.ncard_pos ((Set.finite_Iio n).subset (fun _ ht => ht.2.1))).2 ⟨p, h⟩

theorem c0 : ∀ n : ℕ, 4 ≤ n → n ≤ 153 → 0 < a n := by
  intro n hlo hhi
  interval_cases n
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr1⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr8⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr8⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr8⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr12⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr20⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr20⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr20⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr12⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr32⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr32⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr32⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr12⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr42⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr42⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr42⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr32⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr12⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr48⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr54⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr54⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr54⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr32⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr48⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr48⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr66⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr66⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr66⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr72⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr72⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr72⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr66⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr66⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inr pr8⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr72⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 89 ⟨by norm_num, by norm_num, pr88, pr90, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr90⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr90⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr90⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inr pr20⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr72⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr72⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr100⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr100⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr90⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inr pr32⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr72⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr112⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr112⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr112⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr90⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr120⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr120⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr120⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 127 ⟨by norm_num, by norm_num, pr126, pr128, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr112⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inr pr54⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 127 ⟨by norm_num, by norm_num, pr126, pr128, Or.inr pr8⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr120⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr120⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr112⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr112⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inr pr66⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 127 ⟨by norm_num, by norm_num, pr126, pr128, Or.inr pr20⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr120⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr120⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr112⟩

theorem c1 : ∀ n : ℕ, 154 ≤ n → n ≤ 303 → 0 < a n := by
  intro n hlo hhi
  interval_cases n
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 89 ⟨by norm_num, by norm_num, pr88, pr90, Or.inr pr66⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr150⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 127 ⟨by norm_num, by norm_num, pr126, pr128, Or.inr pr32⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr120⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr160⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr160⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr160⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr150⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr168⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr168⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr168⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr160⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr160⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr150⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr180⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr180⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr180⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr160⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr160⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 127 ⟨by norm_num, by norm_num, pr126, pr128, Or.inr pr66⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr192⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr192⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 197 ⟨by norm_num, by norm_num, pr196, pr198, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 199 ⟨by norm_num, by norm_num, pr198, pr200, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr200⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr200⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr200⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr192⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr192⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr210⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr210⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr210⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr200⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr192⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr192⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr220⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr220⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr210⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr200⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr192⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr228⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr220⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr220⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr210⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr240⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr240⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr240⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr220⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr220⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 199 ⟨by norm_num, by norm_num, pr198, pr200, Or.inr pr54⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr252⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr252⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr252⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr220⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 197 ⟨by norm_num, by norm_num, pr196, pr198, Or.inr pr66⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 199 ⟨by norm_num, by norm_num, pr198, pr200, Or.inr pr66⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr264⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr264⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr264⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 271 ⟨by norm_num, by norm_num, pr270, pr272, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr272⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr272⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr272⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr264⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr264⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr280⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr280⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr272⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr272⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr264⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr264⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr280⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr280⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr272⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr272⟩

theorem c2 : ∀ n : ℕ, 304 ≤ n → n ≤ 453 → 0 < a n := by
  intro n hlo hhi
  interval_cases n
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr264⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inr pr228⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inl (by norm_num)⟩
  · exact pos _ 307 ⟨by norm_num, by norm_num, pr306, pr308, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr280⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr272⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 307 ⟨by norm_num, by norm_num, pr306, pr308, Or.inr pr8⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 89 ⟨by norm_num, by norm_num, pr88, pr90, Or.inr pr228⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inr pr240⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr280⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr320⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr320⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr320⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 89 ⟨by norm_num, by norm_num, pr88, pr90, Or.inr pr240⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inr pr252⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr330⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr330⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr330⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr320⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 89 ⟨by norm_num, by norm_num, pr88, pr90, Or.inr pr252⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inr pr264⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr342⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr342⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr342⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr320⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 89 ⟨by norm_num, by norm_num, pr88, pr90, Or.inr pr264⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 127 ⟨by norm_num, by norm_num, pr126, pr128, Or.inr pr228⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 197 ⟨by norm_num, by norm_num, pr196, pr198, Or.inr pr160⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr342⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr342⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr360⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr360⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr360⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 89 ⟨by norm_num, by norm_num, pr88, pr90, Or.inr pr280⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr342⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr342⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr368⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr360⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr360⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 379 ⟨by norm_num, by norm_num, pr378, pr380, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr342⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr368⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr368⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr360⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr360⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr390⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr390⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr390⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr368⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr360⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr400⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr400⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr400⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr390⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inl (by norm_num)⟩
  · exact pos _ 379 ⟨by norm_num, by norm_num, pr378, pr380, Or.inr pr32⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr408⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr408⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr400⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr400⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr390⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr420⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr420⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr420⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr400⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr400⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inl (by norm_num)⟩
  · exact pos _ 379 ⟨by norm_num, by norm_num, pr378, pr380, Or.inr pr54⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr432⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr432⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr432⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr400⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr440⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr440⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr440⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr432⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 449 ⟨by norm_num, by norm_num, pr448, pr450, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr450⟩

theorem c3 : ∀ n : ℕ, 454 ≤ n → n ≤ 603 → 0 < a n := by
  intro n hlo hhi
  interval_cases n
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr450⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr450⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr440⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr432⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 461 ⟨by norm_num, by norm_num, pr460, pr462, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 463 ⟨by norm_num, by norm_num, pr462, pr464, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr450⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr450⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr440⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr432⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 307 ⟨by norm_num, by norm_num, pr306, pr308, Or.inr pr168⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 197 ⟨by norm_num, by norm_num, pr196, pr198, Or.inr pr280⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr450⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr450⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 463 ⟨by norm_num, by norm_num, pr462, pr464, Or.inr pr20⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr480⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr480⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inl (by norm_num)⟩
  · exact pos _ 89 ⟨by norm_num, by norm_num, pr88, pr90, Or.inr pr400⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr450⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 461 ⟨by norm_num, by norm_num, pr460, pr462, Or.inr pr32⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 127 ⟨by norm_num, by norm_num, pr126, pr128, Or.inr pr368⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr480⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr480⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr496⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr496⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 463 ⟨by norm_num, by norm_num, pr462, pr464, Or.inr pr42⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 307 ⟨by norm_num, by norm_num, pr306, pr308, Or.inr pr200⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr480⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr480⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr496⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr496⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 127 ⟨by norm_num, by norm_num, pr126, pr128, Or.inr pr390⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inr pr440⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr480⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 521 ⟨by norm_num, by norm_num, pr520, pr522, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr496⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr496⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inr pr450⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr528⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr528⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr528⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr496⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 89 ⟨by norm_num, by norm_num, pr88, pr90, Or.inr pr450⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 199 ⟨by norm_num, by norm_num, pr198, pr200, Or.inr pr342⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 271 ⟨by norm_num, by norm_num, pr270, pr272, Or.inr pr272⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr528⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr528⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 449 ⟨by norm_num, by norm_num, pr448, pr450, Or.inr pr100⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 271 ⟨by norm_num, by norm_num, pr270, pr272, Or.inr pr280⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 463 ⟨by norm_num, by norm_num, pr462, pr464, Or.inr pr90⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr552⟩
  · exact pos _ 89 ⟨by norm_num, by norm_num, pr88, pr90, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr552⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr552⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 449 ⟨by norm_num, by norm_num, pr448, pr450, Or.inr pr112⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 463 ⟨by norm_num, by norm_num, pr462, pr464, Or.inr pr100⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 197 ⟨by norm_num, by norm_num, pr196, pr198, Or.inr pr368⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 127 ⟨by norm_num, by norm_num, pr126, pr128, Or.inr pr440⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr552⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr552⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 461 ⟨by norm_num, by norm_num, pr460, pr462, Or.inr pr112⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inr pr496⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 127 ⟨by norm_num, by norm_num, pr126, pr128, Or.inr pr450⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 307 ⟨by norm_num, by norm_num, pr306, pr308, Or.inr pr272⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr552⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr552⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 89 ⟨by norm_num, by norm_num, pr88, pr90, Or.inr pr496⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 197 ⟨by norm_num, by norm_num, pr196, pr198, Or.inr pr390⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 199 ⟨by norm_num, by norm_num, pr198, pr200, Or.inr pr390⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 271 ⟨by norm_num, by norm_num, pr270, pr272, Or.inr pr320⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr552⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr588⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 197 ⟨by norm_num, by norm_num, pr196, pr198, Or.inr pr400⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 199 ⟨by norm_num, by norm_num, pr198, pr200, Or.inr pr400⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 271 ⟨by norm_num, by norm_num, pr270, pr272, Or.inr pr330⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr600⟩

theorem c4 : ∀ n : ℕ, 604 ≤ n → n ≤ 753 → 0 < a n := by
  intro n hlo hhi
  interval_cases n
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr600⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr600⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 449 ⟨by norm_num, by norm_num, pr448, pr450, Or.inr pr160⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 461 ⟨by norm_num, by norm_num, pr460, pr462, Or.inr pr150⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 271 ⟨by norm_num, by norm_num, pr270, pr272, Or.inr pr342⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr612⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr612⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr612⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 461 ⟨by norm_num, by norm_num, pr460, pr462, Or.inr pr160⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 127 ⟨by norm_num, by norm_num, pr126, pr128, Or.inr pr496⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr620⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr620⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr612⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr612⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 521 ⟨by norm_num, by norm_num, pr520, pr522, Or.inr pr112⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr630⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr630⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr620⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr612⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr612⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr640⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr640⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr630⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr620⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr612⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 127 ⟨by norm_num, by norm_num, pr126, pr128, Or.inr pr528⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr640⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr640⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr630⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 463 ⟨by norm_num, by norm_num, pr462, pr464, Or.inr pr200⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr660⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr660⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr640⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr640⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 463 ⟨by norm_num, by norm_num, pr462, pr464, Or.inr pr210⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inl (by norm_num)⟩
  · exact pos _ 307 ⟨by norm_num, by norm_num, pr306, pr308, Or.inr pr368⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr660⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr660⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr640⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 463 ⟨by norm_num, by norm_num, pr462, pr464, Or.inr pr220⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr680⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr680⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr660⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr660⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 197 ⟨by norm_num, by norm_num, pr196, pr198, Or.inr pr496⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 199 ⟨by norm_num, by norm_num, pr198, pr200, Or.inr pr496⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr680⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr680⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr660⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 701 ⟨by norm_num, by norm_num, pr700, pr702, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr702⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr702⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr702⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr680⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 449 ⟨by norm_num, by norm_num, pr448, pr450, Or.inr pr264⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 127 ⟨by norm_num, by norm_num, pr126, pr128, Or.inr pr588⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr714⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr714⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr714⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr720⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr720⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr720⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 727 ⟨by norm_num, by norm_num, pr726, pr728, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr714⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr714⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 463 ⟨by norm_num, by norm_num, pr462, pr464, Or.inr pr272⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr720⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr720⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 461 ⟨by norm_num, by norm_num, pr460, pr462, Or.inr pr280⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr714⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr714⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 127 ⟨by norm_num, by norm_num, pr126, pr128, Or.inr pr620⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr720⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr720⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr750⟩

theorem c5 : ∀ n : ℕ, 754 ≤ n → n ≤ 903 → 0 < a n := by
  intro n hlo hhi
  interval_cases n
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr750⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr750⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inr pr680⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr720⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr760⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr760⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr760⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr750⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr768⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr768⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr768⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr760⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr760⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr750⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inl (by norm_num)⟩
  · exact pos _ 463 ⟨by norm_num, by norm_num, pr462, pr464, Or.inr pr320⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr768⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr768⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr760⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr760⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inr pr714⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr792⟩
  · exact pos _ 197 ⟨by norm_num, by norm_num, pr196, pr198, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr792⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr792⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr760⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 89 ⟨by norm_num, by norm_num, pr88, pr90, Or.inr pr714⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 463 ⟨by norm_num, by norm_num, pr462, pr464, Or.inr pr342⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 127 ⟨by norm_num, by norm_num, pr126, pr128, Or.inr pr680⟩
  · exact pos _ 89 ⟨by norm_num, by norm_num, pr88, pr90, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr792⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr792⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 811 ⟨by norm_num, by norm_num, pr810, pr812, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr812⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr812⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr812⟩
  · exact pos _ 461 ⟨by norm_num, by norm_num, pr460, pr462, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr792⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr792⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr820⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr820⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr812⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr812⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr792⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 307 ⟨by norm_num, by norm_num, pr306, pr308, Or.inr pr528⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr820⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr820⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr812⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr812⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr840⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr840⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr820⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr820⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr812⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inl (by norm_num)⟩
  · exact pos _ 127 ⟨by norm_num, by norm_num, pr126, pr128, Or.inr pr728⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr840⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr840⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 859 ⟨by norm_num, by norm_num, pr858, pr860, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 463 ⟨by norm_num, by norm_num, pr462, pr464, Or.inr pr400⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 811 ⟨by norm_num, by norm_num, pr810, pr812, Or.inr pr54⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 859 ⟨by norm_num, by norm_num, pr858, pr860, Or.inr pr8⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr840⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr840⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr870⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr870⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr870⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 199 ⟨by norm_num, by norm_num, pr198, pr200, Or.inr pr680⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr840⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 881 ⟨by norm_num, by norm_num, pr880, pr882, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr882⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr882⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr882⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inr pr812⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 461 ⟨by norm_num, by norm_num, pr460, pr462, Or.inr pr432⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 127 ⟨by norm_num, by norm_num, pr126, pr128, Or.inr pr768⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr880⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr882⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr882⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 463 ⟨by norm_num, by norm_num, pr462, pr464, Or.inr pr440⟩

theorem c6 : ∀ n : ℕ, 904 ≤ n → n ≤ 1053 → 0 < a n := by
  intro n hlo hhi
  interval_cases n
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr900⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr900⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr880⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr882⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr882⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr912⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr912⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr912⟩
  · exact pos _ 307 ⟨by norm_num, by norm_num, pr306, pr308, Or.inl (by norm_num)⟩
  · exact pos _ 919 ⟨by norm_num, by norm_num, pr918, pr920, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr882⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 197 ⟨by norm_num, by norm_num, pr196, pr198, Or.inr pr728⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 199 ⟨by norm_num, by norm_num, pr198, pr200, Or.inr pr728⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr912⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 929 ⟨by norm_num, by norm_num, pr928, pr930, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr930⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr930⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr930⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 127 ⟨by norm_num, by norm_num, pr126, pr128, Or.inr pr812⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr912⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr912⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 449 ⟨by norm_num, by norm_num, pr448, pr450, Or.inr pr496⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr930⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr930⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 271 ⟨by norm_num, by norm_num, pr270, pr272, Or.inr pr680⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr912⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 727 ⟨by norm_num, by norm_num, pr726, pr728, Or.inr pr228⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 197 ⟨by norm_num, by norm_num, pr196, pr198, Or.inr pr760⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr930⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr930⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr960⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr960⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr960⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inl (by norm_num)⟩
  · exact pos _ 967 ⟨by norm_num, by norm_num, pr966, pr968, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr930⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 271 ⟨by norm_num, by norm_num, pr270, pr272, Or.inr pr702⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 967 ⟨by norm_num, by norm_num, pr966, pr968, Or.inr pr8⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr960⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr960⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 701 ⟨by norm_num, by norm_num, pr700, pr702, Or.inr pr280⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 929 ⟨by norm_num, by norm_num, pr928, pr930, Or.inr pr54⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 271 ⟨by norm_num, by norm_num, pr270, pr272, Or.inr pr714⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 307 ⟨by norm_num, by norm_num, pr306, pr308, Or.inr pr680⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr960⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr960⟩
  · exact pos _ 379 ⟨by norm_num, by norm_num, pr378, pr380, Or.inl (by norm_num)⟩
  · exact pos _ 991 ⟨by norm_num, by norm_num, pr990, pr992, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 929 ⟨by norm_num, by norm_num, pr928, pr930, Or.inr pr66⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 127 ⟨by norm_num, by norm_num, pr126, pr128, Or.inr pr870⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 271 ⟨by norm_num, by norm_num, pr270, pr272, Or.inr pr728⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr960⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 811 ⟨by norm_num, by norm_num, pr810, pr812, Or.inr pr192⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr1000⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr1000⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inr pr930⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 199 ⟨by norm_num, by norm_num, pr198, pr200, Or.inr pr812⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 461 ⟨by norm_num, by norm_num, pr460, pr462, Or.inr pr552⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 463 ⟨by norm_num, by norm_num, pr462, pr464, Or.inr pr552⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr1000⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr1000⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 271 ⟨by norm_num, by norm_num, pr270, pr272, Or.inr pr750⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 991 ⟨by norm_num, by norm_num, pr990, pr992, Or.inr pr32⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr1020⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr1020⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr1000⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr1000⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 967 ⟨by norm_num, by norm_num, pr966, pr968, Or.inr pr66⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 307 ⟨by norm_num, by norm_num, pr306, pr308, Or.inr pr728⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr1020⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr1020⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr1000⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 701 ⟨by norm_num, by norm_num, pr700, pr702, Or.inr pr342⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 991 ⟨by norm_num, by norm_num, pr990, pr992, Or.inr pr54⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 727 ⟨by norm_num, by norm_num, pr726, pr728, Or.inr pr320⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr1020⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr1020⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr1050⟩

theorem c7 : ∀ n : ℕ, 1054 ≤ n → n ≤ 1203 → 0 < a n := by
  intro n hlo hhi
  interval_cases n
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr1050⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr1050⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 379 ⟨by norm_num, by norm_num, pr378, pr380, Or.inr pr680⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr1020⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩
  · exact pos _ 271 ⟨by norm_num, by norm_num, pr270, pr272, Or.inr pr792⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr1036⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr1050⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr1050⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr1064⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 461 ⟨by norm_num, by norm_num, pr460, pr462, Or.inr pr612⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 307 ⟨by norm_num, by norm_num, pr306, pr308, Or.inr pr768⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr1036⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr1050⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr1064⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr1064⟩
  · exact pos _ 197 ⟨by norm_num, by norm_num, pr196, pr198, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr1080⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr1080⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 89 ⟨by norm_num, by norm_num, pr88, pr90, Or.inr pr1000⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr1050⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr1064⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr1064⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr1080⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr1080⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 461 ⟨by norm_num, by norm_num, pr460, pr462, Or.inr pr640⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 463 ⟨by norm_num, by norm_num, pr462, pr464, Or.inr pr640⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr1064⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 379 ⟨by norm_num, by norm_num, pr378, pr380, Or.inr pr728⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr1080⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr1080⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr1110⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr1110⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr1110⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inl (by norm_num)⟩
  · exact pos _ 307 ⟨by norm_num, by norm_num, pr306, pr308, Or.inr pr812⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr1080⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 463 ⟨by norm_num, by norm_num, pr462, pr464, Or.inr pr660⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 89 ⟨by norm_num, by norm_num, pr88, pr90, Or.inr pr1036⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr1110⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr1110⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 811 ⟨by norm_num, by norm_num, pr810, pr812, Or.inr pr320⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 521 ⟨by norm_num, by norm_num, pr520, pr522, Or.inr pr612⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 727 ⟨by norm_num, by norm_num, pr726, pr728, Or.inr pr408⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr1134⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr1134⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr1134⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inr pr1064⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inl (by norm_num)⟩
  · exact pos _ 881 ⟨by norm_num, by norm_num, pr880, pr882, Or.inr pr264⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 127 ⟨by norm_num, by norm_num, pr126, pr128, Or.inr pr1020⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 929 ⟨by norm_num, by norm_num, pr928, pr930, Or.inr pr220⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr1134⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr1134⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr1152⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr1152⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr1152⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 521 ⟨by norm_num, by norm_num, pr520, pr522, Or.inr pr640⟩
  · exact pos _ 461 ⟨by norm_num, by norm_num, pr460, pr462, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr1134⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr1134⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 727 ⟨by norm_num, by norm_num, pr726, pr728, Or.inr pr440⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr1152⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr1152⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr1170⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr1170⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr1170⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 811 ⟨by norm_num, by norm_num, pr810, pr812, Or.inr pr368⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr1152⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr1152⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr1144⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr1170⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr1170⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 127 ⟨by norm_num, by norm_num, pr126, pr128, Or.inr pr1064⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr1152⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 967 ⟨by norm_num, by norm_num, pr966, pr968, Or.inr pr228⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 197 ⟨by norm_num, by norm_num, pr196, pr198, Or.inr pr1000⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr1170⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr1170⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr1200⟩

theorem c8 : ∀ n : ℕ, 1204 ≤ n → n ≤ 1353 → 0 < a n := by
  intro n hlo hhi
  interval_cases n
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr1200⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr1200⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 449 ⟨by norm_num, by norm_num, pr448, pr450, Or.inr pr760⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr1170⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inr pr1134⟩
  · exact pos _ 127 ⟨by norm_num, by norm_num, pr126, pr128, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr1184⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr1200⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 1217 ⟨by norm_num, by norm_num, pr1216, pr1218, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 461 ⟨by norm_num, by norm_num, pr460, pr462, Or.inr pr760⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inr pr1144⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr1184⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 859 ⟨by norm_num, by norm_num, pr858, pr860, Or.inr pr368⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr1200⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr1200⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 1231 ⟨by norm_num, by norm_num, pr1230, pr1232, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 199 ⟨by norm_num, by norm_num, pr198, pr200, Or.inr pr1036⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 127 ⟨by norm_num, by norm_num, pr126, pr128, Or.inr pr1110⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 919 ⟨by norm_num, by norm_num, pr918, pr920, Or.inr pr320⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr1200⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 811 ⟨by norm_num, by norm_num, pr810, pr812, Or.inr pr432⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr1242⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr1242⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr1242⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 811 ⟨by norm_num, by norm_num, pr810, pr812, Or.inr pr440⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 461 ⟨by norm_num, by norm_num, pr460, pr462, Or.inr pr792⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 463 ⟨by norm_num, by norm_num, pr462, pr464, Or.inr pr792⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr1254⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr1254⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr1254⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inr pr1184⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 1217 ⟨by norm_num, by norm_num, pr1216, pr1218, Or.inr pr48⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 307 ⟨by norm_num, by norm_num, pr306, pr308, Or.inr pr960⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 449 ⟨by norm_num, by norm_num, pr448, pr450, Or.inr pr820⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr1254⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr1254⟩
  · exact pos _ 307 ⟨by norm_num, by norm_num, pr306, pr308, Or.inl (by norm_num)⟩
  · exact pos _ 463 ⟨by norm_num, by norm_num, pr462, pr464, Or.inr pr812⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 197 ⟨by norm_num, by norm_num, pr196, pr198, Or.inr pr1080⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inr pr1200⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 461 ⟨by norm_num, by norm_num, pr460, pr462, Or.inr pr820⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr1254⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr1254⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 919 ⟨by norm_num, by norm_num, pr918, pr920, Or.inr pr368⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 89 ⟨by norm_num, by norm_num, pr88, pr90, Or.inr pr1200⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 1289 ⟨by norm_num, by norm_num, pr1288, pr1290, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr1290⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr1290⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr1290⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 859 ⟨by norm_num, by norm_num, pr858, pr860, Or.inr pr440⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 461 ⟨by norm_num, by norm_num, pr460, pr462, Or.inr pr840⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 1301 ⟨by norm_num, by norm_num, pr1300, pr1302, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr1302⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr1302⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr1302⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 127 ⟨by norm_num, by norm_num, pr126, pr128, Or.inr pr1184⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 521 ⟨by norm_num, by norm_num, pr520, pr522, Or.inr pr792⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 727 ⟨by norm_num, by norm_num, pr726, pr728, Or.inr pr588⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 1217 ⟨by norm_num, by norm_num, pr1216, pr1218, Or.inr pr100⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr1302⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr1302⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr1320⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr1320⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr1320⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 449 ⟨by norm_num, by norm_num, pr448, pr450, Or.inr pr880⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr1302⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr1302⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 271 ⟨by norm_num, by norm_num, pr270, pr272, Or.inr pr1064⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr1320⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr1320⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 197 ⟨by norm_num, by norm_num, pr196, pr198, Or.inr pr1144⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr1302⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 463 ⟨by norm_num, by norm_num, pr462, pr464, Or.inr pr882⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 727 ⟨by norm_num, by norm_num, pr726, pr728, Or.inr pr620⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr1320⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr1320⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr1350⟩

theorem c9 : ∀ n : ℕ, 1354 ≤ n → n ≤ 1503 → 0 < a n := by
  intro n hlo hhi
  interval_cases n
  · exact pos _ 701 ⟨by norm_num, by norm_num, pr700, pr702, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr1350⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr1350⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inl (by norm_num)⟩
  · exact pos _ 919 ⟨by norm_num, by norm_num, pr918, pr920, Or.inr pr440⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr1320⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inl (by norm_num)⟩
  · exact pos _ 463 ⟨by norm_num, by norm_num, pr462, pr464, Or.inr pr900⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr1360⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr1360⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr1350⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 307 ⟨by norm_num, by norm_num, pr306, pr308, Or.inr pr1064⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 461 ⟨by norm_num, by norm_num, pr460, pr462, Or.inr pr912⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 463 ⟨by norm_num, by norm_num, pr462, pr464, Or.inr pr912⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr1360⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr1360⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr1350⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inl (by norm_num)⟩
  · exact pos _ 199 ⟨by norm_num, by norm_num, pr198, pr200, Or.inr pr1184⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 1217 ⟨by norm_num, by norm_num, pr1216, pr1218, Or.inr pr168⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 307 ⟨by norm_num, by norm_num, pr306, pr308, Or.inr pr1080⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr1360⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr1360⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 463 ⟨by norm_num, by norm_num, pr462, pr464, Or.inr pr930⟩
  · exact pos _ 271 ⟨by norm_num, by norm_num, pr270, pr272, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr1392⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr1392⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr1392⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr1360⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 521 ⟨by norm_num, by norm_num, pr520, pr522, Or.inr pr882⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 271 ⟨by norm_num, by norm_num, pr270, pr272, Or.inr pr1134⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 727 ⟨by norm_num, by norm_num, pr726, pr728, Or.inr pr680⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr1392⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩
  · exact pos _ 1409 ⟨by norm_num, by norm_num, pr1408, pr1410, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 1301 ⟨by norm_num, by norm_num, pr1300, pr1302, Or.inr pr112⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 271 ⟨by norm_num, by norm_num, pr270, pr272, Or.inr pr1144⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 127 ⟨by norm_num, by norm_num, pr126, pr128, Or.inr pr1290⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr1416⟩
  · exact pos _ 197 ⟨by norm_num, by norm_num, pr196, pr198, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr1416⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr1416⟩
  · exact pos _ 127 ⟨by norm_num, by norm_num, pr126, pr128, Or.inl (by norm_num)⟩
  · exact pos _ 929 ⟨by norm_num, by norm_num, pr928, pr930, Or.inr pr496⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 1217 ⟨by norm_num, by norm_num, pr1216, pr1218, Or.inr pr210⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inr pr1350⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 811 ⟨by norm_num, by norm_num, pr810, pr812, Or.inr pr620⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr1416⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr1416⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 1217 ⟨by norm_num, by norm_num, pr1216, pr1218, Or.inr pr220⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inr pr1360⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 199 ⟨by norm_num, by norm_num, pr198, pr200, Or.inr pr1242⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 379 ⟨by norm_num, by norm_num, pr378, pr380, Or.inr pr1064⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr1416⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr1416⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 89 ⟨by norm_num, by norm_num, pr88, pr90, Or.inr pr1360⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 197 ⟨by norm_num, by norm_num, pr196, pr198, Or.inr pr1254⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 199 ⟨by norm_num, by norm_num, pr198, pr200, Or.inr pr1254⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 271 ⟨by norm_num, by norm_num, pr270, pr272, Or.inr pr1184⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr1416⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 307 ⟨by norm_num, by norm_num, pr306, pr308, Or.inr pr1152⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 461 ⟨by norm_num, by norm_num, pr460, pr462, Or.inr pr1000⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 463 ⟨by norm_num, by norm_num, pr462, pr464, Or.inr pr1000⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr1458⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr1464⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr1464⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr1464⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 1471 ⟨by norm_num, by norm_num, pr1470, pr1472, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr1458⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr1458⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 859 ⟨by norm_num, by norm_num, pr858, pr860, Or.inr pr620⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr1464⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩
  · exact pos _ 1481 ⟨by norm_num, by norm_num, pr1480, pr1482, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 1483 ⟨by norm_num, by norm_num, pr1482, pr1484, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr1458⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr1458⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 307 ⟨by norm_num, by norm_num, pr306, pr308, Or.inr pr1184⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr1464⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr1464⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 461 ⟨by norm_num, by norm_num, pr460, pr462, Or.inr pr1036⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr1458⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 199 ⟨by norm_num, by norm_num, pr198, pr200, Or.inr pr1302⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 1231 ⟨by norm_num, by norm_num, pr1230, pr1232, Or.inr pr272⟩

theorem c10 : ∀ n : ℕ, 1504 ≤ n → n ≤ 1653 → 0 < a n := by
  intro n hlo hhi
  interval_cases n
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr1464⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 307 ⟨by norm_num, by norm_num, pr306, pr308, Or.inr pr1200⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 1289 ⟨by norm_num, by norm_num, pr1288, pr1290, Or.inr pr220⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 461 ⟨by norm_num, by norm_num, pr460, pr462, Or.inr pr1050⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 271 ⟨by norm_num, by norm_num, pr270, pr272, Or.inr pr1242⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 1483 ⟨by norm_num, by norm_num, pr1482, pr1484, Or.inr pr32⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 197 ⟨by norm_num, by norm_num, pr196, pr198, Or.inr pr1320⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 127 ⟨by norm_num, by norm_num, pr126, pr128, Or.inr pr1392⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inl (by norm_num)⟩
  · exact pos _ 521 ⟨by norm_num, by norm_num, pr520, pr522, Or.inr pr1000⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩
  · exact pos _ 379 ⟨by norm_num, by norm_num, pr378, pr380, Or.inr pr1144⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inl (by norm_num)⟩
  · exact pos _ 271 ⟨by norm_num, by norm_num, pr270, pr272, Or.inr pr1254⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 463 ⟨by norm_num, by norm_num, pr462, pr464, Or.inr pr1064⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 449 ⟨by norm_num, by norm_num, pr448, pr450, Or.inr pr1080⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 379 ⟨by norm_num, by norm_num, pr378, pr380, Or.inr pr1152⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr1530⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr1530⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr1530⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 727 ⟨by norm_num, by norm_num, pr726, pr728, Or.inr pr812⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 461 ⟨by norm_num, by norm_num, pr460, pr462, Or.inr pr1080⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inr pr1464⟩
  · exact pos _ 307 ⟨by norm_num, by norm_num, pr306, pr308, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr1540⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr1540⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr1530⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 1231 ⟨by norm_num, by norm_num, pr1230, pr1232, Or.inr pr320⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 89 ⟨by norm_num, by norm_num, pr88, pr90, Or.inr pr1464⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 967 ⟨by norm_num, by norm_num, pr966, pr968, Or.inr pr588⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr1540⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr1540⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr1530⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 379 ⟨by norm_num, by norm_num, pr378, pr380, Or.inr pr1184⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 1301 ⟨by norm_num, by norm_num, pr1300, pr1302, Or.inr pr264⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 727 ⟨by norm_num, by norm_num, pr726, pr728, Or.inr pr840⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 1567 ⟨by norm_num, by norm_num, pr1566, pr1568, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr1540⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 271 ⟨by norm_num, by norm_num, pr270, pr272, Or.inr pr1302⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 1567 ⟨by norm_num, by norm_num, pr1566, pr1568, Or.inr pr8⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 1217 ⟨by norm_num, by norm_num, pr1216, pr1218, Or.inr pr360⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 379 ⟨by norm_num, by norm_num, pr378, pr380, Or.inr pr1200⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr1540⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 449 ⟨by norm_num, by norm_num, pr448, pr450, Or.inr pr1134⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 127 ⟨by norm_num, by norm_num, pr126, pr128, Or.inr pr1458⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 859 ⟨by norm_num, by norm_num, pr858, pr860, Or.inr pr728⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 197 ⟨by norm_num, by norm_num, pr196, pr198, Or.inr pr1392⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 127 ⟨by norm_num, by norm_num, pr126, pr128, Or.inr pr1464⟩
  · exact pos _ 271 ⟨by norm_num, by norm_num, pr270, pr272, Or.inl (by norm_num)⟩
  · exact pos _ 449 ⟨by norm_num, by norm_num, pr448, pr450, Or.inr pr1144⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inl (by norm_num)⟩
  · exact pos _ 461 ⟨by norm_num, by norm_num, pr460, pr462, Or.inr pr1134⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 307 ⟨by norm_num, by norm_num, pr306, pr308, Or.inr pr1290⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 919 ⟨by norm_num, by norm_num, pr918, pr920, Or.inr pr680⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 449 ⟨by norm_num, by norm_num, pr448, pr450, Or.inr pr1152⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 811 ⟨by norm_num, by norm_num, pr810, pr812, Or.inr pr792⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 461 ⟨by norm_num, by norm_num, pr460, pr462, Or.inr pr1144⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 463 ⟨by norm_num, by norm_num, pr462, pr464, Or.inr pr1144⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inr pr1530⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 991 ⟨by norm_num, by norm_num, pr990, pr992, Or.inr pr620⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 197 ⟨by norm_num, by norm_num, pr196, pr198, Or.inr pr1416⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 199 ⟨by norm_num, by norm_num, pr198, pr200, Or.inr pr1416⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 1217 ⟨by norm_num, by norm_num, pr1216, pr1218, Or.inr pr400⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inr pr1540⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 271 ⟨by norm_num, by norm_num, pr270, pr272, Or.inr pr1350⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 811 ⟨by norm_num, by norm_num, pr810, pr812, Or.inr pr812⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 1217 ⟨by norm_num, by norm_num, pr1216, pr1218, Or.inr pr408⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 307 ⟨by norm_num, by norm_num, pr306, pr308, Or.inr pr1320⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 89 ⟨by norm_num, by norm_num, pr88, pr90, Or.inr pr1540⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 271 ⟨by norm_num, by norm_num, pr270, pr272, Or.inr pr1360⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 379 ⟨by norm_num, by norm_num, pr378, pr380, Or.inr pr1254⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr1632⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr1632⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr1632⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 881 ⟨by norm_num, by norm_num, pr880, pr882, Or.inr pr760⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 929 ⟨by norm_num, by norm_num, pr928, pr930, Or.inr pr714⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 461 ⟨by norm_num, by norm_num, pr460, pr462, Or.inr pr1184⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 463 ⟨by norm_num, by norm_num, pr462, pr464, Or.inr pr1184⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr1632⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr1632⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr1650⟩

theorem c11 : ∀ n : ℕ, 1654 ≤ n → n ≤ 1803 → 0 < a n := by
  intro n hlo hhi
  interval_cases n
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr1650⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr1650⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr1656⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr1656⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr1656⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 521 ⟨by norm_num, by norm_num, pr520, pr522, Or.inr pr1144⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr1650⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr1650⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 859 ⟨by norm_num, by norm_num, pr858, pr860, Or.inr pr812⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr1656⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr1656⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr1674⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr1674⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr1674⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 1483 ⟨by norm_num, by norm_num, pr1482, pr1484, Or.inr pr200⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr1656⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr1656⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 929 ⟨by norm_num, by norm_num, pr928, pr930, Or.inr pr760⟩
  · exact pos _ 89 ⟨by norm_num, by norm_num, pr88, pr90, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr1674⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr1674⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inl (by norm_num)⟩
  · exact pos _ 967 ⟨by norm_num, by norm_num, pr966, pr968, Or.inr pr728⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr1656⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 307 ⟨by norm_num, by norm_num, pr306, pr308, Or.inr pr1392⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 701 ⟨by norm_num, by norm_num, pr700, pr702, Or.inr pr1000⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr1674⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr1674⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr1700⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inl (by norm_num)⟩
  · exact pos _ 1289 ⟨by norm_num, by norm_num, pr1288, pr1290, Or.inr pr420⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inr pr1632⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 1217 ⟨by norm_num, by norm_num, pr1216, pr1218, Or.inr pr496⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr1674⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr1700⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr1700⟩
  · exact pos _ 197 ⟨by norm_num, by norm_num, pr196, pr198, Or.inl (by norm_num)⟩
  · exact pos _ 89 ⟨by norm_num, by norm_num, pr88, pr90, Or.inr pr1632⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩
  · exact pos _ 1721 ⟨by norm_num, by norm_num, pr1720, pr1722, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr1722⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr1722⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr1722⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr1700⟩
  · exact pos _ 449 ⟨by norm_num, by norm_num, pr448, pr450, Or.inl (by norm_num)⟩
  · exact pos _ 1301 ⟨by norm_num, by norm_num, pr1300, pr1302, Or.inr pr432⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inl (by norm_num)⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inr pr1656⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 197 ⟨by norm_num, by norm_num, pr196, pr198, Or.inr pr1540⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr1722⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr1722⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 1471 ⟨by norm_num, by norm_num, pr1470, pr1472, Or.inr pr272⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 89 ⟨by norm_num, by norm_num, pr88, pr90, Or.inr pr1656⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 727 ⟨by norm_num, by norm_num, pr726, pr728, Or.inr pr1020⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 929 ⟨by norm_num, by norm_num, pr928, pr930, Or.inr pr820⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr1722⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr1722⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 1483 ⟨by norm_num, by norm_num, pr1482, pr1484, Or.inr pr272⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr1740⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr1740⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 881 ⟨by norm_num, by norm_num, pr880, pr882, Or.inr pr880⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr1722⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 307 ⟨by norm_num, by norm_num, pr306, pr308, Or.inr pr1458⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 1567 ⟨by norm_num, by norm_num, pr1566, pr1568, Or.inr pr200⟩
  · exact pos _ 197 ⟨by norm_num, by norm_num, pr196, pr198, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr1740⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr1740⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr1770⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr1770⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr1770⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inr pr1700⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr1740⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 127 ⟨by norm_num, by norm_num, pr126, pr128, Or.inr pr1656⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 1289 ⟨by norm_num, by norm_num, pr1288, pr1290, Or.inr pr496⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr1770⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr1770⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 727 ⟨by norm_num, by norm_num, pr726, pr728, Or.inr pr1064⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 881 ⟨by norm_num, by norm_num, pr880, pr882, Or.inr pr912⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 379 ⟨by norm_num, by norm_num, pr378, pr380, Or.inr pr1416⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 1301 ⟨by norm_num, by norm_num, pr1300, pr1302, Or.inr pr496⟩
  · exact pos _ 89 ⟨by norm_num, by norm_num, pr88, pr90, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr1770⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr1770⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 991 ⟨by norm_num, by norm_num, pr990, pr992, Or.inr pr812⟩

theorem c12 : ∀ n : ℕ, 1804 ≤ n → n ≤ 1953 → 0 < a n := by
  intro n hlo hhi
  interval_cases n
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 1217 ⟨by norm_num, by norm_num, pr1216, pr1218, Or.inr pr588⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 727 ⟨by norm_num, by norm_num, pr726, pr728, Or.inr pr1080⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 449 ⟨by norm_num, by norm_num, pr448, pr450, Or.inr pr1360⟩
  · exact pos _ 89 ⟨by norm_num, by norm_num, pr88, pr90, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr1770⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩
  · exact pos _ 463 ⟨by norm_num, by norm_num, pr462, pr464, Or.inr pr1350⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inr pr1736⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 1217 ⟨by norm_num, by norm_num, pr1216, pr1218, Or.inr pr600⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inr pr1740⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 461 ⟨by norm_num, by norm_num, pr460, pr462, Or.inr pr1360⟩
  · exact pos _ 89 ⟨by norm_num, by norm_num, pr88, pr90, Or.inl (by norm_num)⟩
  · exact pos _ 463 ⟨by norm_num, by norm_num, pr462, pr464, Or.inr pr1360⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inl (by norm_num)⟩
  · exact pos _ 89 ⟨by norm_num, by norm_num, pr88, pr90, Or.inr pr1736⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 127 ⟨by norm_num, by norm_num, pr126, pr128, Or.inr pr1700⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 89 ⟨by norm_num, by norm_num, pr88, pr90, Or.inr pr1740⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 199 ⟨by norm_num, by norm_num, pr198, pr200, Or.inr pr1632⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inl (by norm_num)⟩
  · exact pos _ 1721 ⟨by norm_num, by norm_num, pr1720, pr1722, Or.inr pr112⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 701 ⟨by norm_num, by norm_num, pr700, pr702, Or.inr pr1134⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 307 ⟨by norm_num, by norm_num, pr306, pr308, Or.inr pr1530⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 1471 ⟨by norm_num, by norm_num, pr1470, pr1472, Or.inr pr368⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 449 ⟨by norm_num, by norm_num, pr448, pr450, Or.inr pr1392⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 379 ⟨by norm_num, by norm_num, pr378, pr380, Or.inr pr1464⟩
  · exact pos _ 463 ⟨by norm_num, by norm_num, pr462, pr464, Or.inl (by norm_num)⟩
  · exact pos _ 701 ⟨by norm_num, by norm_num, pr700, pr702, Or.inr pr1144⟩
  · exact pos _ 1289 ⟨by norm_num, by norm_num, pr1288, pr1290, Or.inl (by norm_num)⟩
  · exact pos _ 197 ⟨by norm_num, by norm_num, pr196, pr198, Or.inr pr1650⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inr pr1770⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 1231 ⟨by norm_num, by norm_num, pr1230, pr1232, Or.inr pr620⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 197 ⟨by norm_num, by norm_num, pr196, pr198, Or.inr pr1656⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 199 ⟨by norm_num, by norm_num, pr198, pr200, Or.inr pr1656⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inl (by norm_num)⟩
  · exact pos _ 1217 ⟨by norm_num, by norm_num, pr1216, pr1218, Or.inr pr640⟩
  · exact pos _ 449 ⟨by norm_num, by norm_num, pr448, pr450, Or.inl (by norm_num)⟩
  · exact pos _ 89 ⟨by norm_num, by norm_num, pr88, pr90, Or.inr pr1770⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩
  · exact pos _ 727 ⟨by norm_num, by norm_num, pr726, pr728, Or.inr pr1134⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inl (by norm_num)⟩
  · exact pos _ 127 ⟨by norm_num, by norm_num, pr126, pr128, Or.inr pr1736⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 449 ⟨by norm_num, by norm_num, pr448, pr450, Or.inr pr1416⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 127 ⟨by norm_num, by norm_num, pr126, pr128, Or.inr pr1740⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr1840⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr1840⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 199 ⟨by norm_num, by norm_num, pr198, pr200, Or.inr pr1674⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 811 ⟨by norm_num, by norm_num, pr810, pr812, Or.inr pr1064⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 461 ⟨by norm_num, by norm_num, pr460, pr462, Or.inr pr1416⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 463 ⟨by norm_num, by norm_num, pr462, pr464, Or.inr pr1416⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr1840⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 1483 ⟨by norm_num, by norm_num, pr1482, pr1484, Or.inr pr400⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 701 ⟨by norm_num, by norm_num, pr700, pr702, Or.inr pr1184⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 1567 ⟨by norm_num, by norm_num, pr1566, pr1568, Or.inr pr320⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 929 ⟨by norm_num, by norm_num, pr928, pr930, Or.inr pr960⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 1889 ⟨by norm_num, by norm_num, pr1888, pr1890, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr1890⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr1890⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr1890⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 199 ⟨by norm_num, by norm_num, pr198, pr200, Or.inr pr1700⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩
  · exact pos _ 701 ⟨by norm_num, by norm_num, pr700, pr702, Or.inr pr1200⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩
  · exact pos _ 271 ⟨by norm_num, by norm_num, pr270, pr272, Or.inr pr1632⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 1409 ⟨by norm_num, by norm_num, pr1408, pr1410, Or.inr pr496⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr1890⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr1890⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 727 ⟨by norm_num, by norm_num, pr726, pr728, Or.inr pr1184⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 449 ⟨by norm_num, by norm_num, pr448, pr450, Or.inr pr1464⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 1483 ⟨by norm_num, by norm_num, pr1482, pr1484, Or.inr pr432⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 881 ⟨by norm_num, by norm_num, pr880, pr882, Or.inr pr1036⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr1890⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr1890⟩
  · exact pos _ 199 ⟨by norm_num, by norm_num, pr198, pr200, Or.inl (by norm_num)⟩
  · exact pos _ 859 ⟨by norm_num, by norm_num, pr858, pr860, Or.inr pr1064⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 461 ⟨by norm_num, by norm_num, pr460, pr462, Or.inr pr1464⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 271 ⟨by norm_num, by norm_num, pr270, pr272, Or.inr pr1656⟩
  · exact pos _ 127 ⟨by norm_num, by norm_num, pr126, pr128, Or.inl (by norm_num)⟩
  · exact pos _ 89 ⟨by norm_num, by norm_num, pr88, pr90, Or.inr pr1840⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr1890⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 197 ⟨by norm_num, by norm_num, pr196, pr198, Or.inr pr1736⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 199 ⟨by norm_num, by norm_num, pr198, pr200, Or.inr pr1736⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 197 ⟨by norm_num, by norm_num, pr196, pr198, Or.inr pr1740⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 199 ⟨by norm_num, by norm_num, pr198, pr200, Or.inr pr1740⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 1301 ⟨by norm_num, by norm_num, pr1300, pr1302, Or.inr pr640⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩
  · exact pos _ 701 ⟨by norm_num, by norm_num, pr700, pr702, Or.inr pr1242⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inl (by norm_num)⟩
  · exact pos _ 271 ⟨by norm_num, by norm_num, pr270, pr272, Or.inr pr1674⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr1944⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr1944⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr1944⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 1951 ⟨by norm_num, by norm_num, pr1950, pr1952, Or.inl (by norm_num)⟩

theorem c13 : ∀ n : ℕ, 1954 ≤ n → n ≤ 2103 → 0 < a n := by
  intro n hlo hhi
  interval_cases n
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 701 ⟨by norm_num, by norm_num, pr700, pr702, Or.inr pr1254⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 307 ⟨by norm_num, by norm_num, pr306, pr308, Or.inr pr1650⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 1231 ⟨by norm_num, by norm_num, pr1230, pr1232, Or.inr pr728⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr1944⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr1944⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inl (by norm_num)⟩
  · exact pos _ 929 ⟨by norm_num, by norm_num, pr928, pr930, Or.inr pr1036⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 127 ⟨by norm_num, by norm_num, pr126, pr128, Or.inr pr1840⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inr pr1890⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 271 ⟨by norm_num, by norm_num, pr270, pr272, Or.inr pr1700⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr1944⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr1944⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 1217 ⟨by norm_num, by norm_num, pr1216, pr1218, Or.inr pr760⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 89 ⟨by norm_num, by norm_num, pr88, pr90, Or.inr pr1890⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 307 ⟨by norm_num, by norm_num, pr306, pr308, Or.inr pr1674⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 919 ⟨by norm_num, by norm_num, pr918, pr920, Or.inr pr1064⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr1944⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 967 ⟨by norm_num, by norm_num, pr966, pr968, Or.inr pr1020⟩
  · exact pos _ 127 ⟨by norm_num, by norm_num, pr126, pr128, Or.inl (by norm_num)⟩
  · exact pos _ 449 ⟨by norm_num, by norm_num, pr448, pr450, Or.inr pr1540⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 461 ⟨by norm_num, by norm_num, pr460, pr462, Or.inr pr1530⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 271 ⟨by norm_num, by norm_num, pr270, pr272, Or.inr pr1722⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 811 ⟨by norm_num, by norm_num, pr810, pr812, Or.inr pr1184⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 1409 ⟨by norm_num, by norm_num, pr1408, pr1410, Or.inr pr588⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 919 ⟨by norm_num, by norm_num, pr918, pr920, Or.inr pr1080⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 1999 ⟨by norm_num, by norm_num, pr1998, pr2000, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 463 ⟨by norm_num, by norm_num, pr462, pr464, Or.inr pr1540⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 1951 ⟨by norm_num, by norm_num, pr1950, pr1952, Or.inr pr54⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 271 ⟨by norm_num, by norm_num, pr270, pr272, Or.inr pr1736⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 929 ⟨by norm_num, by norm_num, pr928, pr930, Or.inr pr1080⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 271 ⟨by norm_num, by norm_num, pr270, pr272, Or.inr pr1740⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr2010⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr2010⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr2010⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 1999 ⟨by norm_num, by norm_num, pr1998, pr2000, Or.inr pr20⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 701 ⟨by norm_num, by norm_num, pr700, pr702, Or.inr pr1320⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inr pr1944⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 881 ⟨by norm_num, by norm_num, pr880, pr882, Or.inr pr1144⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr2010⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr2010⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 967 ⟨by norm_num, by norm_num, pr966, pr968, Or.inr pr1064⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 89 ⟨by norm_num, by norm_num, pr88, pr90, Or.inr pr1944⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 379 ⟨by norm_num, by norm_num, pr378, pr380, Or.inr pr1656⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 197 ⟨by norm_num, by norm_num, pr196, pr198, Or.inr pr1840⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr2010⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr2010⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 307 ⟨by norm_num, by norm_num, pr306, pr308, Or.inr pr1736⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr2040⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr2040⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 1289 ⟨by norm_num, by norm_num, pr1288, pr1290, Or.inr pr760⟩
  · exact pos _ 449 ⟨by norm_num, by norm_num, pr448, pr450, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr2010⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inl (by norm_num)⟩
  · exact pos _ 379 ⟨by norm_num, by norm_num, pr378, pr380, Or.inr pr1674⟩
  · exact pos _ 271 ⟨by norm_num, by norm_num, pr270, pr272, Or.inl (by norm_num)⟩
  · exact pos _ 991 ⟨by norm_num, by norm_num, pr990, pr992, Or.inr pr1064⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr2040⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr2040⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 521 ⟨by norm_num, by norm_num, pr520, pr522, Or.inr pr1540⟩
  · exact pos _ 89 ⟨by norm_num, by norm_num, pr88, pr90, Or.inl (by norm_num)⟩
  · exact pos _ 919 ⟨by norm_num, by norm_num, pr918, pr920, Or.inr pr1144⟩
  · exact pos _ 197 ⟨by norm_num, by norm_num, pr196, pr198, Or.inl (by norm_num)⟩
  · exact pos _ 811 ⟨by norm_num, by norm_num, pr810, pr812, Or.inr pr1254⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr2064⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr2064⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr2064⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 929 ⟨by norm_num, by norm_num, pr928, pr930, Or.inr pr1144⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr2072⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr2072⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr2072⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr2064⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr2064⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr2080⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr2080⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr2072⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr2072⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr2064⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr2064⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr2080⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr2080⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr2072⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr2072⟩

theorem c14 : ∀ n : ℕ, 2104 ≤ n → n ≤ 2253 → 0 < a n := by
  intro n hlo hhi
  interval_cases n
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr2064⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr2100⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr2080⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr2080⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr2072⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 379 ⟨by norm_num, by norm_num, pr378, pr380, Or.inr pr1736⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr2100⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr2100⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr2080⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inl (by norm_num)⟩
  · exact pos _ 449 ⟨by norm_num, by norm_num, pr448, pr450, Or.inr pr1674⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inl (by norm_num)⟩
  · exact pos _ 991 ⟨by norm_num, by norm_num, pr990, pr992, Or.inr pr1134⟩
  · exact pos _ 127 ⟨by norm_num, by norm_num, pr126, pr128, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr2124⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr2124⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 2129 ⟨by norm_num, by norm_num, pr2128, pr2130, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr2130⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr2130⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr2130⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr2120⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr2124⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr2124⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr2142⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr2142⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr2142⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr2120⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr2124⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr2124⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr2128⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr2142⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr2142⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 463 ⟨by norm_num, by norm_num, pr462, pr464, Or.inr pr1700⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr2124⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 127 ⟨by norm_num, by norm_num, pr126, pr128, Or.inr pr2040⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr2128⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr2142⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr2142⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inl (by norm_num)⟩
  · exact pos _ 991 ⟨by norm_num, by norm_num, pr990, pr992, Or.inr pr1184⟩
  · exact pos _ 89 ⟨by norm_num, by norm_num, pr88, pr90, Or.inl (by norm_num)⟩
  · exact pos _ 521 ⟨by norm_num, by norm_num, pr520, pr522, Or.inr pr1656⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inr pr2100⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 1301 ⟨by norm_num, by norm_num, pr1300, pr1302, Or.inr pr880⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr2142⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 449 ⟨by norm_num, by norm_num, pr448, pr450, Or.inr pr1736⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 1567 ⟨by norm_num, by norm_num, pr1566, pr1568, Or.inr pr620⟩
  · exact pos _ 89 ⟨by norm_num, by norm_num, pr88, pr90, Or.inl (by norm_num)⟩
  · exact pos _ 89 ⟨by norm_num, by norm_num, pr88, pr90, Or.inr pr2100⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩
  · exact pos _ 127 ⟨by norm_num, by norm_num, pr126, pr128, Or.inr pr2064⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr2190⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr2190⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr2190⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inr pr2120⟩
  · exact pos _ 89 ⟨by norm_num, by norm_num, pr88, pr90, Or.inl (by norm_num)⟩
  · exact pos _ 461 ⟨by norm_num, by norm_num, pr460, pr462, Or.inr pr1740⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inl (by norm_num)⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inr pr2124⟩
  · exact pos _ 271 ⟨by norm_num, by norm_num, pr270, pr272, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr2200⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr2200⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr2190⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 1483 ⟨by norm_num, by norm_num, pr1482, pr1484, Or.inr pr728⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 89 ⟨by norm_num, by norm_num, pr88, pr90, Or.inr pr2124⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 271 ⟨by norm_num, by norm_num, pr270, pr272, Or.inr pr1944⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr2200⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr2200⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr2190⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 1951 ⟨by norm_num, by norm_num, pr1950, pr1952, Or.inr pr272⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr2220⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr2220⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr2200⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr2200⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 463 ⟨by norm_num, by norm_num, pr462, pr464, Or.inr pr1770⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr2232⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr2232⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr2232⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr2200⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 521 ⟨by norm_num, by norm_num, pr520, pr522, Or.inr pr1722⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 991 ⟨by norm_num, by norm_num, pr990, pr992, Or.inr pr1254⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 127 ⟨by norm_num, by norm_num, pr126, pr128, Or.inr pr2120⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr2232⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr2232⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inl (by norm_num)⟩
  · exact pos _ 1217 ⟨by norm_num, by norm_num, pr1216, pr1218, Or.inr pr1036⟩

theorem c15 : ∀ n : ℕ, 2254 ≤ n → n ≤ 2403 → 0 < a n := by
  intro n hlo hhi
  interval_cases n
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 127 ⟨by norm_num, by norm_num, pr126, pr128, Or.inr pr2128⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 127 ⟨by norm_num, by norm_num, pr126, pr128, Or.inr pr2130⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr2256⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr2256⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr2256⟩
  · exact pos _ 127 ⟨by norm_num, by norm_num, pr126, pr128, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr2262⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr2262⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr2262⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 199 ⟨by norm_num, by norm_num, pr198, pr200, Or.inr pr2072⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr2256⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr2256⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 197 ⟨by norm_num, by norm_num, pr196, pr198, Or.inr pr2080⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr2262⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr2262⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inl (by norm_num)⟩
  · exact pos _ 1471 ⟨by norm_num, by norm_num, pr1470, pr1472, Or.inr pr812⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr2256⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr2256⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 89 ⟨by norm_num, by norm_num, pr88, pr90, Or.inr pr2200⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr2262⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr2262⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 1231 ⟨by norm_num, by norm_num, pr1230, pr1232, Or.inr pr1064⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr2256⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inr pr2220⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 461 ⟨by norm_num, by norm_num, pr460, pr462, Or.inr pr1840⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr2262⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr2300⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr2300⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inl (by norm_num)⟩
  · exact pos _ 89 ⟨by norm_num, by norm_num, pr88, pr90, Or.inr pr2220⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inr pr2232⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr2310⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr2310⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr2310⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr2300⟩
  · exact pos _ 449 ⟨by norm_num, by norm_num, pr448, pr450, Or.inl (by norm_num)⟩
  · exact pos _ 89 ⟨by norm_num, by norm_num, pr88, pr90, Or.inr pr2232⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩
  · exact pos _ 199 ⟨by norm_num, by norm_num, pr198, pr200, Or.inr pr2124⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inl (by norm_num)⟩
  · exact pos _ 197 ⟨by norm_num, by norm_num, pr196, pr198, Or.inr pr2128⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr2310⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr2310⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr2300⟩
  · exact pos _ 89 ⟨by norm_num, by norm_num, pr88, pr90, Or.inl (by norm_num)⟩
  · exact pos _ 701 ⟨by norm_num, by norm_num, pr700, pr702, Or.inr pr1632⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inl (by norm_num)⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inr pr2256⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 1301 ⟨by norm_num, by norm_num, pr1300, pr1302, Or.inr pr1036⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr2310⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr2310⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 271 ⟨by norm_num, by norm_num, pr270, pr272, Or.inr pr2072⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 89 ⟨by norm_num, by norm_num, pr88, pr90, Or.inr pr2256⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 127 ⟨by norm_num, by norm_num, pr126, pr128, Or.inr pr2220⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 2129 ⟨by norm_num, by norm_num, pr2128, pr2130, Or.inr pr220⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr2310⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 463 ⟨by norm_num, by norm_num, pr462, pr464, Or.inr pr1890⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr2352⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr2352⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr2352⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 521 ⟨by norm_num, by norm_num, pr520, pr522, Or.inr pr1840⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 1481 ⟨by norm_num, by norm_num, pr1480, pr1482, Or.inr pr882⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 1231 ⟨by norm_num, by norm_num, pr1230, pr1232, Or.inr pr1134⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 1999 ⟨by norm_num, by norm_num, pr1998, pr2000, Or.inr pr368⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr2352⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr2352⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr2368⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr2368⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 727 ⟨by norm_num, by norm_num, pr726, pr728, Or.inr pr1650⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inr pr2300⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr2352⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr2352⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr2368⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr2368⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inr pr2310⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 271 ⟨by norm_num, by norm_num, pr270, pr272, Or.inr pr2120⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr2352⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 2393 ⟨by norm_num, by norm_num, pr2392, pr2394, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr2368⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr2368⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 271 ⟨by norm_num, by norm_num, pr270, pr272, Or.inr pr2130⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr2400⟩

theorem c16 : ∀ n : ℕ, 2404 ≤ n → n ≤ 2553 → 0 < a n := by
  intro n hlo hhi
  interval_cases n
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr2400⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr2400⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr2368⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 521 ⟨by norm_num, by norm_num, pr520, pr522, Or.inr pr1890⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 271 ⟨by norm_num, by norm_num, pr270, pr272, Or.inr pr2142⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 1231 ⟨by norm_num, by norm_num, pr1230, pr1232, Or.inr pr1184⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr2400⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr2400⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 881 ⟨by norm_num, by norm_num, pr880, pr882, Or.inr pr1540⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 701 ⟨by norm_num, by norm_num, pr700, pr702, Or.inr pr1722⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 967 ⟨by norm_num, by norm_num, pr966, pr968, Or.inr pr1458⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 127 ⟨by norm_num, by norm_num, pr126, pr128, Or.inr pr2300⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr2400⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr2400⟩
  · exact pos _ 271 ⟨by norm_num, by norm_num, pr270, pr272, Or.inl (by norm_num)⟩
  · exact pos _ 1289 ⟨by norm_num, by norm_num, pr1288, pr1290, Or.inr pr1144⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 307 ⟨by norm_num, by norm_num, pr306, pr308, Or.inr pr2128⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 127 ⟨by norm_num, by norm_num, pr126, pr128, Or.inr pr2310⟩
  · exact pos _ 127 ⟨by norm_num, by norm_num, pr126, pr128, Or.inl (by norm_num)⟩
  · exact pos _ 1999 ⟨by norm_num, by norm_num, pr1998, pr2000, Or.inr pr440⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr2400⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 2441 ⟨by norm_num, by norm_num, pr2440, pr2442, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 1301 ⟨by norm_num, by norm_num, pr1300, pr1302, Or.inr pr1144⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inr pr2368⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 307 ⟨by norm_num, by norm_num, pr306, pr308, Or.inr pr2142⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 379 ⟨by norm_num, by norm_num, pr378, pr380, Or.inr pr2072⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 197 ⟨by norm_num, by norm_num, pr196, pr198, Or.inr pr2256⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 199 ⟨by norm_num, by norm_num, pr198, pr200, Or.inr pr2256⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 89 ⟨by norm_num, by norm_num, pr88, pr90, Or.inr pr2368⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 197 ⟨by norm_num, by norm_num, pr196, pr198, Or.inr pr2262⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 199 ⟨by norm_num, by norm_num, pr198, pr200, Or.inr pr2262⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 727 ⟨by norm_num, by norm_num, pr726, pr728, Or.inr pr1736⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 521 ⟨by norm_num, by norm_num, pr520, pr522, Or.inr pr1944⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 727 ⟨by norm_num, by norm_num, pr726, pr728, Or.inr pr1740⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inl (by norm_num)⟩
  · exact pos _ 929 ⟨by norm_num, by norm_num, pr928, pr930, Or.inr pr1540⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 271 ⟨by norm_num, by norm_num, pr270, pr272, Or.inr pr2200⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 463 ⟨by norm_num, by norm_num, pr462, pr464, Or.inr pr2010⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 811 ⟨by norm_num, by norm_num, pr810, pr812, Or.inr pr1664⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 1889 ⟨by norm_num, by norm_num, pr1888, pr1890, Or.inr pr588⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inr pr2400⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 1481 ⟨by norm_num, by norm_num, pr1480, pr1482, Or.inr pr1000⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 1483 ⟨by norm_num, by norm_num, pr1482, pr1484, Or.inr pr1000⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 811 ⟨by norm_num, by norm_num, pr810, pr812, Or.inr pr1674⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr2484⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr2484⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr2484⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 2393 ⟨by norm_num, by norm_num, pr2392, pr2394, Or.inr pr100⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 127 ⟨by norm_num, by norm_num, pr126, pr128, Or.inr pr2368⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 197 ⟨by norm_num, by norm_num, pr196, pr198, Or.inr pr2300⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inl (by norm_num)⟩
  · exact pos _ 199 ⟨by norm_num, by norm_num, pr198, pr200, Or.inr pr2300⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr2484⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr2484⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inl (by norm_num)⟩
  · exact pos _ 2393 ⟨by norm_num, by norm_num, pr2392, pr2394, Or.inr pr112⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 197 ⟨by norm_num, by norm_num, pr196, pr198, Or.inr pr2310⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 199 ⟨by norm_num, by norm_num, pr198, pr200, Or.inr pr2310⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 811 ⟨by norm_num, by norm_num, pr810, pr812, Or.inr pr1700⟩
  · exact pos _ 89 ⟨by norm_num, by norm_num, pr88, pr90, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr2484⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr2484⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inl (by norm_num)⟩
  · exact pos _ 1481 ⟨by norm_num, by norm_num, pr1480, pr1482, Or.inr pr1036⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inl (by norm_num)⟩
  · exact pos _ 1217 ⟨by norm_num, by norm_num, pr1216, pr1218, Or.inr pr1302⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 379 ⟨by norm_num, by norm_num, pr378, pr380, Or.inr pr2142⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 859 ⟨by norm_num, by norm_num, pr858, pr860, Or.inr pr1664⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr2484⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 127 ⟨by norm_num, by norm_num, pr126, pr128, Or.inr pr2400⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 449 ⟨by norm_num, by norm_num, pr448, pr450, Or.inr pr2080⟩
  · exact pos _ 89 ⟨by norm_num, by norm_num, pr88, pr90, Or.inl (by norm_num)⟩
  · exact pos _ 521 ⟨by norm_num, by norm_num, pr520, pr522, Or.inr pr2010⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩
  · exact pos _ 271 ⟨by norm_num, by norm_num, pr270, pr272, Or.inr pr2262⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 463 ⟨by norm_num, by norm_num, pr462, pr464, Or.inr pr2072⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 881 ⟨by norm_num, by norm_num, pr880, pr882, Or.inr pr1656⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 307 ⟨by norm_num, by norm_num, pr306, pr308, Or.inr pr2232⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 461 ⟨by norm_num, by norm_num, pr460, pr462, Or.inr pr2080⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 463 ⟨by norm_num, by norm_num, pr462, pr464, Or.inr pr2080⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 881 ⟨by norm_num, by norm_num, pr880, pr882, Or.inr pr1664⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 811 ⟨by norm_num, by norm_num, pr810, pr812, Or.inr pr1736⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 197 ⟨by norm_num, by norm_num, pr196, pr198, Or.inr pr2352⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 2549 ⟨by norm_num, by norm_num, pr2548, pr2550, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 2551 ⟨by norm_num, by norm_num, pr2550, pr2552, Or.inl (by norm_num)⟩

theorem c17 : ∀ n : ℕ, 2554 ≤ n → n ≤ 2703 → 0 < a n := by
  intro n hlo hhi
  interval_cases n
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 881 ⟨by norm_num, by norm_num, pr880, pr882, Or.inr pr1674⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 2549 ⟨by norm_num, by norm_num, pr2548, pr2550, Or.inr pr8⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 859 ⟨by norm_num, by norm_num, pr858, pr860, Or.inr pr1700⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 461 ⟨by norm_num, by norm_num, pr460, pr462, Or.inr pr2100⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inr pr2484⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 197 ⟨by norm_num, by norm_num, pr196, pr198, Or.inr pr2368⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 199 ⟨by norm_num, by norm_num, pr198, pr200, Or.inr pr2368⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 307 ⟨by norm_num, by norm_num, pr306, pr308, Or.inr pr2262⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 271 ⟨by norm_num, by norm_num, pr270, pr272, Or.inr pr2300⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩
  · exact pos _ 89 ⟨by norm_num, by norm_num, pr88, pr90, Or.inr pr2484⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 919 ⟨by norm_num, by norm_num, pr918, pr920, Or.inr pr1656⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 449 ⟨by norm_num, by norm_num, pr448, pr450, Or.inr pr2128⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩
  · exact pos _ 379 ⟨by norm_num, by norm_num, pr378, pr380, Or.inr pr2200⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩
  · exact pos _ 271 ⟨by norm_num, by norm_num, pr270, pr272, Or.inr pr2310⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 463 ⟨by norm_num, by norm_num, pr462, pr464, Or.inr pr2120⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 461 ⟨by norm_num, by norm_num, pr460, pr462, Or.inr pr2124⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 463 ⟨by norm_num, by norm_num, pr462, pr464, Or.inr pr2124⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inl (by norm_num)⟩
  · exact pos _ 461 ⟨by norm_num, by norm_num, pr460, pr462, Or.inr pr2128⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inl (by norm_num)⟩
  · exact pos _ 449 ⟨by norm_num, by norm_num, pr448, pr450, Or.inr pr2142⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inl (by norm_num)⟩
  · exact pos _ 463 ⟨by norm_num, by norm_num, pr462, pr464, Or.inr pr2130⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 859 ⟨by norm_num, by norm_num, pr858, pr860, Or.inr pr1736⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 197 ⟨by norm_num, by norm_num, pr196, pr198, Or.inr pr2400⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 199 ⟨by norm_num, by norm_num, pr198, pr200, Or.inr pr2400⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 521 ⟨by norm_num, by norm_num, pr520, pr522, Or.inr pr2080⟩
  · exact pos _ 449 ⟨by norm_num, by norm_num, pr448, pr450, Or.inl (by norm_num)⟩
  · exact pos _ 461 ⟨by norm_num, by norm_num, pr460, pr462, Or.inr pr2142⟩
  · exact pos _ 127 ⟨by norm_num, by norm_num, pr126, pr128, Or.inl (by norm_num)⟩
  · exact pos _ 463 ⟨by norm_num, by norm_num, pr462, pr464, Or.inr pr2142⟩
  · exact pos _ 463 ⟨by norm_num, by norm_num, pr462, pr464, Or.inl (by norm_num)⟩
  · exact pos _ 307 ⟨by norm_num, by norm_num, pr306, pr308, Or.inr pr2300⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 1217 ⟨by norm_num, by norm_num, pr1216, pr1218, Or.inr pr1392⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 127 ⟨by norm_num, by norm_num, pr126, pr128, Or.inr pr2484⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 2393 ⟨by norm_num, by norm_num, pr2392, pr2394, Or.inr pr220⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 1471 ⟨by norm_num, by norm_num, pr1470, pr1472, Or.inr pr1144⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 307 ⟨by norm_num, by norm_num, pr306, pr308, Or.inr pr2310⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inl (by norm_num)⟩
  · exact pos _ 919 ⟨by norm_num, by norm_num, pr918, pr920, Or.inr pr1700⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 521 ⟨by norm_num, by norm_num, pr520, pr522, Or.inr pr2100⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 271 ⟨by norm_num, by norm_num, pr270, pr272, Or.inr pr2352⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 1481 ⟨by norm_num, by norm_num, pr1480, pr1482, Or.inr pr1144⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 1483 ⟨by norm_num, by norm_num, pr1482, pr1484, Or.inr pr1144⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 859 ⟨by norm_num, by norm_num, pr858, pr860, Or.inr pr1770⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inl (by norm_num)⟩
  · exact pos _ 967 ⟨by norm_num, by norm_num, pr966, pr968, Or.inr pr1664⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inl (by norm_num)⟩
  · exact pos _ 1217 ⟨by norm_num, by norm_num, pr1216, pr1218, Or.inr pr1416⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 379 ⟨by norm_num, by norm_num, pr378, pr380, Or.inr pr2256⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr2632⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr2632⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 379 ⟨by norm_num, by norm_num, pr378, pr380, Or.inr pr2262⟩
  · exact pos _ 271 ⟨by norm_num, by norm_num, pr270, pr272, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr2640⟩
  · exact pos _ 197 ⟨by norm_num, by norm_num, pr196, pr198, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr2640⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr2640⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr2632⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr2632⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 463 ⟨by norm_num, by norm_num, pr462, pr464, Or.inr pr2190⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 919 ⟨by norm_num, by norm_num, pr918, pr920, Or.inr pr1736⟩
  · exact pos _ 197 ⟨by norm_num, by norm_num, pr196, pr198, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr2640⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr2640⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr2632⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr2632⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 929 ⟨by norm_num, by norm_num, pr928, pr930, Or.inr pr1736⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 967 ⟨by norm_num, by norm_num, pr966, pr968, Or.inr pr1700⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr2640⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr2640⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr2632⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 307 ⟨by norm_num, by norm_num, pr306, pr308, Or.inr pr2368⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 1567 ⟨by norm_num, by norm_num, pr1566, pr1568, Or.inr pr1110⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 379 ⟨by norm_num, by norm_num, pr378, pr380, Or.inr pr2300⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr2640⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 199 ⟨by norm_num, by norm_num, pr198, pr200, Or.inr pr2484⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr2680⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr2680⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 379 ⟨by norm_num, by norm_num, pr378, pr380, Or.inr pr2310⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 991 ⟨by norm_num, by norm_num, pr990, pr992, Or.inr pr1700⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 461 ⟨by norm_num, by norm_num, pr460, pr462, Or.inr pr2232⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 463 ⟨by norm_num, by norm_num, pr462, pr464, Or.inr pr2232⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr2680⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr2680⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 811 ⟨by norm_num, by norm_num, pr810, pr812, Or.inr pr1890⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 967 ⟨by norm_num, by norm_num, pr966, pr968, Or.inr pr1736⟩

theorem c18 : ∀ n : ℕ, 2704 ≤ n → n ≤ 2853 → 0 < a n := by
  intro n hlo hhi
  interval_cases n
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 449 ⟨by norm_num, by norm_num, pr448, pr450, Or.inr pr2256⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 307 ⟨by norm_num, by norm_num, pr306, pr308, Or.inr pr2400⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr2680⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr2680⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 991 ⟨by norm_num, by norm_num, pr990, pr992, Or.inr pr1722⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 307 ⟨by norm_num, by norm_num, pr306, pr308, Or.inr pr2408⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 461 ⟨by norm_num, by norm_num, pr460, pr462, Or.inr pr2256⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inr pr2640⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr2680⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 461 ⟨by norm_num, by norm_num, pr460, pr462, Or.inr pr2262⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 463 ⟨by norm_num, by norm_num, pr462, pr464, Or.inr pr2262⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 991 ⟨by norm_num, by norm_num, pr990, pr992, Or.inr pr1736⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 89 ⟨by norm_num, by norm_num, pr88, pr90, Or.inr pr2640⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 2729 ⟨by norm_num, by norm_num, pr2728, pr2730, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr2730⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr2730⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr2730⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr2736⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr2736⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr2736⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr2728⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr2730⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr2730⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 1567 ⟨by norm_num, by norm_num, pr1566, pr1568, Or.inr pr1184⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr2736⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 2753 ⟨by norm_num, by norm_num, pr2752, pr2754, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr2728⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr2730⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr2730⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inl (by norm_num)⟩
  · exact pos _ 463 ⟨by norm_num, by norm_num, pr462, pr464, Or.inr pr2300⟩
  · exact pos _ 521 ⟨by norm_num, by norm_num, pr520, pr522, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr2736⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr2736⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr2728⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr2730⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 463 ⟨by norm_num, by norm_num, pr462, pr464, Or.inr pr2310⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr2772⟩
  · exact pos _ 89 ⟨by norm_num, by norm_num, pr88, pr90, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr2772⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr2772⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 701 ⟨by norm_num, by norm_num, pr700, pr702, Or.inr pr2080⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 521 ⟨by norm_num, by norm_num, pr520, pr522, Or.inr pr2262⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 1483 ⟨by norm_num, by norm_num, pr1482, pr1484, Or.inr pr1302⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 379 ⟨by norm_num, by norm_num, pr378, pr380, Or.inr pr2408⟩
  · exact pos _ 89 ⟨by norm_num, by norm_num, pr88, pr90, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr2772⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr2772⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 2393 ⟨by norm_num, by norm_num, pr2392, pr2394, Or.inr pr400⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 2729 ⟨by norm_num, by norm_num, pr2728, pr2730, Or.inr pr66⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr2790⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 727 ⟨by norm_num, by norm_num, pr726, pr728, Or.inr pr2072⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr2772⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr2772⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr2800⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr2800⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr2790⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 1999 ⟨by norm_num, by norm_num, pr1998, pr2000, Or.inr pr812⟩
  · exact pos _ 461 ⟨by norm_num, by norm_num, pr460, pr462, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr2772⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inr pr2736⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr2800⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr2800⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr2790⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 2551 ⟨by norm_num, by norm_num, pr2550, pr2552, Or.inr pr272⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 89 ⟨by norm_num, by norm_num, pr88, pr90, Or.inr pr2736⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 727 ⟨by norm_num, by norm_num, pr726, pr728, Or.inr pr2100⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr2800⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr2800⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩
  · exact pos _ 1483 ⟨by norm_num, by norm_num, pr1482, pr1484, Or.inr pr1350⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr2832⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr2832⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr2832⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr2800⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 701 ⟨by norm_num, by norm_num, pr700, pr702, Or.inr pr2142⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr2840⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr2840⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr2832⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr2832⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 2753 ⟨by norm_num, by norm_num, pr2752, pr2754, Or.inr pr100⟩

theorem c19 : ∀ n : ℕ, 2854 ≤ n → n ≤ 3000 → 0 < a n := by
  intro n hlo hhi
  interval_cases n
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 127 ⟨by norm_num, by norm_num, pr126, pr128, Or.inr pr2728⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr2840⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr2840⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr2832⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 2861 ⟨by norm_num, by norm_num, pr2860, pr2862, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 1721 ⟨by norm_num, by norm_num, pr1720, pr1722, Or.inr pr1144⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 1217 ⟨by norm_num, by norm_num, pr1216, pr1218, Or.inr pr1650⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr2840⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr2840⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr2832⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 811 ⟨by norm_num, by norm_num, pr810, pr812, Or.inr pr2064⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 197 ⟨by norm_num, by norm_num, pr196, pr198, Or.inr pr2680⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inr pr2800⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr2840⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 811 ⟨by norm_num, by norm_num, pr810, pr812, Or.inr pr2072⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr2880⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr2880⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inl (by norm_num)⟩
  · exact pos _ 89 ⟨by norm_num, by norm_num, pr88, pr90, Or.inr pr2800⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 701 ⟨by norm_num, by norm_num, pr700, pr702, Or.inr pr2190⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 2551 ⟨by norm_num, by norm_num, pr2550, pr2552, Or.inr pr342⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 1231 ⟨by norm_num, by norm_num, pr1230, pr1232, Or.inr pr1664⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr2880⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr2880⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 701 ⟨by norm_num, by norm_num, pr700, pr702, Or.inr pr2200⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 271 ⟨by norm_num, by norm_num, pr270, pr272, Or.inr pr2632⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 1231 ⟨by norm_num, by norm_num, pr1230, pr1232, Or.inr pr1674⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr2904⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr2904⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr2904⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 2753 ⟨by norm_num, by norm_num, pr2752, pr2754, Or.inr pr160⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 2861 ⟨by norm_num, by norm_num, pr2860, pr2862, Or.inr pr54⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 127 ⟨by norm_num, by norm_num, pr126, pr128, Or.inr pr2790⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inl (by norm_num)⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inr pr2840⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr2904⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inr pr2904⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 197 ⟨by norm_num, by norm_num, pr196, pr198, Or.inr pr2728⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 127 ⟨by norm_num, by norm_num, pr126, pr128, Or.inr pr2800⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 89 ⟨by norm_num, by norm_num, pr88, pr90, Or.inr pr2840⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 811 ⟨by norm_num, by norm_num, pr810, pr812, Or.inr pr2120⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr2904⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr2904⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 2441 ⟨by norm_num, by norm_num, pr2440, pr2442, Or.inr pr496⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩
  · exact pos _ 307 ⟨by norm_num, by norm_num, pr306, pr308, Or.inr pr2632⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inl (by norm_num)⟩
  · exact pos _ 811 ⟨by norm_num, by norm_num, pr810, pr812, Or.inr pr2130⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr2940⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr2940⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr2940⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inl (by norm_num)⟩
  · exact pos _ 1409 ⟨by norm_num, by norm_num, pr1408, pr1410, Or.inr pr1540⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inl (by norm_num)⟩
  · exact pos _ 271 ⟨by norm_num, by norm_num, pr270, pr272, Or.inr pr2680⟩
  · exact pos _ 199 ⟨by norm_num, by norm_num, pr198, pr200, Or.inl (by norm_num)⟩
  · exact pos _ 811 ⟨by norm_num, by norm_num, pr810, pr812, Or.inr pr2142⟩
  · exact pos _ 271 ⟨by norm_num, by norm_num, pr270, pr272, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr2952⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr2952⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr2952⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 881 ⟨by norm_num, by norm_num, pr880, pr882, Or.inr pr2080⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 701 ⟨by norm_num, by norm_num, pr700, pr702, Or.inr pr2262⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 1301 ⟨by norm_num, by norm_num, pr1300, pr1302, Or.inr pr1664⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 127 ⟨by norm_num, by norm_num, pr126, pr128, Or.inr pr2840⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inr pr2952⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 2969 ⟨by norm_num, by norm_num, pr2968, pr2970, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 2753 ⟨by norm_num, by norm_num, pr2752, pr2754, Or.inr pr220⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inl (by norm_num)⟩
  · exact pos _ 1301 ⟨by norm_num, by norm_num, pr1300, pr1302, Or.inr pr1674⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inl (by norm_num)⟩
  · exact pos _ 967 ⟨by norm_num, by norm_num, pr966, pr968, Or.inr pr2010⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inl (by norm_num)⟩
  · exact pos _ 859 ⟨by norm_num, by norm_num, pr858, pr860, Or.inr pr2120⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inr pr2952⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inr pr2952⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr2982⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr2982⟩
  · exact pos _ 17 ⟨by norm_num, by norm_num, pr16, pr18, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr2982⟩
  · exact pos _ 19 ⟨by norm_num, by norm_num, pr18, pr20, Or.inl (by norm_num)⟩
  · exact pos _ 919 ⟨by norm_num, by norm_num, pr918, pr920, Or.inr pr2072⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩
  · exact pos _ 41 ⟨by norm_num, by norm_num, pr40, pr42, Or.inr pr2952⟩
  · exact pos _ 31 ⟨by norm_num, by norm_num, pr30, pr32, Or.inl (by norm_num)⟩
  · exact pos _ 3 ⟨by norm_num, by norm_num, pr2, pr4, Or.inr pr2992⟩
  · exact pos _ 79 ⟨by norm_num, by norm_num, pr78, pr80, Or.inl (by norm_num)⟩
  · exact pos _ 5 ⟨by norm_num, by norm_num, pr4, pr6, Or.inr pr2992⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩
  · exact pos _ 7 ⟨by norm_num, by norm_num, pr6, pr8, Or.inr pr2992⟩
  · exact pos _ 29 ⟨by norm_num, by norm_num, pr28, pr30, Or.inl (by norm_num)⟩

end OMA.B210480

theorem OMA.solution : OMA.R_oeis_a210480_R1.H1 := by
  intro n h3 hN
  by_cases a0 : n ≤ 153
  · exact OMA.B210480.c0 n (by omega) a0
  by_cases a1 : n ≤ 303
  · exact OMA.B210480.c1 n (by omega) a1
  by_cases a2 : n ≤ 453
  · exact OMA.B210480.c2 n (by omega) a2
  by_cases a3 : n ≤ 603
  · exact OMA.B210480.c3 n (by omega) a3
  by_cases a4 : n ≤ 753
  · exact OMA.B210480.c4 n (by omega) a4
  by_cases a5 : n ≤ 903
  · exact OMA.B210480.c5 n (by omega) a5
  by_cases a6 : n ≤ 1053
  · exact OMA.B210480.c6 n (by omega) a6
  by_cases a7 : n ≤ 1203
  · exact OMA.B210480.c7 n (by omega) a7
  by_cases a8 : n ≤ 1353
  · exact OMA.B210480.c8 n (by omega) a8
  by_cases a9 : n ≤ 1503
  · exact OMA.B210480.c9 n (by omega) a9
  by_cases a10 : n ≤ 1653
  · exact OMA.B210480.c10 n (by omega) a10
  by_cases a11 : n ≤ 1803
  · exact OMA.B210480.c11 n (by omega) a11
  by_cases a12 : n ≤ 1953
  · exact OMA.B210480.c12 n (by omega) a12
  by_cases a13 : n ≤ 2103
  · exact OMA.B210480.c13 n (by omega) a13
  by_cases a14 : n ≤ 2253
  · exact OMA.B210480.c14 n (by omega) a14
  by_cases a15 : n ≤ 2403
  · exact OMA.B210480.c15 n (by omega) a15
  by_cases a16 : n ≤ 2553
  · exact OMA.B210480.c16 n (by omega) a16
  by_cases a17 : n ≤ 2703
  · exact OMA.B210480.c17 n (by omega) a17
  by_cases a18 : n ≤ 2853
  · exact OMA.B210480.c18 n (by omega) a18
  exact OMA.B210480.c19 n (by omega) hN
