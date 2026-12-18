import Mathlib
import Target

/-
Disproof of the frozen Lachmann-Wiart conjecture A.5 statement.
Counterexample: lwX = (75 + sqrt 5641) / 2, whose continued fraction is purely periodic
with least period 115 and has 11 as its seventh largest distinct digit, so 7 * 11 = 77 > 75.
-/

/-- A copy of the target's complete-quotient recursion (the original is private to Target). -/
noncomputable def lwCQ (x : ℝ) : ℕ → ℝ
  | 0 => x
  | n + 1 => lwCQ (Int.fract x)⁻¹ n

theorem lwCQ_zero (x : ℝ) : lwCQ x 0 = x := rfl

theorem lwCQ_succ (x : ℝ) (n : ℕ) : lwCQ x (n + 1) = lwCQ (Int.fract x)⁻¹ n := rfl

theorem lwCQ_step (x : ℝ) (n : ℕ) : lwCQ x (n + 1) = (Int.fract (lwCQ x n))⁻¹ := by
  induction n generalizing x with
  | zero => rw [lwCQ_succ, lwCQ_zero, lwCQ_zero]
  | succ n ih => rw [lwCQ_succ, ih, lwCQ_succ]

theorem lwCQ_add (x : ℝ) (m n : ℕ) : lwCQ x (m + n) = lwCQ (lwCQ x m) n := by
  induction m generalizing x with
  | zero => rw [Nat.zero_add, lwCQ_zero]
  | succ m ih =>
    rw [Nat.succ_add, lwCQ_succ, ih, lwCQ_succ]

/-- The square root of 5641. -/
noncomputable def lwS : ℝ := Real.sqrt 5641

/-- The counterexample value. -/
noncomputable def lwX : ℝ := (75 + lwS) / 2

theorem lwS_sq : lwS ^ 2 = 5641 := Real.sq_sqrt (by norm_num)

theorem lwS_nonneg : 0 ≤ lwS := Real.sqrt_nonneg _

theorem lwS_bounds : 75 < lwS ∧ lwS < 76 := by
  have h1 : (75 : ℝ) ^ 2 < 5641 := by norm_num
  have h2 : (5641 : ℝ) < 76 ^ 2 := by norm_num
  constructor
  · nlinarith [lwS_sq, lwS_nonneg]
  · nlinarith [lwS_sq, lwS_nonneg]

theorem lwS_irrational : Irrational lwS := by
  rw [lwS, show (5641 : ℝ) = ((5641 : ℕ) : ℝ) by norm_num]
  refine Nat.Prime.irrational_sqrt ?_
  norm_num

theorem lwX_irrational : Irrational lwX := by
  have h := lwS_irrational.natCast_add 75
  have h2 := h.div_natCast (m := 2) (by norm_num)
  unfold lwX
  convert h2 using 2

theorem lwX_quad : ∃ t c : ℤ, lwX ^ 2 - (t : ℝ) * lwX + (c : ℝ) = 0 := by
  refine ⟨75, -4, ?_⟩
  have hs := lwS_sq
  unfold lwX
  push_cast
  linear_combination hs / 4

theorem lwX_floor : ⌊lwX⌋ = 75 := by
  obtain ⟨h1, h2⟩ := lwS_bounds
  rw [Int.floor_eq_iff]
  unfold lwX
  constructor <;> push_cast <;> linarith

/-- The value of the complete quotient with parameters p and q. -/
noncomputable def lwVal (p q : ℤ) : ℝ := ((p : ℝ) + lwS) / (q : ℝ)

/-- Integer data for the 115-step orbit starting at (75, 2), plus the closing state. -/
def lwP : List ℤ := [75, 75, 69, 41, 67, 61, 59, 49, 41, 47, 31, 29, 51, 63, 69, 71, 49, 59, 61, 35, 57, 47, 19, 61, 59, 31, 73, 71, 29, 67, 53, 65, 67, 29, 71, 73, 57, 35, 61, 59, 49, 71, 69, 19, 41, 25, 51, 69, 63, 13, 59, 61, 67, 59, 61, 67, 5, 73, 75, 73, 5, 67, 61, 59, 67, 61, 59, 13, 63, 69, 51, 25, 41, 19, 69, 71, 49, 59, 61, 35, 57, 73, 71, 29, 67, 65, 53, 67, 29, 71, 73, 31, 59, 61, 19, 47, 57, 35, 61, 59, 49, 71, 69, 63, 51, 29, 31, 47, 41, 49, 59, 61, 67, 41, 69, 75]

def lwQl : List ℤ := [2, 8, 110, 36, 32, 60, 36, 90, 44, 78, 60, 80, 38, 44, 20, 30, 108, 20, 96, 46, 52, 66, 80, 24, 90, 52, 6, 100, 48, 24, 118, 12, 96, 50, 12, 26, 92, 48, 40, 54, 60, 10, 88, 60, 66, 76, 40, 22, 76, 72, 30, 64, 18, 120, 16, 72, 78, 4, 4, 78, 72, 16, 120, 18, 64, 30, 72, 76, 22, 40, 76, 66, 60, 88, 10, 60, 54, 40, 48, 92, 26, 12, 50, 96, 12, 118, 24, 48, 100, 6, 52, 90, 24, 80, 66, 52, 46, 96, 20, 108, 30, 20, 44, 38, 80, 60, 78, 44, 90, 36, 60, 32, 36, 110, 8, 2]

def lwA : List ℤ := [75, 18, 1, 3, 4, 2, 3, 1, 2, 1, 1, 1, 3, 3, 7, 4, 1, 6, 1, 2, 2, 1, 1, 5, 1, 2, 24, 1, 2, 5, 1, 11, 1, 2, 12, 5, 1, 2, 3, 2, 2, 14, 1, 1, 1, 1, 3, 6, 1, 1, 4, 2, 7, 1, 8, 1, 1, 37, 37, 1, 1, 8, 1, 7, 2, 4, 1, 1, 6, 3, 1, 1, 1, 1, 14, 2, 2, 3, 2, 1, 5, 12, 2, 1, 11, 1, 5, 2, 1, 24, 2, 1, 5, 1, 1, 2, 2, 1, 6, 1, 4, 7, 3, 3, 1, 1, 1, 2, 1, 3, 2, 4, 3, 1, 18]

def lwPi (i : ℕ) : ℤ := lwP.getD i 0
def lwQi (i : ℕ) : ℤ := lwQl.getD i 0
def lwAi (i : ℕ) : ℤ := lwA.getD i 0

/-- Finite check of the orbit data. -/
def lwCheck : Bool :=
  (lwP.length == 116) && (lwQl.length == 116) && (lwA.length == 115) &&
  (List.range 116).all (fun i => decide (0 < lwQi i)) &&
  (List.range 115).all (fun i =>
    (lwPi (i + 1) == lwAi i * lwQi i - lwPi i) &&
    (lwQi i * lwQi (i + 1) == 5641 - lwPi (i + 1) ^ 2) &&
    decide (0 ≤ lwAi i * lwQi i - lwPi i) &&
    decide ((lwAi i * lwQi i - lwPi i) ^ 2 < 5641) &&
    decide (5641 < ((lwAi i + 1) * lwQi i - lwPi i) ^ 2)) &&
  (lwPi 115 == 75) && (lwQi 115 == 2) &&
  (List.range 115).all (fun i => !((i != 0) && (lwPi i == 75) && (lwQi i == 2)))

theorem lwCheck_true : lwCheck = true := by decide


theorem lwFacts :
    (∀ i, i < 116 → 0 < lwQi i) ∧
    (∀ i, i < 115 → lwPi (i + 1) = lwAi i * lwQi i - lwPi i) ∧
    (∀ i, i < 115 → lwQi i * lwQi (i + 1) = 5641 - lwPi (i + 1) ^ 2) ∧
    (∀ i, i < 115 → 0 ≤ lwAi i * lwQi i - lwPi i) ∧
    (∀ i, i < 115 → (lwAi i * lwQi i - lwPi i) ^ 2 < 5641) ∧
    (∀ i, i < 115 → 5641 < ((lwAi i + 1) * lwQi i - lwPi i) ^ 2) ∧
    lwPi 115 = 75 ∧ lwQi 115 = 2 ∧
    (∀ i, i < 115 → lwPi i = 75 → lwQi i = 2 → i = 0) := by
  have h := lwCheck_true
  unfold lwCheck at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff, bne_eq_false_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hl1, hl2⟩, hl3⟩, hq⟩, hall⟩, hp115⟩, hq115⟩, huniq⟩ := h
  refine ⟨hq, ?_, ?_, ?_, ?_, ?_, hp115, hq115, ?_⟩
  · intro i hi; exact (hall i hi).1.1.1.1
  · intro i hi; exact (hall i hi).1.1.1.2
  · intro i hi; exact (hall i hi).1.1.2
  · intro i hi; exact (hall i hi).1.2
  · intro i hi; exact (hall i hi).2
  · intro i hi h1 h2
    rcases huniq i hi with (h | h) | h
    · exact h
    · rw [h1] at h; simp at h
    · rw [h2] at h; simp at h

/-- One step of the continued fraction on a state (p + s) / q. -/
theorem lwVal_step (p q a q' : ℤ) (hq : 0 < q)
    (hlo0 : 0 ≤ a * q - p) (hlo : (a * q - p) ^ 2 < 5641)
    (hhi : 5641 < ((a + 1) * q - p) ^ 2)
    (hqq : q * q' = 5641 - (a * q - p) ^ 2) :
    ⌊lwVal p q⌋ = a ∧ (Int.fract (lwVal p q))⁻¹ = lwVal (a * q - p) q' := by
  obtain ⟨hs1, hs2⟩ := lwS_bounds
  have hq' : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hlo0' : (0 : ℝ) ≤ ((a * q - p : ℤ) : ℝ) := by exact_mod_cast hlo0
  have hlo' : (((a * q - p : ℤ) : ℝ)) ^ 2 < lwS ^ 2 := by
    rw [lwS_sq]; exact_mod_cast hlo
  have hhi' : lwS ^ 2 < ((((a + 1) * q - p : ℤ) : ℝ)) ^ 2 := by
    rw [lwS_sq]; exact_mod_cast hhi
  have hlo2 : ((a * q - p : ℤ) : ℝ) < lwS := by nlinarith [lwS_nonneg]
  have hhipos : (0 : ℝ) < ((((a + 1) * q - p : ℤ) : ℝ)) := by
    push_cast at hlo0' ⊢; linarith
  have hhi2 : lwS < ((((a + 1) * q - p : ℤ) : ℝ)) := by nlinarith [lwS_nonneg]
  push_cast at hlo2 hhi2
  have hfloor : ⌊lwVal p q⌋ = a := by
    rw [Int.floor_eq_iff]
    unfold lwVal
    constructor
    · rw [le_div_iff₀ hq']; linarith
    · rw [div_lt_iff₀ hq']; linarith
  refine ⟨hfloor, ?_⟩
  rw [Int.fract, hfloor]
  unfold lwVal
  have hb : lwS - ((a : ℝ) * q - p) ≠ 0 := by
    intro h
    have hirr := lwS_irrational
    have : lwS = ((a * q - p : ℤ) : ℝ) := by push_cast; linarith
    rw [this] at hirr
    exact hirr.ne_int _ rfl
  have hsub : ((p : ℝ) + lwS) / (q : ℝ) - (a : ℝ) = (lwS - ((a : ℝ) * q - p)) / q := by
    field_simp
    ring
  rw [hsub, inv_div]
  have hqq' : (q : ℝ) * q' = 5641 - ((a : ℝ) * q - p) ^ 2 := by exact_mod_cast hqq
  have hqne : (q : ℝ) ≠ 0 := ne_of_gt hq'
  have hq'ne : (q' : ℝ) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hqq'
    have hsq : lwS ^ 2 = ((a : ℝ) * q - p) ^ 2 := by rw [lwS_sq]; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h1
    · exact hb (by linarith)
    · have h3 : (0 : ℝ) ≤ (a : ℝ) * q - p := by push_cast at hlo0'; linarith
      linarith
  rw [div_eq_div_iff hb hq'ne]
  push_cast at hqq' ⊢
  linear_combination (-1 : ℝ) * lwS_sq + hqq'

theorem lwPi0 : lwPi 0 = 75 := by decide
theorem lwQi0 : lwQi 0 = 2 := by decide

theorem lwX_val : lwX = lwVal (lwPi 0) (lwQi 0) := by
  rw [lwPi0, lwQi0]
  unfold lwX lwVal
  push_cast
  ring

theorem lwMul (n : ℕ) (hn : n < 115) :
    lwQi n * lwQi (n + 1) = 5641 - (lwAi n * lwQi n - lwPi n) ^ 2 := by
  obtain ⟨_, hrec, hmul, _, _, _, _, _, _⟩ := lwFacts
  rw [hmul n hn, hrec n hn]

/-- The orbit formula for the complete quotients. -/
theorem lwOrbit : ∀ n, n ≤ 115 → lwCQ lwX n = lwVal (lwPi n) (lwQi n) := by
  intro n
  induction n with
  | zero => intro _; rw [lwCQ_zero, lwX_val]
  | succ n ih =>
    intro hn
    have hn' : n < 115 := by omega
    obtain ⟨hpos, hrec, _, hlo0, hlo, hhi, _, _, _⟩ := lwFacts
    have hstep := lwVal_step (lwPi n) (lwQi n) (lwAi n) (lwQi (n + 1))
      (hpos n (by omega)) (hlo0 n hn') (hlo n hn') (hhi n hn') (lwMul n hn')
    rw [lwCQ_step, ih (by omega), hstep.2, hrec n hn']

theorem lwDigits : ∀ n, n < 115 → ⌊lwCQ lwX n⌋ = lwAi n := by
  intro n hn
  obtain ⟨hpos, _, _, hlo0, hlo, hhi, _, _, _⟩ := lwFacts
  have hstep := lwVal_step (lwPi n) (lwQi n) (lwAi n) (lwQi (n + 1))
    (hpos n (by omega)) (hlo0 n hn) (hlo n hn) (hhi n hn) (lwMul n hn)
  rw [lwOrbit n (by omega), hstep.1]

theorem lwReturn : lwCQ lwX 115 = lwX := by
  obtain ⟨_, _, _, _, _, _, hp, hq, _⟩ := lwFacts
  rw [lwOrbit 115 le_rfl, hp, hq, ← lwPi0, ← lwQi0, ← lwX_val]

/-- The initial state is recovered from the value. -/
theorem lwState_unique (p q : ℤ) (hq : 0 < q) (h : lwVal p q = lwX) : p = 75 ∧ q = 2 := by
  have hq' : (q : ℝ) ≠ 0 := by
    have : (0 : ℝ) < q := by exact_mod_cast hq
    exact ne_of_gt this
  unfold lwVal lwX at h
  rw [div_eq_iff hq'] at h
  by_cases hq2 : q = 2
  · subst hq2
    constructor
    · have : (p : ℝ) = 75 := by push_cast at h; linarith
      exact_mod_cast this
    · rfl
  · exfalso
    have hq2' : ((q : ℝ) - 2) ≠ 0 := by
      intro h0
      apply hq2
      have : (q : ℝ) = 2 := by linarith
      exact_mod_cast this
    apply lwS_irrational
    refine ⟨((2 * p - 75 * q : ℤ) : ℚ) / ((q - 2 : ℤ) : ℚ), ?_⟩
    push_cast
    rw [div_eq_iff hq2']
    have h2 : ((p : ℝ) + lwS) * 2 = (75 + lwS) * q := by
      rw [h]; ring
    linarith

/-- Shifting by 115 does not change the complete quotient. -/
theorem lwShift (n : ℕ) : lwCQ lwX (115 + n) = lwCQ lwX n := by
  rw [lwCQ_add, lwReturn]

theorem lwPeriodic (k n : ℕ) : lwCQ lwX (115 * k + n) = lwCQ lwX n := by
  induction k with
  | zero => rw [Nat.mul_zero, Nat.zero_add]
  | succ k ih =>
    rw [Nat.mul_succ, show 115 * k + 115 + n = 115 + (115 * k + n) by omega, lwShift, ih]

/-- If the complete quotient returns to lwX, the index is a multiple of 115. -/
theorem lwReturn_dvd (n : ℕ) (h : lwCQ lwX n = lwX) : 115 ∣ n := by
  have hmod : n = 115 * (n / 115) + n % 115 := (Nat.div_add_mod n 115).symm
  have hr : n % 115 < 115 := Nat.mod_lt n (by norm_num)
  have hret : lwCQ lwX (n % 115) = lwX := by
    rw [← lwPeriodic (n / 115) (n % 115), ← hmod, h]
  obtain ⟨hpos, _, _, _, _, _, _, _, huniq⟩ := lwFacts
  have hval : lwVal (lwPi (n % 115)) (lwQi (n % 115)) = lwX := by
    rw [← lwOrbit _ (by omega), hret]
  obtain ⟨hp, hq⟩ := lwState_unique _ _ (hpos _ (by omega)) hval
  have hz : n % 115 = 0 := huniq _ hr hp hq
  exact Nat.dvd_of_mod_eq_zero hz

/-- The distinct digits over any positive multiple of 115 agree with those over 115. -/
theorem lwDigitSet (period : ℕ) (k : ℕ) (hk : period = 115 * k) (hk0 : 0 < k) :
    (Finset.range period).image (fun i => ⌊lwCQ lwX i⌋) =
      (Finset.range 115).image (fun i => lwAi i) := by
  ext w
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨i % 115, Nat.mod_lt i (by norm_num), ?_⟩
    have hmod : i = 115 * (i / 115) + i % 115 := (Nat.div_add_mod i 115).symm
    rw [← lwDigits _ (Nat.mod_lt i (by norm_num))]
    congr 1
    conv_rhs => rw [hmod]
    exact (lwPeriodic _ _).symm
  · rintro ⟨i, hi, rfl⟩
    refine ⟨i, ?_, lwDigits i hi⟩
    rw [hk]
    calc i < 115 := hi
      _ = 115 * 1 := by norm_num
      _ ≤ 115 * k := Nat.mul_le_mul_left 115 hk0

/-- The explicit digit table. -/
def lwTable : List ℤ :=
  [75, 37, 24, 18, 14, 12, 11, 8, 7, 6, 5, 4, 3, 2, 1]

theorem lwTable_check :
    ((List.range 115).map lwAi).all (fun a => lwTable.contains a) = true ∧
    lwTable.all (fun a => ((List.range 115).map lwAi).contains a) = true ∧
    (lwTable.filter (fun a => 11 < a)).length = 6 ∧
    lwTable.contains 11 = true ∧
    lwTable.Nodup := by
  decide

theorem lwMemTable (a : ℤ) :
    a ∈ (Finset.range 115).image (fun i => lwAi i) ↔ a ∈ lwTable := by
  obtain ⟨h1, h2, _, _, _⟩ := lwTable_check
  simp only [List.all_eq_true, List.contains_iff_mem, List.mem_map, List.mem_range] at h1 h2
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact h1 _ ⟨i, hi, rfl⟩
  · intro ha
    obtain ⟨i, hi, hia⟩ := h2 a ha
    exact ⟨i, hi, hia⟩

theorem lwCard :
    (((Finset.range 115).image (fun i => lwAi i)).filter (fun a => (11 : ℤ) < a)).card = 6 := by
  obtain ⟨_, _, hlen, _, hnodup⟩ := lwTable_check
  have hfe : ((Finset.range 115).image (fun i => lwAi i)).filter (fun a => (11 : ℤ) < a) =
      (lwTable.filter (fun a => (11 : ℤ) < a)).toFinset := by
    ext a
    simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    rw [lwMemTable]
  rw [hfe, List.toFinset_card_of_nodup (hnodup.filter _)]
  exact hlen

theorem lwMem11 : (11 : ℤ) ∈ (Finset.range 115).image (fun i => lwAi i) := by
  obtain ⟨_, _, _, hmem, _⟩ := lwTable_check
  rw [lwMemTable]
  exact List.contains_iff_mem.mp hmem

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hx := h lwX lwX_irrational lwX_quad 115 (by norm_num) ?_
  · dsimp only at hx
    change ∀ w ∈ (Finset.range 115).image (fun i => ⌊lwCQ lwX i⌋),
        (((((Finset.range 115).image (fun i => ⌊lwCQ lwX i⌋)).filter (fun a => w < a)).card : ℤ)
          + 1) * w ≤ ⌊lwX⌋ at hx
    have hset := lwDigitSet 115 1 rfl (by norm_num)
    rw [hset] at hx
    have hle := hx 11 lwMem11
    rw [lwCard, lwX_floor] at hle
    norm_num at hle
  · change lwCQ lwX 115 = lwX
    exact lwReturn
