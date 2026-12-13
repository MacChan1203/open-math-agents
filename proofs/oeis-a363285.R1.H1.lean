import OMAReductions.R_oeis_a363285_R1

/-!
A363285, single-prime certificates for the first 100 positive indices.
For each n the last proof gives an exponent r and an odd prime p.
The resulting witness is 2^r * p. No minimality is required.

For primes at least 100 the data consist of a Lucas base, a bit budget
and a complete factorization of p - 1. Smaller factors occur first so
the primality proofs form a directed acyclic graph. All modular tests
are checked by kernel reduction.
-/

namespace A363285Cert

/-- Repeated squaring with an accumulator. The last clause of the computation
still returns the correct residue even if the bit budget was too small. -/
def binpow (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, b, e, z => z * b ^ e % m
  | t + 1, b, e, z => binpow m t (b * b % m) (e / 2) (z * b ^ (e % 2) % m)

theorem binpow_cast (m t b e z : ℕ) :
    (binpow m t b e z : ZMod m) = (z : ZMod m) * (b : ZMod m) ^ e := by
  induction t generalizing b e z with
  | zero => simp only [binpow, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow]
  | succ t ih =>
    rw [binpow, ih]
    simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow]
    rw [mul_assoc, ← sq, ← pow_mul, ← pow_add, Nat.mod_add_div]

def residue (m t a e : ℕ) := binpow m t a e 1 % m

theorem residue_one (m t a e : ℕ) :
    residue m t a e = 1 % m ↔ (a : ZMod m) ^ e = 1 := by
  unfold residue
  rw [← ZMod.natCast_eq_natCast_iff', binpow_cast, Nat.cast_one, one_mul]

def primeList : List ℕ → Prop
  | [] => True
  | q :: qs => q.Prime ∧ primeList qs

theorem factor_mem {q : ℕ} (hq : q.Prime) (fs : List ℕ)
    (hp : primeList fs) (hd : q ∣ fs.prod) : q ∈ fs := by
  induction fs with
  | nil => exact (hq.not_dvd_one (by simpa using hd)).elim
  | cons x xs ih =>
    rw [primeList] at hp
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with hx | hxs
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq hp.1).mp hx))
    · exact List.mem_cons.mpr (.inr (ih hp.2 hxs))

theorem certify (p a t : ℕ) (fs : List ℕ) (hfs : primeList fs)
    (hprod : fs.prod = p - 1)
    (ha : residue p t a (p - 1) = 1 % p)
    (hb : fs.all (fun q => residue p t a ((p - 1) / q) != 1 % p) = true) :
    Nat.Prime p := by
  apply lucas_primality p (a : ZMod p) ((residue_one _ _ _ _).mp ha)
  intro q hq hdiv heq
  have hm := factor_mem hq fs hfs (hprod.symm ▸ hdiv)
  have hn := List.all_eq_true.mp hb q hm
  have hy := (residue_one p t a ((p - 1) / q)).mpr heq
  simp [hy] at hn

theorem p5 : Nat.Prime 5 := by decide +kernel
theorem p3 : Nat.Prime 3 := by decide +kernel
theorem p7 : Nat.Prime 7 := by decide +kernel
theorem p47 : Nat.Prime 47 := by decide +kernel
theorem p31 : Nat.Prime 31 := by decide +kernel
theorem p2 : Nat.Prime 2 := by decide +kernel
theorem p19 : Nat.Prime 19 := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem p191 : Nat.Prime 191 :=
  certify 191 19 8 [2, 5, 19]
    ⟨p2, p5, p19, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p127 : Nat.Prime 127 :=
  certify 127 3 7 [2, 3, 3, 7]
    ⟨p2, p3, p3, p7, trivial⟩ rfl (by decide +kernel) (by decide +kernel)
theorem p71 : Nat.Prime 71 := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem p1279 : Nat.Prime 1279 :=
  certify 1279 3 11 [2, 3, 3, 71]
    ⟨p2, p3, p3, p71, trivial⟩ rfl (by decide +kernel) (by decide +kernel)
theorem p11 : Nat.Prime 11 := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem p199 : Nat.Prime 199 :=
  certify 199 3 8 [2, 3, 3, 11]
    ⟨p2, p3, p3, p11, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p3583 : Nat.Prime 3583 :=
  certify 3583 3 12 [2, 3, 3, 199]
    ⟨p2, p3, p3, p199, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p853 : Nat.Prime 853 :=
  certify 853 2 10 [2, 2, 3, 71]
    ⟨p2, p2, p3, p71, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p5119 : Nat.Prime 5119 :=
  certify 5119 3 13 [2, 3, 853]
    ⟨p2, p3, p853, trivial⟩ rfl (by decide +kernel) (by decide +kernel)
theorem p37 : Nat.Prime 37 := by decide +kernel
theorem p83 : Nat.Prime 83 := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem p6143 : Nat.Prime 6143 :=
  certify 6143 5 13 [2, 37, 83]
    ⟨p2, p37, p83, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p3413 : Nat.Prime 3413 :=
  certify 3413 2 12 [2, 2, 853]
    ⟨p2, p2, p853, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p20479 : Nat.Prime 20479 :=
  certify 20479 3 15 [2, 3, 3413]
    ⟨p2, p3, p3413, trivial⟩ rfl (by decide +kernel) (by decide +kernel)
theorem p13 : Nat.Prime 13 := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem p8191 : Nat.Prime 8191 :=
  certify 8191 17 13 [2, 3, 3, 5, 7, 13]
    ⟨p2, p3, p3, p5, p7, p13, trivial⟩ rfl (by decide +kernel) (by decide +kernel)
theorem p41 : Nat.Prime 41 := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem p81919 : Nat.Prime 81919 :=
  certify 81919 3 17 [2, 3, 3, 3, 37, 41]
    ⟨p2, p3, p3, p3, p37, p41, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p383 : Nat.Prime 383 :=
  certify 383 5 9 [2, 191]
    ⟨p2, p191, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p294911 : Nat.Prime 294911 :=
  certify 294911 14 19 [2, 5, 7, 11, 383]
    ⟨p2, p5, p7, p11, p383, trivial⟩ rfl (by decide +kernel) (by decide +kernel)
theorem p17 : Nat.Prime 17 := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem p103 : Nat.Prime 103 :=
  certify 103 5 7 [2, 3, 17]
    ⟨p2, p3, p17, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1031 : Nat.Prime 1031 :=
  certify 1031 14 11 [2, 5, 103]
    ⟨p2, p5, p103, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p2063 : Nat.Prime 2063 :=
  certify 2063 5 12 [2, 1031]
    ⟨p2, p1031, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p12379 : Nat.Prime 12379 :=
  certify 12379 2 14 [2, 3, 2063]
    ⟨p2, p3, p2063, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1114111 : Nat.Prime 1114111 :=
  certify 1114111 3 21 [2, 3, 3, 5, 12379]
    ⟨p2, p3, p3, p5, p12379, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p257 : Nat.Prime 257 :=
  certify 257 3 9 [2, 2, 2, 2, 2, 2, 2, 2]
    ⟨p2, p2, p2, p2, p2, p2, p2, p2, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p131071 : Nat.Prime 131071 :=
  certify 131071 3 17 [2, 3, 5, 17, 257]
    ⟨p2, p3, p5, p17, p257, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p78643 : Nat.Prime 78643 :=
  certify 78643 11 17 [2, 3, 3, 17, 257]
    ⟨p2, p3, p3, p17, p257, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p786431 : Nat.Prime 786431 :=
  certify 786431 14 20 [2, 5, 78643]
    ⟨p2, p5, p78643, trivial⟩ rfl (by decide +kernel) (by decide +kernel)
theorem p73 : Nat.Prime 73 := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem p524287 : Nat.Prime 524287 :=
  certify 524287 3 19 [2, 3, 3, 3, 7, 19, 73]
    ⟨p2, p3, p3, p3, p7, p19, p73, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p594193 : Nat.Prime 594193 :=
  certify 594193 5 20 [2, 2, 2, 2, 3, 12379]
    ⟨p2, p2, p2, p2, p3, p12379, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p17825791 : Nat.Prime 17825791 :=
  certify 17825791 3 25 [2, 3, 5, 594193]
    ⟨p2, p3, p5, p594193, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p271853 : Nat.Prime 271853 :=
  certify 271853 3 19 [2, 2, 7, 7, 19, 73]
    ⟨p2, p2, p7, p7, p19, p73, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p14680063 : Nat.Prime 14680063 :=
  certify 14680063 3 24 [2, 3, 3, 3, 271853]
    ⟨p2, p3, p3, p3, p271853, trivial⟩ rfl (by decide +kernel) (by decide +kernel)
theorem p23 : Nat.Prime 23 := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem p139 : Nat.Prime 139 :=
  certify 139 2 8 [2, 3, 23]
    ⟨p2, p3, p23, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p461 : Nat.Prime 461 :=
  certify 461 2 9 [2, 2, 5, 23]
    ⟨p2, p2, p5, p23, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p99577 : Nat.Prime 99577 :=
  certify 99577 5 17 [2, 2, 2, 3, 3, 3, 461]
    ⟨p2, p2, p2, p3, p3, p3, p461, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p138412031 : Nat.Prime 138412031 :=
  certify 138412031 7 28 [2, 5, 139, 99577]
    ⟨p2, p5, p139, p99577, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p25169 : Nat.Prime 25169 :=
  certify 25169 3 15 [2, 2, 2, 2, 11, 11, 13]
    ⟨p2, p2, p2, p2, p11, p11, p13, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p352367 : Nat.Prime 352367 :=
  certify 352367 5 19 [2, 7, 25169]
    ⟨p2, p7, p25169, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p260046847 : Nat.Prime 260046847 :=
  certify 260046847 3 28 [2, 3, 3, 41, 352367]
    ⟨p2, p3, p3, p41, p352367, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p80809 : Nat.Prime 80809 :=
  certify 80809 19 17 [2, 2, 2, 3, 7, 13, 37]
    ⟨p2, p2, p2, p3, p7, p13, p37, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p4278190079 : Nat.Prime 4278190079 :=
  certify 4278190079 7 32 [2, 103, 257, 80809]
    ⟨p2, p103, p257, p80809, trivial⟩ rfl (by decide +kernel) (by decide +kernel)
theorem p29 : Nat.Prime 29 := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem p3037 : Nat.Prime 3037 :=
  certify 3037 2 12 [2, 2, 3, 11, 23]
    ⟨p2, p2, p3, p11, p23, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p48593 : Nat.Prime 48593 :=
  certify 48593 3 16 [2, 2, 2, 2, 3037]
    ⟨p2, p2, p2, p2, p3037, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p5636789 : Nat.Prime 5636789 :=
  certify 5636789 2 23 [2, 2, 29, 48593]
    ⟨p2, p2, p29, p48593, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p11273579 : Nat.Prime 11273579 :=
  certify 11273579 2 24 [2, 5636789]
    ⟨p2, p5636789, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p4261412863 : Nat.Prime 4261412863 :=
  certify 4261412863 5 32 [2, 3, 3, 3, 7, 11273579]
    ⟨p2, p3, p3, p3, p7, p11273579, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p433 : Nat.Prime 433 :=
  certify 433 5 9 [2, 2, 2, 2, 3, 3, 3]
    ⟨p2, p2, p2, p2, p3, p3, p3, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1723 : Nat.Prime 1723 :=
  certify 1723 3 11 [2, 3, 7, 41]
    ⟨p2, p3, p7, p41, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p699539 : Nat.Prime 699539 :=
  certify 699539 2 20 [2, 7, 29, 1723]
    ⟨p2, p7, p29, p1723, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p6058007741 : Nat.Prime 6058007741 :=
  certify 6058007741 2 33 [2, 2, 5, 433, 699539]
    ⟨p2, p2, p5, p433, p699539, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p4398113619967 : Nat.Prime 4398113619967 :=
  certify 4398113619967 3 43 [2, 3, 11, 11, 6058007741]
    ⟨p2, p3, p11, p11, p6058007741, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p163 : Nat.Prime 163 :=
  certify 163 2 8 [2, 3, 3, 3, 3]
    ⟨p2, p3, p3, p3, p3, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p653 : Nat.Prime 653 :=
  certify 653 2 10 [2, 2, 163]
    ⟨p2, p2, p163, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p639941 : Nat.Prime 639941 :=
  certify 639941 10 20 [2, 2, 5, 7, 7, 653]
    ⟨p2, p2, p5, p7, p7, p653, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p183041 : Nat.Prime 183041 :=
  certify 183041 15 18 [2, 2, 2, 2, 2, 2, 2, 2, 5, 11, 13]
    ⟨p2, p2, p2, p2, p2, p2, p2, p2, p5, p11, p13, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1230329 : Nat.Prime 1230329 :=
  certify 1230329 3 21 [2, 2, 2, 11, 11, 31, 41]
    ⟨p2, p2, p2, p11, p11, p31, p41, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p2460659 : Nat.Prime 2460659 :=
  certify 2460659 2 22 [2, 1230329]
    ⟨p2, p1230329, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p576460752169205759 : Nat.Prime 576460752169205759 :=
  certify 576460752169205759 7 59 [2, 639941, 183041, 2460659]
    ⟨p2, p639941, p183041, p2460659, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p3331 : Nat.Prime 3331 :=
  certify 3331 3 12 [2, 3, 3, 5, 37]
    ⟨p2, p3, p3, p5, p37, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p641 : Nat.Prime 641 :=
  certify 641 3 10 [2, 2, 2, 2, 2, 2, 2, 5]
    ⟨p2, p2, p2, p2, p2, p2, p2, p5, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p19231 : Nat.Prime 19231 :=
  certify 19231 6 15 [2, 3, 5, 641]
    ⟨p2, p3, p5, p641, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p768701533 : Nat.Prime 768701533 :=
  certify 768701533 5 30 [2, 2, 3, 3331, 19231]
    ⟨p2, p2, p3, p3331, p19231, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p16911433727 : Nat.Prime 16911433727 :=
  certify 16911433727 5 34 [2, 11, 768701533]
    ⟨p2, p11, p768701533, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p439 : Nat.Prime 439 :=
  certify 439 15 9 [2, 3, 73]
    ⟨p2, p3, p73, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p619 : Nat.Prime 619 :=
  certify 619 2 10 [2, 3, 103]
    ⟨p2, p3, p103, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p2477 : Nat.Prime 2477 :=
  certify 2477 2 12 [2, 2, 619]
    ⟨p2, p2, p619, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p118897 : Nat.Prime 118897 :=
  certify 118897 15 17 [2, 2, 2, 2, 3, 2477]
    ⟨p2, p2, p2, p2, p3, p2477, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p626349397 : Nat.Prime 626349397 :=
  certify 626349397 5 30 [2, 2, 3, 439, 118897]
    ⟨p2, p2, p3, p439, p118897, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p3758096383 : Nat.Prime 3758096383 :=
  certify 3758096383 3 32 [2, 3, 626349397]
    ⟨p2, p3, p626349397, trivial⟩ rfl (by decide +kernel) (by decide +kernel)
theorem p89 : Nat.Prime 89 := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem p701 : Nat.Prime 701 :=
  certify 701 2 10 [2, 2, 5, 5, 7]
    ⟨p2, p2, p5, p5, p7, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p363119 : Nat.Prime 363119 :=
  certify 363119 11 19 [2, 7, 37, 701]
    ⟨p2, p7, p37, p701, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p15250999 : Nat.Prime 15250999 :=
  certify 15250999 7 24 [2, 3, 7, 363119]
    ⟨p2, p3, p7, p363119, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1098071929 : Nat.Prime 1098071929 :=
  certify 1098071929 13 31 [2, 2, 2, 3, 3, 15250999]
    ⟨p2, p2, p2, p3, p3, p15250999, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1759111230259 : Nat.Prime 1759111230259 :=
  certify 1759111230259 2 41 [2, 3, 3, 89, 1098071929]
    ⟨p2, p3, p3, p89, p1098071929, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p17591112302591 : Nat.Prime 17591112302591 :=
  certify 17591112302591 7 44 [2, 5, 1759111230259]
    ⟨p2, p5, p1759111230259, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p151 : Nat.Prime 151 :=
  certify 151 6 8 [2, 3, 5, 5]
    ⟨p2, p3, p5, p5, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p331 : Nat.Prime 331 :=
  certify 331 3 9 [2, 3, 5, 11]
    ⟨p2, p3, p5, p11, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p2147483647 : Nat.Prime 2147483647 :=
  certify 2147483647 7 31 [2, 3, 3, 7, 11, 31, 151, 331]
    ⟨p2, p3, p3, p7, p11, p31, p151, p331, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1987 : Nat.Prime 1987 :=
  certify 1987 2 11 [2, 3, 331]
    ⟨p2, p3, p331, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p109 : Nat.Prime 109 :=
  certify 109 6 7 [2, 2, 3, 3, 3]
    ⟨p2, p2, p3, p3, p3, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p11119 : Nat.Prime 11119 :=
  certify 11119 3 14 [2, 3, 17, 109]
    ⟨p2, p3, p17, p109, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p132560719 : Nat.Prime 132560719 :=
  certify 132560719 3 27 [2, 3, 1987, 11119]
    ⟨p2, p3, p1987, p11119, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p21474836479 : Nat.Prime 21474836479 :=
  certify 21474836479 3 35 [2, 3, 3, 3, 3, 132560719]
    ⟨p2, p3, p3, p3, p3, p132560719, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1129 : Nat.Prime 1129 :=
  certify 1129 11 11 [2, 2, 2, 3, 47]
    ⟨p2, p2, p2, p3, p47, trivial⟩ rfl (by decide +kernel) (by decide +kernel)
theorem p61 : Nat.Prime 61 := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem p179 : Nat.Prime 179 :=
  certify 179 2 8 [2, 89]
    ⟨p2, p89, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p21839 : Nat.Prime 21839 :=
  certify 21839 11 15 [2, 61, 179]
    ⟨p2, p61, p179, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p393103 : Nat.Prime 393103 :=
  certify 393103 3 19 [2, 3, 3, 21839]
    ⟨p2, p3, p3, p21839, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1775253149 : Nat.Prime 1775253149 :=
  certify 1775253149 2 31 [2, 2, 1129, 393103]
    ⟨p2, p2, p1129, p393103, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p266287972351 : Nat.Prime 266287972351 :=
  certify 266287972351 3 38 [2, 3, 5, 5, 1775253149]
    ⟨p2, p3, p5, p5, p1775253149, trivial⟩ rfl (by decide +kernel) (by decide +kernel)
theorem p97 : Nat.Prime 97 := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem p14939 : Nat.Prime 14939 :=
  certify 14939 2 14 [2, 7, 11, 97]
    ⟨p2, p7, p11, p97, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p896341 : Nat.Prime 896341 :=
  certify 896341 2 20 [2, 2, 3, 5, 14939]
    ⟨p2, p2, p3, p5, p14939, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1030792151 : Nat.Prime 1030792151 :=
  certify 1030792151 7 30 [2, 5, 5, 23, 896341]
    ⟨p2, p5, p5, p23, p896341, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p51539607551 : Nat.Prime 51539607551 :=
  certify 51539607551 17 36 [2, 5, 5, 1030792151]
    ⟨p2, p5, p5, p1030792151, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1217 : Nat.Prime 1217 :=
  certify 1217 3 11 [2, 2, 2, 2, 2, 2, 19]
    ⟨p2, p2, p2, p2, p2, p2, p19, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p487 : Nat.Prime 487 :=
  certify 487 3 9 [2, 3, 3, 3, 3, 3]
    ⟨p2, p3, p3, p3, p3, p3, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1949 : Nat.Prime 1949 :=
  certify 1949 2 11 [2, 2, 487]
    ⟨p2, p2, p487, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p491149 : Nat.Prime 491149 :=
  certify 491149 2 19 [2, 2, 3, 3, 7, 1949]
    ⟨p2, p2, p3, p3, p7, p1949, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1065151889407 : Nat.Prime 1065151889407 :=
  certify 1065151889407 5 40 [2, 3, 3, 3, 3, 11, 1217, 491149]
    ⟨p2, p3, p3, p3, p3, p11, p1217, p491149, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p10501 : Nat.Prime 10501 :=
  certify 10501 2 14 [2, 2, 3, 5, 5, 5, 7]
    ⟨p2, p2, p3, p5, p5, p5, p7, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p127873 : Nat.Prime 127873 :=
  certify 127873 15 17 [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 37]
    ⟨p2, p2, p2, p2, p2, p2, p2, p3, p3, p3, p37, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1168231104511 : Nat.Prime 1168231104511 :=
  certify 1168231104511 6 41 [2, 3, 5, 29, 10501, 127873]
    ⟨p2, p3, p5, p29, p10501, p127873, trivial⟩ rfl (by decide +kernel) (by decide +kernel)
theorem p79 : Nat.Prime 79 := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem p317 : Nat.Prime 317 :=
  certify 317 2 9 [2, 2, 79]
    ⟨p2, p2, p79, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1171 : Nat.Prime 1171 :=
  certify 1171 2 11 [2, 3, 3, 5, 13]
    ⟨p2, p3, p3, p5, p13, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p7027 : Nat.Prime 7027 :=
  certify 7027 2 13 [2, 3, 1171]
    ⟨p2, p3, p1171, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p448013413 : Nat.Prime 448013413 :=
  certify 448013413 5 29 [2, 2, 3, 3, 7, 11, 23, 7027]
    ⟨p2, p2, p3, p3, p7, p11, p23, p7027, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p4260607557631 : Nat.Prime 4260607557631 :=
  certify 4260607557631 6 42 [2, 3, 5, 317, 448013413]
    ⟨p2, p3, p5, p317, p448013413, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p82463372083 : Nat.Prime 82463372083 :=
  certify 82463372083 5 37 [2, 3, 3, 3, 3, 7, 13, 19, 37, 73, 109]
    ⟨p2, p3, p3, p3, p3, p7, p13, p19, p37, p73, p109, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p824633720831 : Nat.Prime 824633720831 :=
  certify 824633720831 7 40 [2, 5, 82463372083]
    ⟨p2, p5, p82463372083, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p167 : Nat.Prime 167 :=
  certify 167 5 8 [2, 83]
    ⟨p2, p83, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p101 : Nat.Prime 101 :=
  certify 101 2 7 [2, 2, 5, 5]
    ⟨p2, p2, p5, p5, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p607 : Nat.Prime 607 :=
  certify 607 3 10 [2, 3, 101]
    ⟨p2, p3, p101, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p3637 : Nat.Prime 3637 :=
  certify 3637 2 12 [2, 2, 3, 3, 101]
    ⟨p2, p2, p3, p3, p101, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p14549 : Nat.Prime 14549 :=
  certify 14549 2 14 [2, 2, 3637]
    ⟨p2, p2, p3637, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p170834359 : Nat.Prime 170834359 :=
  certify 170834359 6 28 [2, 3, 19, 103, 14549]
    ⟨p2, p3, p19, p103, p14549, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p34634616274943 : Nat.Prime 34634616274943 :=
  certify 34634616274943 5 45 [2, 167, 607, 170834359]
    ⟨p2, p167, p607, p170834359, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1753 : Nat.Prime 1753 :=
  certify 1753 7 11 [2, 2, 2, 3, 73]
    ⟨p2, p2, p2, p3, p73, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p7013 : Nat.Prime 7013 :=
  certify 7013 2 13 [2, 2, 1753]
    ⟨p2, p2, p1753, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p434807 : Nat.Prime 434807 :=
  certify 434807 5 19 [2, 31, 7013]
    ⟨p2, p31, p7013, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p281754937 : Nat.Prime 281754937 :=
  certify 281754937 5 29 [2, 2, 2, 3, 3, 3, 3, 434807]
    ⟨p2, p2, p2, p3, p3, p3, p3, p434807, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1127019749 : Nat.Prime 1127019749 :=
  certify 1127019749 2 31 [2, 2, 281754937]
    ⟨p2, p2, p281754937, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p49588868957 : Nat.Prime 49588868957 :=
  certify 49588868957 2 36 [2, 2, 11, 1127019749]
    ⟨p2, p2, p11, p1127019749, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p280375465082879 : Nat.Prime 280375465082879 :=
  certify 280375465082879 11 48 [2, 11, 257, 49588868957]
    ⟨p2, p11, p257, p49588868957, trivial⟩ rfl (by decide +kernel) (by decide +kernel)
theorem p53 : Nat.Prime 53 := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem p241 : Nat.Prime 241 :=
  certify 241 7 8 [2, 2, 2, 2, 3, 5]
    ⟨p2, p2, p2, p2, p3, p5, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p311 : Nat.Prime 311 :=
  certify 311 17 9 [2, 5, 31]
    ⟨p2, p5, p31, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1901 : Nat.Prime 1901 :=
  certify 1901 2 11 [2, 2, 5, 5, 19]
    ⟨p2, p2, p5, p5, p19, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p148279 : Nat.Prime 148279 :=
  certify 148279 6 18 [2, 3, 13, 1901]
    ⟨p2, p3, p13, p1901, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p4151813 : Nat.Prime 4151813 :=
  certify 4151813 2 22 [2, 2, 7, 148279]
    ⟨p2, p2, p7, p148279, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p32985348833279 : Nat.Prime 32985348833279 :=
  certify 32985348833279 13 45 [2, 53, 241, 311, 4151813]
    ⟨p2, p53, p241, p311, p4151813, trivial⟩ rfl (by decide +kernel) (by decide +kernel)
theorem p59 : Nat.Prime 59 := by decide +kernel
theorem p43 : Nat.Prime 43 := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem p10513 : Nat.Prime 10513 :=
  certify 10513 7 14 [2, 2, 2, 2, 3, 3, 73]
    ⟨p2, p2, p2, p2, p3, p3, p73, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p37636541 : Nat.Prime 37636541 :=
  certify 37636541 2 26 [2, 2, 5, 179, 10513]
    ⟨p2, p2, p5, p179, p10513, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p245992431977 : Nat.Prime 245992431977 :=
  certify 245992431977 3 38 [2, 2, 2, 19, 43, 37636541]
    ⟨p2, p2, p2, p19, p43, p37636541, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p145135534866431 : Nat.Prime 145135534866431 :=
  certify 145135534866431 7 48 [2, 5, 59, 245992431977]
    ⟨p2, p5, p59, p245992431977, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p2389 : Nat.Prime 2389 :=
  certify 2389 2 12 [2, 2, 3, 199]
    ⟨p2, p2, p3, p199, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p271 : Nat.Prime 271 :=
  certify 271 6 9 [2, 3, 3, 3, 5]
    ⟨p2, p3, p3, p3, p5, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1627 : Nat.Prime 1627 :=
  certify 1627 3 11 [2, 3, 271]
    ⟨p2, p3, p271, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p2143 : Nat.Prime 2143 :=
  certify 2143 3 12 [2, 3, 3, 7, 17]
    ⟨p2, p3, p3, p7, p17, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p20919967 : Nat.Prime 20919967 :=
  certify 20919967 3 25 [2, 3, 1627, 2143]
    ⟨p2, p3, p1627, p2143, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p502079209 : Nat.Prime 502079209 :=
  certify 502079209 19 29 [2, 2, 2, 3, 20919967]
    ⟨p2, p2, p2, p3, p20919967, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p26388279066623 : Nat.Prime 26388279066623 :=
  certify 26388279066623 5 45 [2, 11, 2389, 502079209]
    ⟨p2, p11, p2389, p502079209, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p16759 : Nat.Prime 16759 :=
  certify 16759 3 15 [2, 3, 3, 7, 7, 19]
    ⟨p2, p3, p3, p7, p7, p19, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p502771 : Nat.Prime 502771 :=
  certify 502771 10 19 [2, 3, 5, 16759]
    ⟨p2, p3, p5, p16759, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p2521 : Nat.Prime 2521 :=
  certify 2521 17 12 [2, 2, 2, 3, 3, 5, 7]
    ⟨p2, p2, p2, p3, p3, p5, p7, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p107 : Nat.Prime 107 :=
  certify 107 2 7 [2, 53]
    ⟨p2, p53, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1499 : Nat.Prime 1499 :=
  certify 1499 2 11 [2, 7, 107]
    ⟨p2, p7, p107, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p47969 : Nat.Prime 47969 :=
  certify 47969 3 16 [2, 2, 2, 2, 2, 1499]
    ⟨p2, p2, p2, p2, p2, p1499, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p241859699 : Nat.Prime 241859699 :=
  certify 241859699 2 28 [2, 2521, 47969]
    ⟨p2, p2521, p47969, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p243200085451859 : Nat.Prime 243200085451859 :=
  certify 243200085451859 2 48 [2, 502771, 241859699]
    ⟨p2, p502771, p241859699, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p17996806323437567 : Nat.Prime 17996806323437567 :=
  certify 17996806323437567 5 54 [2, 37, 243200085451859]
    ⟨p2, p37, p243200085451859, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p2711 : Nat.Prime 2711 :=
  certify 2711 7 12 [2, 5, 271]
    ⟨p2, p5, p271, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p16267 : Nat.Prime 16267 :=
  certify 16267 3 14 [2, 3, 2711]
    ⟨p2, p3, p2711, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p9436421633 : Nat.Prime 9436421633 :=
  certify 9436421633 3 34 [2, 2, 2, 2, 2, 2, 2, 2, 2, 11, 103, 16267]
    ⟨p2, p2, p2, p2, p2, p2, p2, p2, p2, p11, p103, p16267, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p471821081651 : Nat.Prime 471821081651 :=
  certify 471821081651 2 39 [2, 5, 5, 9436421633]
    ⟨p2, p5, p5, p9436421633, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p246290604621823 : Nat.Prime 246290604621823 :=
  certify 246290604621823 3 48 [2, 3, 3, 29, 471821081651]
    ⟨p2, p3, p3, p29, p471821081651, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p373 : Nat.Prime 373 :=
  certify 373 2 9 [2, 2, 3, 31]
    ⟨p2, p2, p3, p31, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p64157 : Nat.Prime 64157 :=
  certify 64157 2 16 [2, 2, 43, 373]
    ⟨p2, p2, p43, p373, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p449 : Nat.Prime 449 :=
  certify 449 3 9 [2, 2, 2, 2, 2, 2, 7]
    ⟨p2, p2, p2, p2, p2, p2, p7, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p3593 : Nat.Prime 3593 :=
  certify 3593 3 12 [2, 2, 2, 449]
    ⟨p2, p2, p2, p449, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p4621 : Nat.Prime 4621 :=
  certify 4621 2 13 [2, 2, 3, 5, 7, 11]
    ⟨p2, p2, p3, p5, p7, p11, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p33206507 : Nat.Prime 33206507 :=
  certify 33206507 2 25 [2, 3593, 4621]
    ⟨p2, p3593, p4621, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p2322168557862911 : Nat.Prime 2322168557862911 :=
  certify 2322168557862911 14 52 [2, 5, 109, 64157, 33206507]
    ⟨p2, p5, p109, p64157, p33206507, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p421 : Nat.Prime 421 :=
  certify 421 2 9 [2, 2, 3, 5, 7]
    ⟨p2, p2, p3, p5, p7, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p4211 : Nat.Prime 4211 :=
  certify 4211 6 13 [2, 5, 421]
    ⟨p2, p5, p421, trivial⟩ rfl (by decide +kernel) (by decide +kernel)
theorem p67 : Nat.Prime 67 := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem p3169 : Nat.Prime 3169 :=
  certify 3169 7 12 [2, 2, 2, 2, 2, 3, 3, 11]
    ⟨p2, p2, p2, p2, p2, p3, p3, p11, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p57559066717 : Nat.Prime 57559066717 :=
  certify 57559066717 2 36 [2, 2, 3, 19, 29, 41, 67, 3169]
    ⟨p2, p2, p3, p19, p29, p41, p67, p3169, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p4362862139015167 : Nat.Prime 4362862139015167 :=
  certify 4362862139015167 3 52 [2, 3, 3, 4211, 57559066717]
    ⟨p2, p3, p3, p4211, p57559066717, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1009 : Nat.Prime 1009 :=
  certify 1009 11 10 [2, 2, 2, 2, 3, 3, 7]
    ⟨p2, p2, p2, p2, p3, p3, p7, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p379 : Nat.Prime 379 :=
  certify 379 2 9 [2, 3, 3, 3, 7]
    ⟨p2, p3, p3, p3, p7, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p137 : Nat.Prime 137 :=
  certify 137 3 8 [2, 2, 2, 17]
    ⟨p2, p2, p2, p17, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p393191 : Nat.Prime 393191 :=
  certify 393191 7 19 [2, 5, 7, 41, 137]
    ⟨p2, p5, p7, p41, p137, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p153344491 : Nat.Prime 153344491 :=
  certify 153344491 14 28 [2, 3, 5, 13, 393191]
    ⟨p2, p3, p5, p13, p393191, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p232470248357 : Nat.Prime 232470248357 :=
  certify 232470248357 2 38 [2, 2, 379, 153344491]
    ⟨p2, p2, p379, p153344491, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1407374883553279 : Nat.Prime 1407374883553279 :=
  certify 1407374883553279 3 51 [2, 3, 1009, 232470248357]
    ⟨p2, p3, p1009, p232470248357, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p2753 : Nat.Prime 2753 :=
  certify 2753 3 12 [2, 2, 2, 2, 2, 2, 43]
    ⟨p2, p2, p2, p2, p2, p2, p43, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p4201 : Nat.Prime 4201 :=
  certify 4201 11 13 [2, 2, 2, 3, 5, 5, 7]
    ⟨p2, p2, p2, p3, p5, p5, p7, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p67217 : Nat.Prime 67217 :=
  certify 67217 3 17 [2, 2, 2, 2, 4201]
    ⟨p2, p2, p2, p2, p4201, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p192912791 : Nat.Prime 192912791 :=
  certify 192912791 11 28 [2, 5, 7, 41, 67217]
    ⟨p2, p5, p7, p41, p67217, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p40897511693 : Nat.Prime 40897511693 :=
  certify 40897511693 2 36 [2, 2, 53, 192912791]
    ⟨p2, p2, p53, p192912791, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p73786413344884785151 : Nat.Prime 73786413344884785151 :=
  certify 73786413344884785151 15 66 [2, 3, 5, 5, 17, 257, 2753, 40897511693]
    ⟨p2, p3, p5, p5, p17, p257, p2753, p40897511693, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p193 : Nat.Prime 193 :=
  certify 193 5 8 [2, 2, 2, 2, 2, 2, 3]
    ⟨p2, p2, p2, p2, p2, p2, p3, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p773 : Nat.Prime 773 :=
  certify 773 2 10 [2, 2, 193]
    ⟨p2, p2, p193, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p197 : Nat.Prime 197 :=
  certify 197 2 8 [2, 2, 7, 7]
    ⟨p2, p2, p7, p7, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p3547 : Nat.Prime 3547 :=
  certify 3547 2 12 [2, 3, 3, 197]
    ⟨p2, p3, p3, p197, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p2575123 : Nat.Prime 2575123 :=
  certify 2575123 2 22 [2, 3, 11, 11, 3547]
    ⟨p2, p3, p11, p11, p3547, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p104076171169 : Nat.Prime 104076171169 :=
  certify 104076171169 7 37 [2, 2, 2, 2, 2, 3, 421, 2575123]
    ⟨p2, p2, p2, p2, p2, p3, p421, p2575123, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p922449793676161843 : Nat.Prime 922449793676161843 :=
  certify 922449793676161843 3 60 [2, 3, 3, 7, 7, 13, 773, 104076171169]
    ⟨p2, p3, p3, p7, p7, p13, p773, p104076171169, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p9224497936761618431 : Nat.Prime 9224497936761618431 :=
  certify 9224497936761618431 7 64 [2, 5, 922449793676161843]
    ⟨p2, p5, p922449793676161843, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p9283 : Nat.Prime 9283 :=
  certify 9283 2 14 [2, 3, 7, 13, 17]
    ⟨p2, p3, p7, p13, p17, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p367 : Nat.Prime 367 :=
  certify 367 6 9 [2, 3, 61]
    ⟨p2, p3, p61, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p2367151 : Nat.Prime 2367151 :=
  certify 2367151 12 22 [2, 3, 5, 5, 43, 367]
    ⟨p2, p3, p5, p5, p43, p367, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p142029061 : Nat.Prime 142029061 :=
  certify 142029061 2 28 [2, 2, 3, 5, 2367151]
    ⟨p2, p2, p3, p5, p2367151, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p3129184271953 : Nat.Prime 3129184271953 :=
  certify 3129184271953 7 42 [2, 2, 2, 2, 3, 3, 3, 3, 17, 142029061]
    ⟨p2, p2, p2, p2, p3, p3, p3, p3, p17, p142029061, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p290482175965396991 : Nat.Prime 290482175965396991 :=
  certify 290482175965396991 7 59 [2, 5, 9283, 3129184271953]
    ⟨p2, p5, p9283, p3129184271953, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p113 : Nat.Prime 113 :=
  certify 113 3 7 [2, 2, 2, 2, 7]
    ⟨p2, p2, p2, p2, p7, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p8363 : Nat.Prime 8363 :=
  certify 8363 2 14 [2, 37, 113]
    ⟨p2, p37, p113, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p359 : Nat.Prime 359 :=
  certify 359 7 9 [2, 179]
    ⟨p2, p179, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p719 : Nat.Prime 719 :=
  certify 719 11 10 [2, 359]
    ⟨p2, p359, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1439 : Nat.Prime 1439 :=
  certify 1439 7 11 [2, 719]
    ⟨p2, p719, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p86341 : Nat.Prime 86341 :=
  certify 86341 2 17 [2, 2, 3, 5, 1439]
    ⟨p2, p2, p3, p5, p1439, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p3133142209 : Nat.Prime 3133142209 :=
  certify 3133142209 11 32 [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 7, 86341]
    ⟨p2, p2, p2, p2, p2, p2, p3, p3, p3, p3, p7, p86341, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p2567841892798967 : Nat.Prime 2567841892798967 :=
  certify 2567841892798967 5 52 [2, 7, 7, 8363, 3133142209]
    ⟨p2, p7, p7, p8363, p3133142209, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p292733975779082239 : Nat.Prime 292733975779082239 :=
  certify 292733975779082239 3 59 [2, 3, 19, 2567841892798967]
    ⟨p2, p3, p19, p2567841892798967, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p14449 : Nat.Prime 14449 :=
  certify 14449 22 14 [2, 2, 2, 2, 3, 7, 43]
    ⟨p2, p2, p2, p2, p3, p7, p43, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p4591 : Nat.Prime 4591 :=
  certify 4591 11 13 [2, 3, 3, 3, 5, 17]
    ⟨p2, p3, p3, p3, p5, p17, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p211187 : Nat.Prime 211187 :=
  certify 211187 2 18 [2, 23, 4591]
    ⟨p2, p23, p4591, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1266277253 : Nat.Prime 1266277253 :=
  certify 1266277253 2 31 [2, 2, 1499, 211187]
    ⟨p2, p2, p1499, p211187, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p367220403371 : Nat.Prime 367220403371 :=
  certify 367220403371 2 39 [2, 5, 29, 1266277253]
    ⟨p2, p5, p29, p1266277253, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1502665890594133 : Nat.Prime 1502665890594133 :=
  certify 1502665890594133 5 51 [2, 2, 3, 11, 31, 367220403371]
    ⟨p2, p2, p3, p11, p31, p367220403371, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p18889456924279326113791 : Nat.Prime 18889456924279326113791 :=
  certify 18889456924279326113791 15 74 [2, 3, 5, 29, 14449, 1502665890594133]
    ⟨p2, p3, p5, p29, p14449, p1502665890594133, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p6163 : Nat.Prime 6163 :=
  certify 6163 3 13 [2, 3, 13, 79]
    ⟨p2, p3, p13, p79, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p2237 : Nat.Prime 2237 :=
  certify 2237 2 12 [2, 2, 13, 43]
    ⟨p2, p2, p13, p43, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p239 : Nat.Prime 239 :=
  certify 239 7 8 [2, 7, 17]
    ⟨p2, p7, p17, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p479 : Nat.Prime 479 :=
  certify 479 13 9 [2, 239]
    ⟨p2, p239, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p11497 : Nat.Prime 11497 :=
  certify 11497 7 14 [2, 2, 2, 3, 479]
    ⟨p2, p2, p2, p3, p479, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p59410402591 : Nat.Prime 59410402591 :=
  certify 59410402591 7 36 [2, 3, 5, 7, 11, 2237, 11497]
    ⟨p2, p3, p5, p7, p11, p2237, p11497, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p90071992547409919 : Nat.Prime 90071992547409919 :=
  certify 90071992547409919 6 57 [2, 3, 41, 6163, 59410402591]
    ⟨p2, p3, p41, p6163, p59410402591, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p2399 : Nat.Prime 2399 :=
  certify 2399 11 12 [2, 11, 109]
    ⟨p2, p11, p109, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p28793 : Nat.Prime 28793 :=
  certify 28793 3 15 [2, 2, 2, 59, 61]
    ⟨p2, p2, p2, p59, p61, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p172759 : Nat.Prime 172759 :=
  certify 172759 6 18 [2, 3, 28793]
    ⟨p2, p3, p28793, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p64654019197 : Nat.Prime 64654019197 :=
  certify 64654019197 2 36 [2, 2, 3, 13, 2399, 172759]
    ⟨p2, p2, p3, p13, p2399, p172759, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p108086391056891903 : Nat.Prime 108086391056891903 :=
  certify 108086391056891903 5 57 [2, 61, 71, 193, 64654019197]
    ⟨p2, p61, p71, p193, p64654019197, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p277 : Nat.Prime 277 :=
  certify 277 5 9 [2, 2, 3, 23]
    ⟨p2, p2, p3, p23, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p2664229 : Nat.Prime 2664229 :=
  certify 2664229 2 22 [2, 2, 3, 7, 7, 23, 197]
    ⟨p2, p2, p3, p7, p7, p23, p197, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p491 : Nat.Prime 491 :=
  certify 491 2 9 [2, 5, 7, 7]
    ⟨p2, p5, p7, p7, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p983 : Nat.Prime 983 :=
  certify 983 5 10 [2, 491]
    ⟨p2, p491, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p9000349 : Nat.Prime 9000349 :=
  certify 9000349 2 24 [2, 2, 3, 7, 109, 983]
    ⟨p2, p2, p3, p7, p109, p983, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p2377900603251621887 : Nat.Prime 2377900603251621887 :=
  certify 2377900603251621887 5 62 [2, 179, 277, 2664229, 9000349]
    ⟨p2, p179, p277, p2664229, p9000349, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p2609 : Nat.Prime 2609 :=
  certify 2609 3 12 [2, 2, 2, 2, 163]
    ⟨p2, p2, p2, p2, p163, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p5437 : Nat.Prime 5437 :=
  certify 5437 5 13 [2, 2, 3, 3, 151]
    ⟨p2, p2, p3, p3, p151, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p181 : Nat.Prime 181 :=
  certify 181 2 8 [2, 2, 3, 3, 5]
    ⟨p2, p2, p3, p3, p5, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p412846883 : Nat.Prime 412846883 :=
  certify 412846883 2 29 [2, 7, 181, 191, 853]
    ⟨p2, p7, p181, p191, p853, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p198166503841 : Nat.Prime 198166503841 :=
  certify 198166503841 7 38 [2, 2, 2, 2, 2, 3, 5, 412846883]
    ⟨p2, p2, p2, p2, p2, p3, p5, p412846883, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p129291753766022041 : Nat.Prime 129291753766022041 :=
  certify 129291753766022041 11 57 [2, 2, 2, 3, 5, 5437, 198166503841]
    ⟨p2, p2, p2, p3, p5, p5437, p198166503841, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p4722510598057721069567 : Nat.Prime 4722510598057721069567 :=
  certify 4722510598057721069567 5 73 [2, 7, 2609, 129291753766022041]
    ⟨p2, p7, p2609, p129291753766022041, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p233 : Nat.Prime 233 :=
  certify 233 3 8 [2, 2, 2, 29]
    ⟨p2, p2, p2, p29, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p7457 : Nat.Prime 7457 :=
  certify 7457 3 13 [2, 2, 2, 2, 2, 233]
    ⟨p2, p2, p2, p2, p2, p233, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p571 : Nat.Prime 571 :=
  certify 571 3 10 [2, 3, 5, 19]
    ⟨p2, p3, p5, p19, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p43397 : Nat.Prime 43397 :=
  certify 43397 2 16 [2, 2, 19, 571]
    ⟨p2, p2, p19, p571, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p173 : Nat.Prime 173 :=
  certify 173 2 8 [2, 2, 43]
    ⟨p2, p2, p43, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1039 : Nat.Prime 1039 :=
  certify 1039 3 11 [2, 3, 173]
    ⟨p2, p3, p173, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1223 : Nat.Prime 1223 :=
  certify 1223 5 11 [2, 13, 47]
    ⟨p2, p13, p47, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p2851 : Nat.Prime 2851 :=
  certify 2851 2 12 [2, 3, 5, 5, 19]
    ⟨p2, p3, p5, p5, p19, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p50718600059 : Nat.Prime 50718600059 :=
  certify 50718600059 6 36 [2, 7, 1039, 1223, 2851]
    ⟨p2, p7, p1039, p1223, p2851, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p295436135555504537599 : Nat.Prime 295436135555504537599 :=
  certify 295436135555504537599 3 69 [2, 3, 3, 7457, 43397, 50718600059]
    ⟨p2, p3, p3, p7457, p43397, p50718600059, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p40387 : Nat.Prime 40387 :=
  certify 40387 2 16 [2, 3, 53, 127]
    ⟨p2, p3, p53, p127, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p293 : Nat.Prime 293 :=
  certify 293 2 9 [2, 2, 73]
    ⟨p2, p2, p73, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p587 : Nat.Prime 587 :=
  certify 587 2 10 [2, 293]
    ⟨p2, p293, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p895651 : Nat.Prime 895651 :=
  certify 895651 2 20 [2, 3, 5, 5, 7, 853]
    ⟨p2, p3, p5, p5, p7, p853, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p82016553373 : Nat.Prime 82016553373 :=
  certify 82016553373 2 37 [2, 2, 3, 13, 587, 895651]
    ⟨p2, p2, p3, p13, p587, p895651, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p74363437047141629951 : Nat.Prime 74363437047141629951 :=
  certify 74363437047141629951 11 67 [2, 5, 5, 449, 40387, 82016553373]
    ⟨p2, p5, p5, p449, p40387, p82016553373, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p251 : Nat.Prime 251 :=
  certify 251 6 8 [2, 5, 5, 5]
    ⟨p2, p5, p5, p5, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p503 : Nat.Prime 503 :=
  certify 503 5 9 [2, 251]
    ⟨p2, p251, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p997 : Nat.Prime 997 :=
  certify 997 7 10 [2, 2, 3, 83]
    ⟨p2, p2, p3, p83, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p3989 : Nat.Prime 3989 :=
  certify 3989 2 12 [2, 2, 997]
    ⟨p2, p2, p997, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p6373 : Nat.Prime 6373 :=
  certify 6373 2 13 [2, 2, 3, 3, 3, 59]
    ⟨p2, p2, p3, p3, p3, p59, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p38239 : Nat.Prime 38239 :=
  certify 38239 13 16 [2, 3, 6373]
    ⟨p2, p3, p6373, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p3441511 : Nat.Prime 3441511 :=
  certify 3441511 6 22 [2, 3, 3, 5, 38239]
    ⟨p2, p3, p3, p5, p38239, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p5993781522420917 : Nat.Prime 5993781522420917 :=
  certify 5993781522420917 5 53 [2, 2, 7, 31, 503, 3989, 3441511]
    ⟨p2, p2, p7, p31, p503, p3989, p3441511, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p19599665578316398591 : Nat.Prime 19599665578316398591 :=
  certify 19599665578316398591 3 65 [2, 3, 5, 109, 5993781522420917]
    ⟨p2, p3, p5, p109, p5993781522420917, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1321 : Nat.Prime 1321 :=
  certify 1321 13 11 [2, 2, 2, 3, 5, 11]
    ⟨p2, p2, p2, p3, p5, p11, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p2305843009213693951 : Nat.Prime 2305843009213693951 :=
  certify 2305843009213693951 37 61 [2, 3, 3, 5, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321]
    ⟨p2, p3, p3, p5, p5, p7, p11, p13, p31, p41, p61, p151, p331, p1321, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p22501 : Nat.Prime 22501 :=
  certify 22501 2 15 [2, 2, 3, 3, 5, 5, 5, 5]
    ⟨p2, p2, p3, p3, p5, p5, p5, p5, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p654053 : Nat.Prime 654053 :=
  certify 654053 2 20 [2, 2, 7, 7, 47, 71]
    ⟨p2, p2, p7, p7, p47, p71, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p23545909 : Nat.Prime 23545909 :=
  certify 23545909 2 25 [2, 2, 3, 3, 654053]
    ⟨p2, p2, p3, p3, p654053, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p94183637 : Nat.Prime 94183637 :=
  certify 94183637 2 27 [2, 2, 23545909]
    ⟨p2, p2, p23545909, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p41453 : Nat.Prime 41453 :=
  certify 41453 2 16 [2, 2, 43, 241]
    ⟨p2, p2, p43, p241, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1782893531 : Nat.Prime 1782893531 :=
  certify 1782893531 2 31 [2, 5, 11, 17, 23, 41453]
    ⟨p2, p5, p11, p17, p23, p41453, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p37783543548975589097471 : Nat.Prime 37783543548975589097471 :=
  certify 37783543548975589097471 7 76 [2, 5, 22501, 94183637, 1782893531]
    ⟨p2, p5, p22501, p94183637, p1782893531, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p285823 : Nat.Prime 285823 :=
  certify 285823 3 19 [2, 3, 3, 3, 67, 79]
    ⟨p2, p3, p3, p3, p67, p79, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p13147859 : Nat.Prime 13147859 :=
  certify 13147859 2 24 [2, 23, 285823]
    ⟨p2, p23, p285823, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p184070027 : Nat.Prime 184070027 :=
  certify 184070027 2 28 [2, 7, 13147859]
    ⟨p2, p7, p13147859, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p347 : Nat.Prime 347 :=
  certify 347 2 9 [2, 173]
    ⟨p2, p173, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p25679 : Nat.Prime 25679 :=
  certify 25679 11 15 [2, 37, 347]
    ⟨p2, p37, p347, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p10631107 : Nat.Prime 10631107 :=
  certify 10631107 2 24 [2, 3, 3, 23, 25679]
    ⟨p2, p3, p3, p23, p25679, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p63786643 : Nat.Prime 63786643 :=
  certify 63786643 7 26 [2, 3, 10631107]
    ⟨p2, p3, p10631107, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p83010348331692982271 : Nat.Prime 83010348331692982271 :=
  certify 83010348331692982271 11 67 [2, 5, 7, 101, 184070027, 63786643]
    ⟨p2, p5, p7, p101, p184070027, p63786643, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1693 : Nat.Prime 1693 :=
  certify 1693 2 11 [2, 2, 3, 3, 47]
    ⟨p2, p2, p3, p3, p47, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p8353 : Nat.Prime 8353 :=
  certify 8353 5 14 [2, 2, 2, 2, 2, 3, 3, 29]
    ⟨p2, p2, p2, p2, p2, p3, p3, p29, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p33413 : Nat.Prime 33413 :=
  certify 33413 2 16 [2, 2, 8353]
    ⟨p2, p2, p8353, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p2357 : Nat.Prime 2357 :=
  certify 2357 2 12 [2, 2, 19, 31]
    ⟨p2, p2, p19, p31, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p10922339 : Nat.Prime 10922339 :=
  certify 10922339 2 24 [2, 7, 331, 2357]
    ⟨p2, p7, p331, p2357, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p21844679 : Nat.Prime 21844679 :=
  certify 21844679 31 25 [2, 10922339]
    ⟨p2, p10922339, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p88971434439113593 : Nat.Prime 88971434439113593 :=
  certify 88971434439113593 5 57 [2, 2, 2, 3, 3, 1693, 33413, 21844679]
    ⟨p2, p2, p2, p3, p3, p1693, p33413, p21844679, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p55340232221128654847 : Nat.Prime 55340232221128654847 :=
  certify 55340232221128654847 5 66 [2, 311, 88971434439113593]
    ⟨p2, p311, p88971434439113593, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p13763 : Nat.Prime 13763 :=
  certify 13763 2 14 [2, 7, 983]
    ⟨p2, p7, p983, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p46271207 : Nat.Prime 46271207 :=
  certify 46271207 5 26 [2, 41, 41, 13763]
    ⟨p2, p41, p41, p13763, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1733 : Nat.Prime 1733 :=
  certify 1733 2 11 [2, 2, 433]
    ⟨p2, p2, p433, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p10399 : Nat.Prime 10399 :=
  certify 10399 6 14 [2, 3, 1733]
    ⟨p2, p3, p1733, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p593 : Nat.Prime 593 :=
  certify 593 3 10 [2, 2, 2, 2, 37]
    ⟨p2, p2, p2, p2, p37, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1187 : Nat.Prime 1187 :=
  certify 1187 2 11 [2, 593]
    ⟨p2, p593, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p16619 : Nat.Prime 16619 :=
  certify 16619 2 15 [2, 7, 1187]
    ⟨p2, p7, p1187, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p159542401 : Nat.Prime 159542401 :=
  certify 159542401 11 28 [2, 2, 2, 2, 2, 2, 2, 3, 5, 5, 16619]
    ⟨p2, p2, p2, p2, p2, p2, p2, p3, p5, p5, p16619, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1632536125151017 : Nat.Prime 1632536125151017 :=
  certify 1632536125151017 5 51 [2, 2, 2, 3, 41, 10399, 159542401]
    ⟨p2, p2, p2, p3, p41, p10399, p159542401, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p151078833963681227735039 : Nat.Prime 151078833963681227735039 :=
  certify 151078833963681227735039 17 77 [2, 46271207, 1632536125151017]
    ⟨p2, p46271207, p1632536125151017, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p601 : Nat.Prime 601 :=
  certify 601 7 10 [2, 2, 2, 3, 5, 5]
    ⟨p2, p2, p2, p3, p5, p5, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p31253 : Nat.Prime 31253 :=
  certify 31253 2 15 [2, 2, 13, 601]
    ⟨p2, p2, p13, p601, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p661 : Nat.Prime 661 :=
  certify 661 2 10 [2, 2, 3, 5, 11]
    ⟨p2, p2, p3, p5, p11, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p27763 : Nat.Prime 27763 :=
  certify 27763 3 15 [2, 3, 7, 661]
    ⟨p2, p3, p7, p661, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1745071129 : Nat.Prime 1745071129 :=
  certify 1745071129 11 31 [2, 2, 2, 3, 3, 3, 3, 97, 27763]
    ⟨p2, p2, p2, p3, p3, p3, p3, p97, p27763, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p785282008051 : Nat.Prime 785282008051 :=
  certify 785282008051 2 40 [2, 3, 3, 5, 5, 1745071129]
    ⟨p2, p3, p3, p5, p5, p1745071129, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p4648579506574807007231 : Nat.Prime 4648579506574807007231 :=
  certify 4648579506574807007231 11 72 [2, 5, 13, 31, 47, 31253, 785282008051]
    ⟨p2, p5, p13, p31, p47, p31253, p785282008051, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p136949 : Nat.Prime 136949 :=
  certify 136949 3 18 [2, 2, 7, 67, 73]
    ⟨p2, p2, p7, p67, p73, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p283 : Nat.Prime 283 :=
  certify 283 3 9 [2, 3, 47]
    ⟨p2, p3, p47, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p23827 : Nat.Prime 23827 :=
  certify 23827 2 15 [2, 3, 11, 19, 19]
    ⟨p2, p3, p11, p19, p19, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p63586876631 : Nat.Prime 63586876631 :=
  certify 63586876631 17 36 [2, 5, 23, 41, 283, 23827]
    ⟨p2, p5, p23, p41, p283, p23827, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p758464264454569 : Nat.Prime 758464264454569 :=
  certify 758464264454569 23 50 [2, 2, 2, 3, 7, 71, 63586876631]
    ⟨p2, p2, p2, p3, p7, p71, p63586876631, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p75410289773324647006207 : Nat.Prime 75410289773324647006207 :=
  certify 75410289773324647006207 5 76 [2, 3, 11, 11, 136949, 758464264454569]
    ⟨p2, p3, p11, p11, p136949, p758464264454569, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p28183 : Nat.Prime 28183 :=
  certify 28183 3 15 [2, 3, 7, 11, 61]
    ⟨p2, p3, p7, p11, p61, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p2367289 : Nat.Prime 2367289 :=
  certify 2367289 13 22 [2, 2, 2, 3, 3, 7, 7, 11, 61]
    ⟨p2, p2, p2, p3, p3, p7, p7, p11, p61, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p207966338651 : Nat.Prime 207966338651 :=
  certify 207966338651 2 38 [2, 5, 5, 7, 251, 2367289]
    ⟨p2, p5, p5, p7, p251, p2367289, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p845196273922692183133 : Nat.Prime 845196273922692183133 :=
  certify 845196273922692183133 2 70 [2, 2, 3, 61, 197, 28183, 207966338651]
    ⟨p2, p2, p3, p61, p197, p28183, p207966338651, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p18594318026299228028927 : Nat.Prime 18594318026299228028927 :=
  certify 18594318026299228028927 5 74 [2, 11, 845196273922692183133]
    ⟨p2, p11, p845196273922692183133, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p6917 : Nat.Prime 6917 :=
  certify 6917 2 13 [2, 2, 7, 13, 19]
    ⟨p2, p2, p7, p13, p19, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p55337 : Nat.Prime 55337 :=
  certify 55337 3 16 [2, 2, 2, 6917]
    ⟨p2, p2, p2, p6917, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p7415159 : Nat.Prime 7415159 :=
  certify 7415159 13 23 [2, 67, 55337]
    ⟨p2, p67, p55337, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p106244398153 : Nat.Prime 106244398153 :=
  certify 106244398153 5 37 [2, 2, 2, 3, 3, 199, 7415159]
    ⟨p2, p2, p2, p3, p3, p199, p7415159, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p691 : Nat.Prime 691 :=
  certify 691 3 10 [2, 3, 5, 23]
    ⟨p2, p3, p5, p23, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1607 : Nat.Prime 1607 :=
  certify 1607 5 11 [2, 11, 73]
    ⟨p2, p11, p73, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p727 : Nat.Prime 727 :=
  certify 727 5 10 [2, 3, 11, 11]
    ⟨p2, p3, p11, p11, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p6469 : Nat.Prime 6469 :=
  certify 6469 2 13 [2, 2, 3, 7, 7, 11]
    ⟨p2, p2, p3, p7, p7, p11, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p375203 : Nat.Prime 375203 :=
  certify 375203 2 19 [2, 29, 6469]
    ⟨p2, p29, p6469, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p605555129821 : Nat.Prime 605555129821 :=
  certify 605555129821 7 40 [2, 2, 3, 5, 37, 727, 375203]
    ⟨p2, p2, p3, p5, p37, p727, p375203, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p9414031503702584879 : Nat.Prime 9414031503702584879 :=
  certify 9414031503702584879 7 64 [2, 7, 691, 1607, 605555129821]
    ⟨p2, p7, p691, p1607, p605555129821, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1329227995784916463199617418985996287 : Nat.Prime 1329227995784916463199617418985996287 :=
  certify 1329227995784916463199617418985996287 5 121 [2, 7, 7, 71, 191, 106244398153, 9414031503702584879]
    ⟨p2, p7, p7, p71, p191, p106244398153, p9414031503702584879, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p617 : Nat.Prime 617 :=
  certify 617 3 10 [2, 2, 2, 7, 11]
    ⟨p2, p2, p2, p7, p11, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p4297 : Nat.Prime 4297 :=
  certify 4297 5 13 [2, 2, 2, 3, 179]
    ⟨p2, p2, p2, p3, p179, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p9241 : Nat.Prime 9241 :=
  certify 9241 13 14 [2, 2, 2, 3, 5, 7, 11]
    ⟨p2, p2, p2, p3, p5, p7, p11, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p20129 : Nat.Prime 20129 :=
  certify 20129 3 15 [2, 2, 2, 2, 2, 17, 37]
    ⟨p2, p2, p2, p2, p2, p17, p37, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p16832686104444763253 : Nat.Prime 16832686104444763253 :=
  certify 16832686104444763253 2 64 [2, 2, 7, 23, 53, 617, 4297, 9241, 20129]
    ⟨p2, p2, p7, p23, p53, p617, p4297, p9241, p20129, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1207745227993911763402751 : Nat.Prime 1207745227993911763402751 :=
  certify 1207745227993911763402751 7 80 [2, 5, 5, 5, 7, 41, 16832686104444763253]
    ⟨p2, p5, p5, p5, p7, p41, p16832686104444763253, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p6427 : Nat.Prime 6427 :=
  certify 6427 3 13 [2, 3, 3, 3, 7, 17]
    ⟨p2, p3, p3, p3, p7, p17, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p42842383 : Nat.Prime 42842383 :=
  certify 42842383 3 26 [2, 3, 11, 101, 6427]
    ⟨p2, p3, p11, p101, p6427, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1163 : Nat.Prime 1163 :=
  certify 1163 5 11 [2, 7, 83]
    ⟨p2, p7, p83, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p4637 : Nat.Prime 4637 :=
  certify 4637 2 13 [2, 2, 19, 61]
    ⟨p2, p2, p19, p61, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p185177574813631 : Nat.Prime 185177574813631 :=
  certify 185177574813631 3 48 [2, 3, 5, 7, 7, 7, 47, 71, 1163, 4637]
    ⟨p2, p3, p5, p7, p7, p7, p47, p71, p1163, p4637, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p79334485831767329226731 : Nat.Prime 79334485831767329226731 :=
  certify 79334485831767329226731 10 77 [2, 5, 42842383, 185177574813631]
    ⟨p2, p5, p42842383, p185177574813631, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p618967658459448702626955263 : Nat.Prime 618967658459448702626955263 :=
  certify 618967658459448702626955263 5 89 [2, 47, 83, 79334485831767329226731]
    ⟨p2, p47, p83, p79334485831767329226731, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1093 : Nat.Prime 1093 :=
  certify 1093 5 11 [2, 2, 3, 7, 13]
    ⟨p2, p2, p3, p7, p13, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p4373 : Nat.Prime 4373 :=
  certify 4373 2 13 [2, 2, 1093]
    ⟨p2, p2, p1093, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p8747 : Nat.Prime 8747 :=
  certify 8747 2 14 [2, 4373]
    ⟨p2, p4373, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p699761 : Nat.Prime 699761 :=
  certify 699761 3 20 [2, 2, 2, 2, 5, 8747]
    ⟨p2, p2, p2, p2, p5, p8747, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p659 : Nat.Prime 659 :=
  certify 659 2 10 [2, 7, 47]
    ⟨p2, p7, p47, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p8407237 : Nat.Prime 8407237 :=
  certify 8407237 6 24 [2, 2, 3, 23, 83, 367]
    ⟨p2, p2, p3, p23, p83, p367, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p465391011373 : Nat.Prime 465391011373 :=
  certify 465391011373 2 39 [2, 2, 3, 7, 659, 8407237]
    ⟨p2, p2, p3, p7, p659, p8407237, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p5623784981431333 : Nat.Prime 5623784981431333 :=
  certify 5623784981431333 2 53 [2, 2, 3, 19, 53, 465391011373]
    ⟨p2, p2, p3, p19, p53, p465391011373, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p23611832414348226068479 : Nat.Prime 23611832414348226068479 :=
  certify 23611832414348226068479 6 75 [2, 3, 699761, 5623784981431333]
    ⟨p2, p3, p699761, p5623784981431333, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1297 : Nat.Prime 1297 :=
  certify 1297 10 11 [2, 2, 2, 2, 3, 3, 3, 3]
    ⟨p2, p2, p2, p2, p3, p3, p3, p3, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p9623 : Nat.Prime 9623 :=
  certify 9623 5 14 [2, 17, 283]
    ⟨p2, p17, p283, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p5485111 : Nat.Prime 5485111 :=
  certify 5485111 7 23 [2, 3, 5, 19, 9623]
    ⟨p2, p3, p5, p19, p9623, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p10915370891 : Nat.Prime 10915370891 :=
  certify 10915370891 2 34 [2, 5, 199, 5485111]
    ⟨p2, p5, p199, p5485111, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p4530315534600641 : Nat.Prime 4530315534600641 :=
  certify 4530315534600641 3 53 [2, 2, 2, 2, 2, 2, 5, 1297, 10915370891]
    ⟨p2, p2, p2, p2, p2, p2, p5, p1297, p10915370891, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p28187623256285188303 : Nat.Prime 28187623256285188303 :=
  certify 28187623256285188303 3 65 [2, 3, 17, 61, 4530315534600641]
    ⟨p2, p3, p17, p61, p4530315534600641, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p141670994486089356410879 : Nat.Prime 141670994486089356410879 :=
  certify 141670994486089356410879 7 77 [2, 7, 359, 28187623256285188303]
    ⟨p2, p7, p359, p28187623256285188303, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p809 : Nat.Prime 809 :=
  certify 809 3 10 [2, 2, 2, 101]
    ⟨p2, p2, p2, p101, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p6473 : Nat.Prime 6473 :=
  certify 6473 3 13 [2, 2, 2, 809]
    ⟨p2, p2, p2, p809, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1621175797 : Nat.Prime 1621175797 :=
  certify 1621175797 2 31 [2, 2, 3, 3, 3, 3, 773, 6473]
    ⟨p2, p2, p3, p3, p3, p3, p773, p6473, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p506929 : Nat.Prime 506929 :=
  certify 506929 7 19 [2, 2, 2, 2, 3, 59, 179]
    ⟨p2, p2, p2, p2, p3, p59, p179, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p971 : Nat.Prime 971 :=
  certify 971 6 10 [2, 5, 97]
    ⟨p2, p5, p97, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p119923 : Nat.Prime 119923 :=
  certify 119923 3 17 [2, 3, 11, 23, 79]
    ⟨p2, p3, p11, p23, p79, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1918769 : Nat.Prime 1918769 :=
  certify 1918769 3 21 [2, 2, 2, 2, 119923]
    ⟨p2, p2, p2, p2, p119923, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p547758661507 : Nat.Prime 547758661507 :=
  certify 547758661507 2 39 [2, 3, 7, 7, 971, 1918769]
    ⟨p2, p3, p7, p7, p971, p1918769, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p6108844511419804067 : Nat.Prime 6108844511419804067 :=
  certify 6108844511419804067 2 63 [2, 11, 506929, 547758661507]
    ⟨p2, p11, p506929, p547758661507, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p19807021739100152919805132799 : Nat.Prime 19807021739100152919805132799 :=
  certify 19807021739100152919805132799 7 94 [2, 1621175797, 6108844511419804067]
    ⟨p2, p1621175797, p6108844511419804067, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p191161 : Nat.Prime 191161 :=
  certify 191161 28 18 [2, 2, 2, 3, 3, 3, 3, 5, 59]
    ⟨p2, p2, p2, p3, p3, p3, p3, p5, p59, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p16103 : Nat.Prime 16103 :=
  certify 16103 5 14 [2, 83, 97]
    ⟨p2, p83, p97, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p869563 : Nat.Prime 869563 :=
  certify 869563 2 20 [2, 3, 3, 3, 16103]
    ⟨p2, p3, p3, p3, p16103, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p2137 : Nat.Prime 2137 :=
  certify 2137 10 12 [2, 2, 2, 3, 89]
    ⟨p2, p2, p2, p3, p89, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p24870407 : Nat.Prime 24870407 :=
  certify 24870407 5 25 [2, 11, 23, 23, 2137]
    ⟨p2, p11, p23, p23, p2137, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p244637675288858993 : Nat.Prime 244637675288858993 :=
  certify 244637675288858993 3 58 [2, 2, 2, 2, 7, 101, 869563, 24870407]
    ⟨p2, p2, p2, p2, p7, p101, p869563, p24870407, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p9633627625054076235939839 : Nat.Prime 9633627625054076235939839 :=
  certify 9633627625054076235939839 7 83 [2, 103, 191161, 244637675288858993]
    ⟨p2, p103, p191161, p244637675288858993, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p18461 : Nat.Prime 18461 :=
  certify 18461 2 15 [2, 2, 5, 13, 71]
    ⟨p2, p2, p5, p13, p71, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1123 : Nat.Prime 1123 :=
  certify 1123 2 11 [2, 3, 11, 17]
    ⟨p2, p3, p11, p17, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p5133361 : Nat.Prime 5133361 :=
  certify 5133361 17 23 [2, 2, 2, 2, 3, 5, 73, 293]
    ⟨p2, p2, p2, p2, p3, p5, p73, p293, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p309911270293 : Nat.Prime 309911270293 :=
  certify 309911270293 2 39 [2, 2, 3, 3, 3, 13, 43, 5133361]
    ⟨p2, p2, p3, p3, p3, p13, p43, p5133361, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p18594676217581 : Nat.Prime 18594676217581 :=
  certify 18594676217581 26 45 [2, 2, 3, 5, 309911270293]
    ⟨p2, p2, p3, p5, p309911270293, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p6139255489348978123 : Nat.Prime 6139255489348978123 :=
  certify 6139255489348978123 2 63 [2, 3, 7, 7, 1123, 18594676217581]
    ⟨p2, p3, p7, p7, p1123, p18594676217581, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p226673591177742970257407 : Nat.Prime 226673591177742970257407 :=
  certify 226673591177742970257407 5 78 [2, 18461, 6139255489348978123]
    ⟨p2, p18461, p6139255489348978123, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p683 : Nat.Prime 683 :=
  certify 683 5 10 [2, 11, 31]
    ⟨p2, p11, p31, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p337 : Nat.Prime 337 :=
  certify 337 10 9 [2, 2, 2, 2, 3, 7]
    ⟨p2, p2, p2, p2, p3, p7, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p10111 : Nat.Prime 10111 :=
  certify 10111 12 14 [2, 3, 5, 337]
    ⟨p2, p3, p5, p337, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p431 : Nat.Prime 431 :=
  certify 431 7 9 [2, 5, 43]
    ⟨p2, p5, p43, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p863 : Nat.Prime 863 :=
  certify 863 5 10 [2, 431]
    ⟨p2, p431, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p5179 : Nat.Prime 5179 :=
  certify 5179 2 13 [2, 3, 863]
    ⟨p2, p3, p863, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p20717 : Nat.Prime 20717 :=
  certify 20717 2 15 [2, 2, 5179]
    ⟨p2, p2, p5179, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p9905397830057 : Nat.Prime 9905397830057 :=
  certify 9905397830057 3 44 [2, 2, 2, 23, 257, 10111, 20717]
    ⟨p2, p2, p2, p23, p257, p10111, p20717, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p33023 : Nat.Prime 33023 :=
  certify 33023 5 16 [2, 11, 19, 79]
    ⟨p2, p11, p19, p79, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p66047 : Nat.Prime 66047 :=
  certify 66047 5 17 [2, 33023]
    ⟨p2, p33023, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p423361271 : Nat.Prime 423361271 :=
  certify 423361271 7 29 [2, 5, 641, 66047]
    ⟨p2, p5, p641, p66047, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p846722543 : Nat.Prime 846722543 :=
  certify 846722543 5 30 [2, 423361271]
    ⟨p2, p423361271, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p309333894093893240077942783 : Nat.Prime 309333894093893240077942783 :=
  certify 309333894093893240077942783 3 88 [2, 3, 3, 3, 683, 9905397830057, 846722543]
    ⟨p2, p3, p3, p3, p683, p9905397830057, p846722543, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p31699 : Nat.Prime 31699 :=
  certify 31699 2 15 [2, 3, 3, 3, 587]
    ⟨p2, p3, p3, p3, p587, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p509 : Nat.Prime 509 :=
  certify 509 2 9 [2, 2, 127]
    ⟨p2, p2, p127, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1019 : Nat.Prime 1019 :=
  certify 1019 2 10 [2, 509]
    ⟨p2, p509, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p2039 : Nat.Prime 2039 :=
  certify 2039 7 11 [2, 1019]
    ⟨p2, p1019, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p750353 : Nat.Prime 750353 :=
  certify 750353 3 20 [2, 2, 2, 2, 23, 2039]
    ⟨p2, p2, p2, p2, p23, p2039, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p4441 : Nat.Prime 4441 :=
  certify 4441 21 13 [2, 2, 2, 3, 5, 37]
    ⟨p2, p2, p2, p3, p5, p37, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p859 : Nat.Prime 859 :=
  certify 859 2 10 [2, 3, 11, 13]
    ⟨p2, p3, p11, p13, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p127133 : Nat.Prime 127133 :=
  certify 127133 2 17 [2, 2, 37, 859]
    ⟨p2, p2, p37, p859, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p728330972371 : Nat.Prime 728330972371 :=
  certify 728330972371 3 40 [2, 3, 5, 43, 4441, 127133]
    ⟨p2, p3, p5, p43, p4441, p127133, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p19645044568737724088975359 : Nat.Prime 19645044568737724088975359 :=
  certify 19645044568737724088975359 3 85 [2, 3, 3, 3, 3, 7, 31699, 750353, 728330972371]
    ⟨p2, p3, p3, p3, p3, p7, p31699, p750353, p728330972371, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p269 : Nat.Prime 269 :=
  certify 269 2 9 [2, 2, 67]
    ⟨p2, p2, p67, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p2153 : Nat.Prime 2153 :=
  certify 2153 3 12 [2, 2, 2, 269]
    ⟨p2, p2, p2, p269, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1291 : Nat.Prime 1291 :=
  certify 1291 2 11 [2, 3, 5, 43]
    ⟨p2, p3, p5, p43, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p8030021 : Nat.Prime 8030021 :=
  certify 8030021 2 23 [2, 2, 5, 311, 1291]
    ⟨p2, p2, p5, p311, p1291, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p587813597243 : Nat.Prime 587813597243 :=
  certify 587813597243 2 40 [2, 17, 2153, 8030021]
    ⟨p2, p17, p2153, p8030021, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p313892460927763 : Nat.Prime 313892460927763 :=
  certify 313892460927763 2 49 [2, 3, 89, 587813597243]
    ⟨p2, p3, p89, p587813597243, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1103 : Nat.Prime 1103 :=
  certify 1103 5 11 [2, 19, 29]
    ⟨p2, p19, p29, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p30269 : Nat.Prime 30269 :=
  certify 30269 3 15 [2, 2, 7, 23, 47]
    ⟨p2, p2, p7, p23, p47, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1271299 : Nat.Prime 1271299 :=
  certify 1271299 10 21 [2, 3, 7, 30269]
    ⟨p2, p3, p7, p30269, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p35970133907 : Nat.Prime 35970133907 :=
  certify 35970133907 2 36 [2, 7, 43, 47, 1271299]
    ⟨p2, p7, p43, p47, p1271299, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p655114552732839553 : Nat.Prime 655114552732839553 :=
  certify 655114552732839553 5 60 [2, 2, 2, 2, 2, 2, 2, 3, 43, 1103, 35970133907]
    ⟨p2, p2, p2, p2, p2, p2, p2, p3, p43, p1103, p35970133907, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p41538374867674158118436656046407679 : Nat.Prime 41538374867674158118436656046407679 :=
  certify 41538374867674158118436656046407679 11 115 [2, 101, 313892460927763, 655114552732839553]
    ⟨p2, p101, p313892460927763, p655114552732839553, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p16651 : Nat.Prime 16651 :=
  certify 16651 2 15 [2, 3, 3, 5, 5, 37]
    ⟨p2, p3, p3, p5, p5, p37, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p32309 : Nat.Prime 32309 :=
  certify 32309 2 15 [2, 2, 41, 197]
    ⟨p2, p2, p41, p197, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p18313 : Nat.Prime 18313 :=
  certify 18313 10 15 [2, 2, 2, 3, 7, 109]
    ⟨p2, p2, p2, p3, p7, p109, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p219757 : Nat.Prime 219757 :=
  certify 219757 2 18 [2, 2, 3, 18313]
    ⟨p2, p2, p3, p18313, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p2954576644566691 : Nat.Prime 2954576644566691 :=
  certify 2954576644566691 7 52 [2, 3, 5, 11, 13, 97, 32309, 219757]
    ⟨p2, p3, p5, p11, p13, p97, p32309, p219757, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p477207560374195726857701 : Nat.Prime 477207560374195726857701 :=
  certify 477207560374195726857701 3 79 [2, 2, 5, 5, 97, 16651, 2954576644566691]
    ⟨p2, p2, p5, p5, p97, p16651, p2954576644566691, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p18133887294219437620592639 : Nat.Prime 18133887294219437620592639 :=
  certify 18133887294219437620592639 11 84 [2, 19, 477207560374195726857701]
    ⟨p2, p19, p477207560374195726857701, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p157109 : Nat.Prime 157109 :=
  certify 157109 2 18 [2, 2, 7, 31, 181]
    ⟨p2, p2, p7, p31, p181, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1885309 : Nat.Prime 1885309 :=
  certify 1885309 2 21 [2, 2, 3, 157109]
    ⟨p2, p2, p3, p157109, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p84349 : Nat.Prime 84349 :=
  certify 84349 2 17 [2, 2, 3, 3, 3, 11, 71]
    ⟨p2, p2, p3, p3, p3, p11, p71, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p3301 : Nat.Prime 3301 :=
  certify 3301 6 12 [2, 2, 3, 5, 5, 11]
    ⟨p2, p2, p3, p5, p5, p11, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1584481 : Nat.Prime 1584481 :=
  certify 1584481 11 21 [2, 2, 2, 2, 2, 3, 5, 3301]
    ⟨p2, p2, p2, p2, p2, p3, p5, p3301, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p399289213 : Nat.Prime 399289213 :=
  certify 399289213 2 29 [2, 2, 3, 3, 7, 1584481]
    ⟨p2, p2, p3, p3, p7, p1584481, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p349594723687758061 : Nat.Prime 349594723687758061 :=
  certify 349594723687758061 2 59 [2, 2, 3, 5, 173, 84349, 399289213]
    ⟨p2, p2, p3, p5, p173, p84349, p399289213, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p44048935184657515687 : Nat.Prime 44048935184657515687 :=
  certify 44048935184657515687 6 66 [2, 3, 3, 7, 349594723687758061]
    ⟨p2, p3, p3, p7, p349594723687758061, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p79225744662625108335194537983 : Nat.Prime 79225744662625108335194537983 :=
  certify 79225744662625108335194537983 3 96 [2, 3, 3, 53, 1885309, 44048935184657515687]
    ⟨p2, p3, p3, p53, p1885309, p44048935184657515687, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p12343 : Nat.Prime 12343 :=
  certify 12343 7 14 [2, 3, 11, 11, 17]
    ⟨p2, p3, p11, p11, p17, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p113234683 : Nat.Prime 113234683 :=
  certify 113234683 2 27 [2, 3, 11, 139, 12343]
    ⟨p2, p3, p11, p139, p12343, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p4799 : Nat.Prime 4799 :=
  certify 4799 7 13 [2, 2399]
    ⟨p2, p2399, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1108633210621 : Nat.Prime 1108633210621 :=
  certify 1108633210621 17 41 [2, 2, 3, 5, 13, 23, 79, 163, 4799]
    ⟨p2, p2, p3, p5, p13, p23, p79, p163, p4799, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p5181110655491267891597897 : Nat.Prime 5181110655491267891597897 :=
  certify 5181110655491267891597897 3 83 [2, 2, 2, 7, 11, 67, 113234683, 1108633210621]
    ⟨p2, p2, p2, p7, p11, p67, p113234683, p1108633210621, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p72535549176877750482370559 : Nat.Prime 72535549176877750482370559 :=
  certify 72535549176877750482370559 7 86 [2, 7, 5181110655491267891597897]
    ⟨p2, p7, p5181110655491267891597897, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1619311 : Nat.Prime 1619311 :=
  certify 1619311 11 21 [2, 3, 5, 7, 11, 701]
    ⟨p2, p3, p5, p7, p11, p701, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1373 : Nat.Prime 1373 :=
  certify 1373 2 11 [2, 2, 7, 7, 7]
    ⟨p2, p2, p7, p7, p7, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1375747 : Nat.Prime 1375747 :=
  certify 1375747 2 21 [2, 3, 167, 1373]
    ⟨p2, p3, p167, p1373, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p65986329109 : Nat.Prime 65986329109 :=
  certify 65986329109 2 36 [2, 2, 3, 7, 571, 1375747]
    ⟨p2, p2, p3, p7, p571, p1375747, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p5077120134304679 : Nat.Prime 5077120134304679 :=
  certify 5077120134304679 13 53 [2, 17, 31, 73, 65986329109]
    ⟨p2, p17, p31, p73, p65986329109, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p4488174198725336237 : Nat.Prime 4488174198725336237 :=
  certify 4488174198725336237 3 62 [2, 2, 13, 17, 5077120134304679]
    ⟨p2, p2, p13, p17, p5077120134304679, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1235517474485060901036360191 : Nat.Prime 1235517474485060901036360191 :=
  certify 1235517474485060901036360191 13 90 [2, 5, 17, 1619311, 4488174198725336237]
    ⟨p2, p5, p17, p1619311, p4488174198725336237, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1267640928821672484463305555967 : Nat.Prime 1267640928821672484463305555967 :=
  certify 1267640928821672484463305555967 6 100 [2, 3, 3, 3, 19, 1235517474485060901036360191]
    ⟨p2, p3, p3, p3, p19, p1235517474485060901036360191, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p4597 : Nat.Prime 4597 :=
  certify 4597 5 13 [2, 2, 3, 383]
    ⟨p2, p2, p3, p383, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p45971 : Nat.Prime 45971 :=
  certify 45971 2 16 [2, 5, 4597]
    ⟨p2, p5, p4597, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p599 : Nat.Prime 599 :=
  certify 599 7 10 [2, 13, 23]
    ⟨p2, p13, p23, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p118603 : Nat.Prime 118603 :=
  certify 118603 2 17 [2, 3, 3, 11, 599]
    ⟨p2, p3, p3, p11, p599, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1423237 : Nat.Prime 1423237 :=
  certify 1423237 2 21 [2, 2, 3, 118603]
    ⟨p2, p2, p3, p118603, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p34157689 : Nat.Prime 34157689 :=
  certify 34157689 7 26 [2, 2, 2, 3, 1423237]
    ⟨p2, p2, p2, p3, p1423237, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p136630757 : Nat.Prime 136630757 :=
  certify 136630757 2 28 [2, 2, 34157689]
    ⟨p2, p2, p34157689, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p307 : Nat.Prime 307 :=
  certify 307 5 9 [2, 3, 3, 17]
    ⟨p2, p3, p3, p17, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1229 : Nat.Prime 1229 :=
  certify 1229 2 11 [2, 2, 307]
    ⟨p2, p2, p307, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p14407 : Nat.Prime 14407 :=
  certify 14407 19 14 [2, 3, 7, 7, 7, 7]
    ⟨p2, p3, p7, p7, p7, p7, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p37537150361 : Nat.Prime 37537150361 :=
  certify 37537150361 3 36 [2, 2, 2, 5, 53, 1229, 14407]
    ⟨p2, p2, p2, p5, p53, p1229, p14407, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p79208819701150503526748651519 : Nat.Prime 79208819701150503526748651519 :=
  certify 79208819701150503526748651519 11 96 [2, 17, 41, 241, 45971, 136630757, 37537150361]
    ⟨p2, p17, p41, p241, p45971, p136630757, p37537150361, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1291009 : Nat.Prime 1291009 :=
  certify 1291009 13 21 [2, 2, 2, 2, 2, 2, 2, 2, 3, 41, 41]
    ⟨p2, p2, p2, p2, p2, p2, p2, p2, p3, p41, p41, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1231 : Nat.Prime 1231 :=
  certify 1231 3 11 [2, 3, 5, 41]
    ⟨p2, p3, p5, p41, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p22159 : Nat.Prime 22159 :=
  certify 22159 6 15 [2, 3, 3, 1231]
    ⟨p2, p3, p3, p1231, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p2614763 : Nat.Prime 2614763 :=
  certify 2614763 2 22 [2, 59, 22159]
    ⟨p2, p59, p22159, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p12821 : Nat.Prime 12821 :=
  certify 12821 2 14 [2, 2, 5, 641]
    ⟨p2, p2, p5, p641, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p230779 : Nat.Prime 230779 :=
  certify 230779 2 18 [2, 3, 3, 12821]
    ⟨p2, p3, p3, p12821, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p223 : Nat.Prime 223 :=
  certify 223 3 8 [2, 3, 37]
    ⟨p2, p3, p37, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p20963 : Nat.Prime 20963 :=
  certify 20963 2 15 [2, 47, 223]
    ⟨p2, p47, p223, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p419261 : Nat.Prime 419261 :=
  certify 419261 2 19 [2, 2, 5, 20963]
    ⟨p2, p2, p5, p20963, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p409 : Nat.Prime 409 :=
  certify 409 21 9 [2, 2, 2, 3, 17]
    ⟨p2, p2, p2, p3, p17, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p225769 : Nat.Prime 225769 :=
  certify 225769 7 18 [2, 2, 2, 3, 23, 409]
    ⟨p2, p2, p2, p3, p23, p409, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p132752173 : Nat.Prime 132752173 :=
  certify 132752173 6 27 [2, 2, 3, 7, 7, 225769]
    ⟨p2, p2, p3, p7, p7, p225769, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p41538374887621434142078037429059583 : Nat.Prime 41538374887621434142078037429059583 :=
  certify 41538374887621434142078037429059583 5 116 [2, 479, 1291009, 2614763, 230779, 419261, 132752173]
    ⟨p2, p479, p1291009, p2614763, p230779, p419261, p132752173, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p83076749775242868284156074858119167 : Nat.Prime 83076749775242868284156074858119167 :=
  certify 83076749775242868284156074858119167 5 117 [2, 41538374887621434142078037429059583]
    ⟨p2, p41538374887621434142078037429059583, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p7393 : Nat.Prime 7393 :=
  certify 7393 5 13 [2, 2, 2, 2, 2, 3, 7, 11]
    ⟨p2, p2, p2, p2, p2, p3, p7, p11, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p29573 : Nat.Prime 29573 :=
  certify 29573 2 15 [2, 2, 7393]
    ⟨p2, p2, p7393, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p3079 : Nat.Prime 3079 :=
  certify 3079 6 12 [2, 3, 3, 3, 3, 19]
    ⟨p2, p3, p3, p3, p3, p19, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p9729641 : Nat.Prime 9729641 :=
  certify 9729641 3 24 [2, 2, 2, 5, 79, 3079]
    ⟨p2, p2, p2, p5, p79, p3079, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1601 : Nat.Prime 1601 :=
  certify 1601 3 11 [2, 2, 2, 2, 2, 2, 5, 5]
    ⟨p2, p2, p2, p2, p2, p2, p5, p5, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p3203 : Nat.Prime 3203 :=
  certify 3203 2 12 [2, 1601]
    ⟨p2, p1601, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p44843 : Nat.Prime 44843 :=
  certify 44843 5 16 [2, 7, 3203]
    ⟨p2, p7, p3203, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p4304929 : Nat.Prime 4304929 :=
  certify 4304929 13 23 [2, 2, 2, 2, 2, 3, 44843]
    ⟨p2, p2, p2, p2, p2, p3, p44843, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1117 : Nat.Prime 1117 :=
  certify 1117 2 11 [2, 2, 3, 3, 31]
    ⟨p2, p2, p3, p3, p31, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p9661 : Nat.Prime 9661 :=
  certify 9661 2 14 [2, 2, 3, 5, 7, 23]
    ⟨p2, p2, p3, p5, p7, p23, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p194244067 : Nat.Prime 194244067 :=
  certify 194244067 5 28 [2, 3, 3, 1117, 9661]
    ⟨p2, p3, p3, p1117, p9661, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p19729669376110748131204792319 : Nat.Prime 19729669376110748131204792319 :=
  certify 19729669376110748131204792319 7 94 [2, 41, 29573, 9729641, 4304929, 194244067]
    ⟨p2, p41, p29573, p9729641, p4304929, p194244067, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p9719 : Nat.Prime 9719 :=
  certify 9719 17 14 [2, 43, 113]
    ⟨p2, p43, p113, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p311009 : Nat.Prime 311009 :=
  certify 311009 3 19 [2, 2, 2, 2, 2, 9719]
    ⟨p2, p2, p2, p2, p2, p9719, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p9859 : Nat.Prime 9859 :=
  certify 9859 2 14 [2, 3, 31, 53]
    ⟨p2, p3, p31, p53, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p14473013 : Nat.Prime 14473013 :=
  certify 14473013 2 24 [2, 2, 367, 9859]
    ⟨p2, p2, p367, p9859, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p443 : Nat.Prime 443 :=
  certify 443 2 9 [2, 13, 17]
    ⟨p2, p13, p17, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p13291 : Nat.Prime 13291 :=
  certify 13291 2 14 [2, 3, 5, 443]
    ⟨p2, p3, p5, p443, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1196191 : Nat.Prime 1196191 :=
  certify 1196191 3 21 [2, 3, 3, 5, 13291]
    ⟨p2, p3, p3, p5, p13291, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p8344628417 : Nat.Prime 8344628417 :=
  certify 8344628417 3 33 [2, 2, 2, 2, 2, 2, 109, 1196191]
    ⟨p2, p2, p2, p2, p2, p2, p109, p1196191, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p633902671366570037015532797951 : Nat.Prime 633902671366570037015532797951 :=
  certify 633902671366570037015532797951 7 100 [2, 5, 5, 29, 103, 113, 311009, 14473013, 8344628417]
    ⟨p2, p5, p5, p29, p103, p113, p311009, p14473013, p8344628417, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1267805342733140074031065595903 : Nat.Prime 1267805342733140074031065595903 :=
  certify 1267805342733140074031065595903 5 101 [2, 633902671366570037015532797951]
    ⟨p2, p633902671366570037015532797951, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p211 : Nat.Prime 211 :=
  certify 211 2 8 [2, 3, 5, 7]
    ⟨p2, p3, p5, p7, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p54163 : Nat.Prime 54163 :=
  certify 54163 2 16 [2, 3, 3, 3, 17, 59]
    ⟨p2, p3, p3, p3, p17, p59, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p16301 : Nat.Prime 16301 :=
  certify 16301 2 14 [2, 2, 5, 5, 163]
    ⟨p2, p2, p5, p5, p163, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p157 : Nat.Prime 157 :=
  certify 157 5 8 [2, 2, 3, 13]
    ⟨p2, p2, p3, p13, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p11933 : Nat.Prime 11933 :=
  certify 11933 2 14 [2, 2, 19, 157]
    ⟨p2, p2, p19, p157, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p143197 : Nat.Prime 143197 :=
  certify 143197 2 18 [2, 2, 3, 11933]
    ⟨p2, p2, p3, p11933, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p12887731 : Nat.Prime 12887731 :=
  certify 12887731 15 24 [2, 3, 3, 5, 143197]
    ⟨p2, p3, p3, p5, p143197, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p128877311 : Nat.Prime 128877311 :=
  certify 128877311 17 27 [2, 5, 12887731]
    ⟨p2, p5, p12887731, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p247721357860182677 : Nat.Prime 247721357860182677 :=
  certify 247721357860182677 2 58 [2, 2, 41, 719, 16301, 128877311]
    ⟨p2, p2, p41, p719, p16301, p128877311, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p39923566266953513865496756223 : Nat.Prime 39923566266953513865496756223 :=
  certify 39923566266953513865496756223 5 96 [2, 11, 211, 641, 54163, 247721357860182677]
    ⟨p2, p11, p211, p641, p54163, p247721357860182677, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p353 : Nat.Prime 353 :=
  certify 353 3 9 [2, 2, 2, 2, 2, 11]
    ⟨p2, p2, p2, p2, p2, p11, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p397 : Nat.Prime 397 :=
  certify 397 5 9 [2, 2, 3, 3, 11]
    ⟨p2, p2, p3, p3, p11, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p2113 : Nat.Prime 2113 :=
  certify 2113 5 12 [2, 2, 2, 2, 2, 2, 3, 11]
    ⟨p2, p2, p2, p2, p2, p2, p3, p11, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1913 : Nat.Prime 1913 :=
  certify 1913 3 11 [2, 2, 2, 239]
    ⟨p2, p2, p2, p239, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1451 : Nat.Prime 1451 :=
  certify 1451 2 11 [2, 5, 5, 29]
    ⟨p2, p5, p5, p29, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p8707 : Nat.Prime 8707 :=
  certify 8707 5 14 [2, 3, 1451]
    ⟨p2, p3, p1451, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p2931542417 : Nat.Prime 2931542417 :=
  certify 2931542417 3 32 [2, 2, 2, 2, 11, 1913, 8707]
    ⟨p2, p2, p2, p2, p11, p1913, p8707, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p618970019642690137449562111 : Nat.Prime 618970019642690137449562111 :=
  certify 618970019642690137449562111 3 89 [2, 3, 5, 17, 23, 89, 353, 397, 683, 2113, 2931542417]
    ⟨p2, p3, p5, p17, p23, p89, p353, p397, p683, p2113, p2931542417, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p919 : Nat.Prime 919 :=
  certify 919 7 10 [2, 3, 3, 3, 17]
    ⟨p2, p3, p3, p3, p17, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p3677 : Nat.Prime 3677 :=
  certify 3677 2 12 [2, 2, 919]
    ⟨p2, p2, p919, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p569 : Nat.Prime 569 :=
  certify 569 3 10 [2, 2, 2, 71]
    ⟨p2, p2, p2, p71, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p953 : Nat.Prime 953 :=
  certify 953 3 10 [2, 2, 2, 7, 17]
    ⟨p2, p2, p2, p7, p17, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1907 : Nat.Prime 1907 :=
  certify 1907 2 11 [2, 953]
    ⟨p2, p953, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p11443 : Nat.Prime 11443 :=
  certify 11443 2 14 [2, 3, 1907]
    ⟨p2, p3, p1907, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p36527085871 : Nat.Prime 36527085871 :=
  certify 36527085871 11 36 [2, 3, 5, 11, 17, 569, 11443]
    ⟨p2, p3, p5, p11, p17, p569, p11443, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p2371 : Nat.Prime 2371 :=
  certify 2371 2 12 [2, 3, 5, 79]
    ⟨p2, p3, p5, p79, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p5849 : Nat.Prime 5849 :=
  certify 5849 3 13 [2, 2, 2, 17, 43]
    ⟨p2, p2, p2, p17, p43, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p322264096003 : Nat.Prime 322264096003 :=
  certify 322264096003 2 39 [2, 3, 3, 1291, 2371, 5849]
    ⟨p2, p3, p3, p1291, p2371, p5849, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p7734338304073 : Nat.Prime 7734338304073 :=
  certify 7734338304073 5 43 [2, 2, 2, 3, 322264096003]
    ⟨p2, p2, p2, p3, p322264096003, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p2077599420861109459306695383 : Nat.Prime 2077599420861109459306695383 :=
  certify 2077599420861109459306695383 5 91 [2, 3677, 36527085871, 7734338304073]
    ⟨p2, p3677, p36527085871, p7734338304073, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p3245210295385052975437058188247 : Nat.Prime 3245210295385052975437058188247 :=
  certify 3245210295385052975437058188247 5 102 [2, 11, 71, 2077599420861109459306695383]
    ⟨p2, p11, p71, p2077599420861109459306695383, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p162260514769252648771852909412351 : Nat.Prime 162260514769252648771852909412351 :=
  certify 162260514769252648771852909412351 7 108 [2, 5, 5, 3245210295385052975437058188247]
    ⟨p2, p5, p5, p3245210295385052975437058188247, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1619 : Nat.Prime 1619 :=
  certify 1619 2 11 [2, 809]
    ⟨p2, p809, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p743 : Nat.Prime 743 :=
  certify 743 5 10 [2, 7, 53]
    ⟨p2, p7, p53, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p14965507 : Nat.Prime 14965507 :=
  certify 14965507 2 24 [2, 3, 3, 3, 373, 743]
    ⟨p2, p3, p3, p3, p373, p743, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p59862029 : Nat.Prime 59862029 :=
  certify 59862029 2 26 [2, 2, 14965507]
    ⟨p2, p2, p14965507, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p547 : Nat.Prime 547 :=
  certify 547 2 10 [2, 3, 7, 13]
    ⟨p2, p3, p7, p13, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1564421 : Nat.Prime 1564421 :=
  certify 1564421 2 21 [2, 2, 5, 11, 13, 547]
    ⟨p2, p2, p5, p11, p13, p547, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p18043 : Nat.Prime 18043 :=
  certify 18043 2 15 [2, 3, 31, 97]
    ⟨p2, p3, p31, p97, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p6735993191 : Nat.Prime 6735993191 :=
  certify 6735993191 7 33 [2, 5, 37, 1009, 18043]
    ⟨p2, p5, p37, p1009, p18043, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p421517168154296441 : Nat.Prime 421517168154296441 :=
  certify 421517168154296441 3 59 [2, 2, 2, 5, 1564421, 6735993191]
    ⟨p2, p2, p2, p5, p1564421, p6735993191, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p81704042592835098143342198783 : Nat.Prime 81704042592835098143342198783 :=
  certify 81704042592835098143342198783 5 97 [2, 1619, 59862029, 421517168154296441]
    ⟨p2, p1619, p59862029, p421517168154296441, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p9829 : Nat.Prime 9829 :=
  certify 9829 10 14 [2, 2, 3, 3, 3, 7, 13]
    ⟨p2, p2, p3, p3, p3, p7, p13, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p39317 : Nat.Prime 39317 :=
  certify 39317 2 16 [2, 2, 9829]
    ⟨p2, p2, p9829, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p27092007923 : Nat.Prime 27092007923 :=
  certify 27092007923 2 35 [2, 7, 83, 593, 39317]
    ⟨p2, p7, p83, p593, p39317, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p5039113473679 : Nat.Prime 5039113473679 :=
  certify 5039113473679 3 43 [2, 3, 31, 27092007923]
    ⟨p2, p3, p31, p27092007923, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p2287 : Nat.Prime 2287 :=
  certify 2287 19 12 [2, 3, 3, 127]
    ⟨p2, p3, p3, p127, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1051 : Nat.Prime 1051 :=
  certify 1051 7 11 [2, 3, 5, 5, 7]
    ⟨p2, p3, p5, p5, p7, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p2767 : Nat.Prime 2767 :=
  certify 2767 3 12 [2, 3, 461]
    ⟨p2, p3, p461, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p11069 : Nat.Prime 11069 :=
  certify 11069 2 14 [2, 2, 2767]
    ⟨p2, p2, p2767, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p3722726081 : Nat.Prime 3722726081 :=
  certify 3722726081 3 32 [2, 2, 2, 2, 2, 2, 5, 1051, 11069]
    ⟨p2, p2, p2, p2, p2, p2, p5, p1051, p11069, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p32199473537688154001 : Nat.Prime 32199473537688154001 :=
  certify 32199473537688154001 6 65 [2, 2, 2, 2, 5, 5, 5, 31, 61, 2287, 3722726081]
    ⟨p2, p2, p2, p2, p5, p5, p5, p31, p61, p2287, p3722726081, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p324513601898269585262056424079359 : Nat.Prime 324513601898269585262056424079359 :=
  certify 324513601898269585262056424079359 11 108 [2, 5039113473679, 32199473537688154001]
    ⟨p2, p5039113473679, p32199473537688154001, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p11131 : Nat.Prime 11131 :=
  certify 11131 2 14 [2, 3, 5, 7, 53]
    ⟨p2, p3, p5, p7, p53, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p132815093 : Nat.Prime 132815093 :=
  certify 132815093 2 27 [2, 2, 19, 157, 11131]
    ⟨p2, p2, p19, p157, p11131, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p265630187 : Nat.Prime 265630187 :=
  certify 265630187 2 28 [2, 132815093]
    ⟨p2, p132815093, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p323537567767 : Nat.Prime 323537567767 :=
  certify 323537567767 3 39 [2, 3, 7, 29, 265630187]
    ⟨p2, p3, p7, p29, p265630187, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1294150271069 : Nat.Prime 1294150271069 :=
  certify 1294150271069 2 41 [2, 2, 323537567767]
    ⟨p2, p2, p323537567767, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p25883005421381 : Nat.Prime 25883005421381 :=
  certify 25883005421381 3 45 [2, 2, 5, 1294150271069]
    ⟨p2, p2, p5, p1294150271069, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p11321 : Nat.Prime 11321 :=
  certify 11321 3 14 [2, 2, 2, 5, 283]
    ⟨p2, p2, p2, p5, p283, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p977 : Nat.Prime 977 :=
  certify 977 3 10 [2, 2, 2, 2, 61]
    ⟨p2, p2, p2, p2, p61, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p7268881 : Nat.Prime 7268881 :=
  certify 7268881 43 23 [2, 2, 2, 2, 3, 5, 31, 977]
    ⟨p2, p2, p2, p2, p3, p5, p31, p977, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1032181103 : Nat.Prime 1032181103 :=
  certify 1032181103 5 30 [2, 71, 7268881]
    ⟨p2, p71, p7268881, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p33029795297 : Nat.Prime 33029795297 :=
  certify 33029795297 3 35 [2, 2, 2, 2, 2, 1032181103]
    ⟨p2, p2, p2, p2, p2, p1032181103, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p24679400628784243 : Nat.Prime 24679400628784243 :=
  certify 24679400628784243 5 55 [2, 3, 11, 11321, 33029795297]
    ⟨p2, p3, p11, p11321, p33029795297, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1277554120542512443695896199167 : Nat.Prime 1277554120542512443695896199167 :=
  certify 1277554120542512443695896199167 5 101 [2, 25883005421381, 24679400628784243]
    ⟨p2, p25883005421381, p24679400628784243, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p104471 : Nat.Prime 104471 :=
  certify 104471 11 17 [2, 5, 31, 337]
    ⟨p2, p5, p31, p337, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p907 : Nat.Prime 907 :=
  certify 907 2 10 [2, 3, 151]
    ⟨p2, p3, p151, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p2243 : Nat.Prime 2243 :=
  certify 2243 2 12 [2, 19, 59]
    ⟨p2, p19, p59, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p121123 : Nat.Prime 121123 :=
  certify 121123 2 17 [2, 3, 3, 3, 2243]
    ⟨p2, p3, p3, p3, p2243, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p484493 : Nat.Prime 484493 :=
  certify 484493 2 19 [2, 2, 121123]
    ⟨p2, p2, p121123, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p878870303 : Nat.Prime 878870303 :=
  certify 878870303 5 30 [2, 907, 484493]
    ⟨p2, p907, p484493, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1283 : Nat.Prime 1283 :=
  certify 1283 2 11 [2, 641]
    ⟨p2, p641, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p6971 : Nat.Prime 6971 :=
  certify 6971 2 13 [2, 5, 17, 41]
    ⟨p2, p5, p17, p41, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p53662759 : Nat.Prime 53662759 :=
  certify 53662759 3 26 [2, 3, 1283, 6971]
    ⟨p2, p3, p1283, p6971, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p38637186481 : Nat.Prime 38637186481 :=
  certify 38637186481 14 36 [2, 2, 2, 2, 3, 3, 5, 53662759]
    ⟨p2, p2, p2, p2, p3, p3, p5, p53662759, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p59421121885698253195157962751 : Nat.Prime 59421121885698253195157962751 :=
  certify 59421121885698253195157962751 11 96 [2, 5, 5, 5, 67, 104471, 878870303, 38637186481]
    ⟨p2, p5, p5, p5, p67, p104471, p878870303, p38637186481, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p937 : Nat.Prime 937 :=
  certify 937 5 10 [2, 2, 2, 3, 3, 13]
    ⟨p2, p2, p2, p3, p3, p13, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p88079 : Nat.Prime 88079 :=
  certify 88079 31 17 [2, 47, 937]
    ⟨p2, p47, p937, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p45625309 : Nat.Prime 45625309 :=
  certify 45625309 2 26 [2, 2, 3, 19, 97, 2063]
    ⟨p2, p2, p3, p19, p97, p2063, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p182501237 : Nat.Prime 182501237 :=
  certify 182501237 2 28 [2, 2, 45625309]
    ⟨p2, p2, p45625309, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p5021 : Nat.Prime 5021 :=
  certify 5021 3 13 [2, 2, 5, 251]
    ⟨p2, p2, p5, p251, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p4346197 : Nat.Prime 4346197 :=
  certify 4346197 2 23 [2, 2, 3, 373, 971]
    ⟨p2, p2, p3, p373, p971, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1973 : Nat.Prime 1973 :=
  certify 1973 2 11 [2, 2, 17, 29]
    ⟨p2, p2, p17, p29, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p3947 : Nat.Prime 3947 :=
  certify 3947 2 12 [2, 1973]
    ⟨p2, p1973, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p34308879119 : Nat.Prime 34308879119 :=
  certify 34308879119 7 35 [2, 4346197, 3947]
    ⟨p2, p4346197, p3947, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p4134357169355977 : Nat.Prime 4134357169355977 :=
  certify 4134357169355977 5 52 [2, 2, 2, 3, 5021, 34308879119]
    ⟨p2, p2, p2, p3, p5021, p34308879119, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p314211144871054253 : Nat.Prime 314211144871054253 :=
  certify 314211144871054253 2 59 [2, 2, 19, 4134357169355977]
    ⟨p2, p2, p19, p4134357169355977, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p10101590720568703043176853667839 : Nat.Prime 10101590720568703043176853667839 :=
  certify 10101590720568703043176853667839 7 103 [2, 88079, 182501237, 314211144871054253]
    ⟨p2, p88079, p182501237, p314211144871054253, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p2801 : Nat.Prime 2801 :=
  certify 2801 3 12 [2, 2, 2, 2, 5, 5, 7]
    ⟨p2, p2, p2, p2, p5, p5, p7, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p364975903 : Nat.Prime 364975903 :=
  certify 364975903 19 29 [2, 3, 3, 3, 19, 127, 2801]
    ⟨p2, p3, p3, p3, p19, p127, p2801, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p5013581 : Nat.Prime 5013581 :=
  certify 5013581 7 23 [2, 2, 5, 11, 13, 1753]
    ⟨p2, p2, p5, p11, p13, p1753, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p150407431 : Nat.Prime 150407431 :=
  certify 150407431 3 28 [2, 3, 5, 5013581]
    ⟨p2, p3, p5, p5013581, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p2557 : Nat.Prime 2557 :=
  certify 2557 2 12 [2, 2, 3, 3, 71]
    ⟨p2, p2, p3, p3, p71, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p138079 : Nat.Prime 138079 :=
  certify 138079 3 18 [2, 3, 3, 3, 2557]
    ⟨p2, p3, p3, p3, p2557, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p7503212861 : Nat.Prime 7503212861 :=
  certify 7503212861 2 33 [2, 2, 5, 11, 13, 19, 138079]
    ⟨p2, p2, p5, p11, p13, p19, p138079, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1346878762742493739090247155711 : Nat.Prime 1346878762742493739090247155711 :=
  certify 1346878762742493739090247155711 6 101 [2, 3, 5, 109, 364975903, 150407431, 7503212861]
    ⟨p2, p3, p5, p109, p364975903, p150407431, p7503212861, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p26177 : Nat.Prime 26177 :=
  certify 26177 3 15 [2, 2, 2, 2, 2, 2, 409]
    ⟨p2, p2, p2, p2, p2, p2, p409, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1701851 : Nat.Prime 1701851 :=
  certify 1701851 2 21 [2, 5, 5, 101, 337]
    ⟨p2, p5, p5, p101, p337, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p10211107 : Nat.Prime 10211107 :=
  certify 10211107 2 24 [2, 3, 1701851]
    ⟨p2, p3, p1701851, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p181839393457 : Nat.Prime 181839393457 :=
  certify 181839393457 5 38 [2, 2, 2, 2, 3, 7, 53, 10211107]
    ⟨p2, p2, p2, p2, p3, p7, p53, p10211107, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p16901 : Nat.Prime 16901 :=
  certify 16901 2 15 [2, 2, 5, 5, 13, 13]
    ⟨p2, p2, p5, p5, p13, p13, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p3109 : Nat.Prime 3109 :=
  certify 3109 6 12 [2, 2, 3, 7, 37]
    ⟨p2, p2, p3, p7, p37, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p68399 : Nat.Prime 68399 :=
  certify 68399 7 17 [2, 11, 3109]
    ⟨p2, p11, p3109, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p4103941 : Nat.Prime 4103941 :=
  certify 4103941 2 22 [2, 2, 3, 5, 68399]
    ⟨p2, p2, p3, p5, p68399, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p49247293 : Nat.Prime 49247293 :=
  certify 49247293 5 26 [2, 2, 3, 4103941]
    ⟨p2, p2, p3, p4103941, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1664656997987 : Nat.Prime 1664656997987 :=
  certify 1664656997987 2 41 [2, 16901, 49247293]
    ⟨p2, p16901, p49247293, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p31695134513032439034369645773 : Nat.Prime 31695134513032439034369645773 :=
  certify 31695134513032439034369645773 2 95 [2, 2, 26177, 181839393457, 1664656997987]
    ⟨p2, p2, p26177, p181839393457, p1664656997987, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p1297915758308678378457436994404351 : Nat.Prime 1297915758308678378457436994404351 :=
  certify 1297915758308678378457436994404351 6 110 [2, 3, 3, 5, 5, 7, 13, 31695134513032439034369645773]
    ⟨p2, p3, p3, p5, p5, p7, p13, p31695134513032439034369645773, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p300491 : Nat.Prime 300491 :=
  certify 300491 2 19 [2, 5, 151, 199]
    ⟨p2, p5, p151, p199, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p131 : Nat.Prime 131 :=
  certify 131 2 8 [2, 5, 13]
    ⟨p2, p5, p13, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p570539 : Nat.Prime 570539 :=
  certify 570539 2 20 [2, 23, 79, 157]
    ⟨p2, p23, p79, p157, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p32287943089 : Nat.Prime 32287943089 :=
  certify 32287943089 11 35 [2, 2, 2, 2, 3, 3, 3, 131, 570539]
    ⟨p2, p2, p2, p2, p3, p3, p3, p131, p570539, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p3984138449524067 : Nat.Prime 3984138449524067 :=
  certify 3984138449524067 2 52 [2, 103, 599, 32287943089]
    ⟨p2, p103, p599, p32287943089, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p19965496953594613073573075484671 : Nat.Prime 19965496953594613073573075484671 :=
  certify 19965496953594613073573075484671 11 104 [2, 5, 11, 67, 1051, 2153, 300491, 3984138449524067]
    ⟨p2, p5, p11, p67, p1051, p2153, p300491, p3984138449524067, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p21341 : Nat.Prime 21341 :=
  certify 21341 2 15 [2, 2, 5, 11, 97]
    ⟨p2, p2, p5, p11, p97, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p673 : Nat.Prime 673 :=
  certify 673 5 10 [2, 2, 2, 2, 2, 3, 7]
    ⟨p2, p2, p2, p2, p2, p3, p7, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p337769972052787 : Nat.Prime 337769972052787 :=
  certify 337769972052787 2 49 [2, 3, 3, 3, 7, 13, 17, 97, 241, 257, 673]
    ⟨p2, p3, p3, p3, p7, p13, p17, p97, p241, p257, p673, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p263 : Nat.Prime 263 :=
  certify 263 5 9 [2, 131]
    ⟨p2, p131, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p8863 : Nat.Prime 8863 :=
  certify 8863 3 14 [2, 3, 7, 211]
    ⟨p2, p3, p7, p211, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p11305199651 : Nat.Prime 11305199651 :=
  certify 11305199651 2 34 [2, 5, 5, 97, 263, 8863]
    ⟨p2, p5, p5, p97, p263, p8863, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p5704427701027032306735164424191 : Nat.Prime 5704427701027032306735164424191 :=
  certify 5704427701027032306735164424191 13 103 [2, 5, 7, 21341, 337769972052787, 11305199651]
    ⟨p2, p5, p7, p21341, p337769972052787, p11305199651, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p9157 : Nat.Prime 9157 :=
  certify 9157 6 14 [2, 2, 3, 7, 109]
    ⟨p2, p2, p3, p7, p109, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p91571 : Nat.Prime 91571 :=
  certify 91571 2 17 [2, 5, 9157]
    ⟨p2, p5, p9157, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p314821099 : Nat.Prime 314821099 :=
  certify 314821099 2 29 [2, 3, 3, 191, 91571]
    ⟨p2, p3, p3, p191, p91571, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p16028443 : Nat.Prime 16028443 :=
  certify 16028443 2 24 [2, 3, 3, 3, 3, 163, 607]
    ⟨p2, p3, p3, p3, p3, p163, p607, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p739 : Nat.Prime 739 :=
  certify 739 3 10 [2, 3, 3, 41]
    ⟨p2, p3, p3, p41, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p20693 : Nat.Prime 20693 :=
  certify 20693 2 15 [2, 2, 7, 739]
    ⟨p2, p2, p7, p739, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p41387 : Nat.Prime 41387 :=
  certify 41387 2 16 [2, 20693]
    ⟨p2, p20693, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p248323 : Nat.Prime 248323 :=
  certify 248323 2 18 [2, 3, 41387]
    ⟨p2, p3, p41387, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p2979877 : Nat.Prime 2979877 :=
  certify 2979877 5 22 [2, 2, 3, 248323]
    ⟨p2, p2, p3, p248323, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p7164418296226651 : Nat.Prime 7164418296226651 :=
  certify 7164418296226651 10 53 [2, 3, 5, 5, 16028443, 2979877]
    ⟨p2, p3, p5, p5, p16028443, p2979877, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p25913 : Nat.Prime 25913 :=
  certify 25913 3 15 [2, 2, 2, 41, 79]
    ⟨p2, p2, p2, p41, p79, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p621913 : Nat.Prime 621913 :=
  certify 621913 5 20 [2, 2, 2, 3, 25913]
    ⟨p2, p2, p2, p3, p25913, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p256228157 : Nat.Prime 256228157 :=
  certify 256228157 2 28 [2, 2, 103, 621913]
    ⟨p2, p2, p103, p621913, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p20498252561 : Nat.Prime 20498252561 :=
  certify 20498252561 3 35 [2, 2, 2, 2, 5, 256228157]
    ⟨p2, p2, p2, p2, p5, p256228157, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p4714598089031 : Nat.Prime 4714598089031 :=
  certify 4714598089031 23 43 [2, 5, 23, 20498252561]
    ⟨p2, p5, p23, p20498252561, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem p21267646664908053738231511467782307839 : Nat.Prime 21267646664908053738231511467782307839 :=
  certify 21267646664908053738231511467782307839 11 124 [2, 314821099, 7164418296226651, 4714598089031]
    ⟨p2, p314821099, p7164418296226651, p4714598089031, trivial⟩ rfl (by decide +kernel) (by decide +kernel)

end A363285Cert

open A363285Cert

set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_oeis_a363285_R1.H1 := by
  intro n lo hi
  interval_cases n
  · exact ⟨1, 5, by decide, p5, by decide, by decide +kernel⟩
  · exact ⟨2, 3, by decide, p3, by decide, by decide +kernel⟩
  · exact ⟨3, 7, by decide, p7, by decide, by decide +kernel⟩
  · exact ⟨4, 47, by decide, p47, by decide, by decide +kernel⟩
  · exact ⟨5, 31, by decide, p31, by decide, by decide +kernel⟩
  · exact ⟨6, 191, by decide, p191, by decide, by decide +kernel⟩
  · exact ⟨7, 127, by decide, p127, by decide, by decide +kernel⟩
  · exact ⟨9, 1279, by decide, p1279, by decide, by decide +kernel⟩
  · exact ⟨11, 3583, by decide, p3583, by decide, by decide +kernel⟩
  · exact ⟨11, 5119, by decide, p5119, by decide, by decide +kernel⟩
  · exact ⟨11, 6143, by decide, p6143, by decide, by decide +kernel⟩
  · exact ⟨13, 20479, by decide, p20479, by decide, by decide +kernel⟩
  · exact ⟨13, 8191, by decide, p8191, by decide, by decide +kernel⟩
  · exact ⟨15, 81919, by decide, p81919, by decide, by decide +kernel⟩
  · exact ⟨17, 294911, by decide, p294911, by decide, by decide +kernel⟩
  · exact ⟨19, 1114111, by decide, p1114111, by decide, by decide +kernel⟩
  · exact ⟨17, 131071, by decide, p131071, by decide, by decide +kernel⟩
  · exact ⟨18, 786431, by decide, p786431, by decide, by decide +kernel⟩
  · exact ⟨19, 524287, by decide, p524287, by decide, by decide +kernel⟩
  · exact ⟨23, 17825791, by decide, p17825791, by decide, by decide +kernel⟩
  · exact ⟨23, 14680063, by decide, p14680063, by decide, by decide +kernel⟩
  · exact ⟨26, 138412031, by decide, p138412031, by decide, by decide +kernel⟩
  · exact ⟨27, 260046847, by decide, p260046847, by decide, by decide +kernel⟩
  · exact ⟨31, 4278190079, by decide, p4278190079, by decide, by decide +kernel⟩
  · exact ⟨31, 4261412863, by decide, p4261412863, by decide, by decide +kernel⟩
  · exact ⟨41, 4398113619967, by decide, p4398113619967, by decide, by decide +kernel⟩
  · exact ⟨58, 576460752169205759, by decide, p576460752169205759, by decide, by decide +kernel⟩
  · exact ⟨33, 16911433727, by decide, p16911433727, by decide, by decide +kernel⟩
  · exact ⟨31, 3758096383, by decide, p3758096383, by decide, by decide +kernel⟩
  · exact ⟨43, 17591112302591, by decide, p17591112302591, by decide, by decide +kernel⟩
  · exact ⟨31, 2147483647, by decide, p2147483647, by decide, by decide +kernel⟩
  · exact ⟨33, 21474836479, by decide, p21474836479, by decide, by decide +kernel⟩
  · exact ⟨37, 266287972351, by decide, p266287972351, by decide, by decide +kernel⟩
  · exact ⟨34, 51539607551, by decide, p51539607551, by decide, by decide +kernel⟩
  · exact ⟨39, 1065151889407, by decide, p1065151889407, by decide, by decide +kernel⟩
  · exact ⟨39, 1168231104511, by decide, p1168231104511, by decide, by decide +kernel⟩
  · exact ⟨41, 4260607557631, by decide, p4260607557631, by decide, by decide +kernel⟩
  · exact ⟨38, 824633720831, by decide, p824633720831, by decide, by decide +kernel⟩
  · exact ⟨44, 34634616274943, by decide, p34634616274943, by decide, by decide +kernel⟩
  · exact ⟨47, 280375465082879, by decide, p280375465082879, by decide, by decide +kernel⟩
  · exact ⟨44, 32985348833279, by decide, p32985348833279, by decide, by decide +kernel⟩
  · exact ⟨46, 145135534866431, by decide, p145135534866431, by decide, by decide +kernel⟩
  · exact ⟨43, 26388279066623, by decide, p26388279066623, by decide, by decide +kernel⟩
  · exact ⟨53, 17996806323437567, by decide, p17996806323437567, by decide, by decide +kernel⟩
  · exact ⟨47, 246290604621823, by decide, p246290604621823, by decide, by decide +kernel⟩
  · exact ⟨50, 2322168557862911, by decide, p2322168557862911, by decide, by decide +kernel⟩
  · exact ⟨51, 4362862139015167, by decide, p4362862139015167, by decide, by decide +kernel⟩
  · exact ⟨49, 1407374883553279, by decide, p1407374883553279, by decide, by decide +kernel⟩
  · exact ⟨65, 73786413344884785151, by decide, p73786413344884785151, by decide, by decide +kernel⟩
  · exact ⟨62, 9224497936761618431, by decide, p9224497936761618431, by decide, by decide +kernel⟩
  · exact ⟨57, 290482175965396991, by decide, p290482175965396991, by decide, by decide +kernel⟩
  · exact ⟨57, 292733975779082239, by decide, p292733975779082239, by decide, by decide +kernel⟩
  · exact ⟨73, 18889456924279326113791, by decide, p18889456924279326113791, by decide, by decide +kernel⟩
  · exact ⟨55, 90071992547409919, by decide, p90071992547409919, by decide, by decide +kernel⟩
  · exact ⟨55, 108086391056891903, by decide, p108086391056891903, by decide, by decide +kernel⟩
  · exact ⟨60, 2377900603251621887, by decide, p2377900603251621887, by decide, by decide +kernel⟩
  · exact ⟨71, 4722510598057721069567, by decide, p4722510598057721069567, by decide, by decide +kernel⟩
  · exact ⟨67, 295436135555504537599, by decide, p295436135555504537599, by decide, by decide +kernel⟩
  · exact ⟨65, 74363437047141629951, by decide, p74363437047141629951, by decide, by decide +kernel⟩
  · exact ⟨63, 19599665578316398591, by decide, p19599665578316398591, by decide, by decide +kernel⟩
  · exact ⟨61, 2305843009213693951, by decide, p2305843009213693951, by decide, by decide +kernel⟩
  · exact ⟨74, 37783543548975589097471, by decide, p37783543548975589097471, by decide, by decide +kernel⟩
  · exact ⟨65, 83010348331692982271, by decide, p83010348331692982271, by decide, by decide +kernel⟩
  · exact ⟨64, 55340232221128654847, by decide, p55340232221128654847, by decide, by decide +kernel⟩
  · exact ⟨76, 151078833963681227735039, by decide, p151078833963681227735039, by decide, by decide +kernel⟩
  · exact ⟨71, 4648579506574807007231, by decide, p4648579506574807007231, by decide, by decide +kernel⟩
  · exact ⟨75, 75410289773324647006207, by decide, p75410289773324647006207, by decide, by decide +kernel⟩
  · exact ⟨73, 18594318026299228028927, by decide, p18594318026299228028927, by decide, by decide +kernel⟩
  · exact ⟨119, 1329227995784916463199617418985996287, by decide, p1329227995784916463199617418985996287, by decide, by decide +kernel⟩
  · exact ⟨79, 1207745227993911763402751, by decide, p1207745227993911763402751, by decide, by decide +kernel⟩
  · exact ⟨88, 618967658459448702626955263, by decide, p618967658459448702626955263, by decide, by decide +kernel⟩
  · exact ⟨73, 23611832414348226068479, by decide, p23611832414348226068479, by decide, by decide +kernel⟩
  · exact ⟨76, 141670994486089356410879, by decide, p141670994486089356410879, by decide, by decide +kernel⟩
  · exact ⟨93, 19807021739100152919805132799, by decide, p19807021739100152919805132799, by decide, by decide +kernel⟩
  · exact ⟨82, 9633627625054076235939839, by decide, p9633627625054076235939839, by decide, by decide +kernel⟩
  · exact ⟨76, 226673591177742970257407, by decide, p226673591177742970257407, by decide, by decide +kernel⟩
  · exact ⟨87, 309333894093893240077942783, by decide, p309333894093893240077942783, by decide, by decide +kernel⟩
  · exact ⟨83, 19645044568737724088975359, by decide, p19645044568737724088975359, by decide, by decide +kernel⟩
  · exact ⟨114, 41538374867674158118436656046407679, by decide, p41538374867674158118436656046407679, by decide, by decide +kernel⟩
  · exact ⟨83, 18133887294219437620592639, by decide, p18133887294219437620592639, by decide, by decide +kernel⟩
  · exact ⟨95, 79225744662625108335194537983, by decide, p79225744662625108335194537983, by decide, by decide +kernel⟩
  · exact ⟨85, 72535549176877750482370559, by decide, p72535549176877750482370559, by decide, by decide +kernel⟩
  · exact ⟨99, 1267640928821672484463305555967, by decide, p1267640928821672484463305555967, by decide, by decide +kernel⟩
  · exact ⟨95, 79208819701150503526748651519, by decide, p79208819701150503526748651519, by decide, by decide +kernel⟩
  · exact ⟨115, 83076749775242868284156074858119167, by decide, p83076749775242868284156074858119167, by decide, by decide +kernel⟩
  · exact ⟨93, 19729669376110748131204792319, by decide, p19729669376110748131204792319, by decide, by decide +kernel⟩
  · exact ⟨99, 1267805342733140074031065595903, by decide, p1267805342733140074031065595903, by decide, by decide +kernel⟩
  · exact ⟨94, 39923566266953513865496756223, by decide, p39923566266953513865496756223, by decide, by decide +kernel⟩
  · exact ⟨89, 618970019642690137449562111, by decide, p618970019642690137449562111, by decide, by decide +kernel⟩
  · exact ⟨106, 162260514769252648771852909412351, by decide, p162260514769252648771852909412351, by decide, by decide +kernel⟩
  · exact ⟨95, 81704042592835098143342198783, by decide, p81704042592835098143342198783, by decide, by decide +kernel⟩
  · exact ⟨107, 324513601898269585262056424079359, by decide, p324513601898269585262056424079359, by decide, by decide +kernel⟩
  · exact ⟨99, 1277554120542512443695896199167, by decide, p1277554120542512443695896199167, by decide, by decide +kernel⟩
  · exact ⟨94, 59421121885698253195157962751, by decide, p59421121885698253195157962751, by decide, by decide +kernel⟩
  · exact ⟨102, 10101590720568703043176853667839, by decide, p10101590720568703043176853667839, by decide, by decide +kernel⟩
  · exact ⟨99, 1346878762742493739090247155711, by decide, p1346878762742493739090247155711, by decide, by decide +kernel⟩
  · exact ⟨109, 1297915758308678378457436994404351, by decide, p1297915758308678378457436994404351, by decide, by decide +kernel⟩
  · exact ⟨103, 19965496953594613073573075484671, by decide, p19965496953594613073573075484671, by decide, by decide +kernel⟩
  · exact ⟨101, 5704427701027032306735164424191, by decide, p5704427701027032306735164424191, by decide, by decide +kernel⟩
  · exact ⟨123, 21267646664908053738231511467782307839, by decide, p21267646664908053738231511467782307839, by decide, by decide +kernel⟩
