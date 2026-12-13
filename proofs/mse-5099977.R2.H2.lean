import OMAReductions.R_mse_5099977_R2

-- Credit: @MacChan1203
-- If r divides both nk+1 and n^2-1, it divides n(n+k).
-- Neither factor can absorb it when n+k is prime and r ≤ n.

theorem OMA.solution : OMA.R_mse_5099977_R2.H2 := by
  intro n k hn hk hkn hp
  have hlarge : n < n*k+1 := by
    have hm := Nat.mul_le_mul_left n hk
    rw [Nat.mul_one] at hm
    omega
  constructor
  · intro hc
    let r := (n*k+1).minFac
    have hr : r.Prime := Nat.minFac_prime (by omega : n*k+1 ≠ 1)
    have hd : r ∣ n*k+1 := Nat.minFac_dvd _
    have hrn : r ≤ n := by
      have hs : r^2 ≤ n*k+1 := Nat.minFac_sq_le_self (by omega) hc
      have he := Nat.mul_le_mul_left n hkn
      by_contra h
      have hge : n+1 ≤ r := by omega
      have hh := Nat.mul_le_mul hge hge
      nlinarith
    have hnot : ¬ r ∣ n := by
      intro h
      have hu : r ∣ 1 := by
        have ht : r ∣ n*k := dvd_mul_of_dvd_left h k
        simpa only [Nat.add_sub_cancel_left] using Nat.dvd_sub hd ht
      exact hr.ne_one (Nat.dvd_one.mp hu)
    refine ⟨r, hr, hrn, ?_, hd⟩
    intro hbad
    have hs := (hr.dvd_mul.mp hbad).resolve_left hnot
    have he : n^2 - 1 + (n*k+1) = n*(n+k) := by
      have hb : 1 ≤ n^2 := by nlinarith
      rw [show n*(n+k) = n^2 + n*k by ring]
      omega
    have hm : r ∣ n*(n+k) := by
      rw [← he]
      exact dvd_add hs hd
    have hsum := (hr.dvd_mul.mp hm).resolve_left hnot
    have heq := (hp.eq_one_or_self_of_dvd r hsum).resolve_left hr.ne_one
    omega
  · rintro ⟨r, hr, hrn, _, hd⟩ hq
    have heq := (hq.eq_one_or_self_of_dvd r hd).resolve_left hr.ne_one
    omega
