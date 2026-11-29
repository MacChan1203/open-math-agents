import Init

/-! Exact arithmetic certificate for the seven aligned rows in Erdős 396.
The bounded carry count reads 80 digits. The endpoint has fewer than 80
binary digits, so this suffices in every prime base. The accompanying integer
verifier checks primality and gives an independent Legendre valuation sum. -/

namespace AlignedSeven.Arithmetic

def endpoint : Nat := 43430692620486779999999

def carryCount (p : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | steps + 1, n, incoming =>
    let next := (2 * (n % p) + incoming) / p
    next + carryCount p steps (n / p) next

theorem aligned : endpoint + 1 = 210^7 * 2411358 := by decide

theorem fitsIn80Digits : endpoint < 2^80 := by decide

theorem row_0 : endpoint - 0 = 4241 * 117990599 * 86792275961 := by decide

theorem row_1 : endpoint - 1 = 2 * 101 * 746719711 * 287930565709 := by decide

theorem row_2 : endpoint - 2 = 3 * 71 * 24103 * 48603791 * 174050753 := by decide

theorem row_3 : endpoint - 3 = 2 * 2 * 11 * 17 * 5209 * 40357 * 259339 * 1065011 := by decide

theorem row_4 : endpoint - 4 = 5 * 100907 * 383321 * 224565400517 := by decide

theorem row_5 : endpoint - 5 = 2 * 3 * 167 * 7723 * 149341 * 37580620279 := by decide

theorem row_6 : endpoint - 6 = 7 * 23 * 23 * 31 * 149273149 * 2534542949 := by decide

theorem carries_2 : 4 ≤ carryCount 2 80 endpoint 0 := by decide

theorem carries_3 : 2 ≤ carryCount 3 80 endpoint 0 := by decide

theorem carries_5 : 1 ≤ carryCount 5 80 endpoint 0 := by decide

theorem carries_7 : 1 ≤ carryCount 7 80 endpoint 0 := by decide

theorem carries_11 : 1 ≤ carryCount 11 80 endpoint 0 := by decide

theorem carries_17 : 1 ≤ carryCount 17 80 endpoint 0 := by decide

theorem carries_23 : 2 ≤ carryCount 23 80 endpoint 0 := by decide

theorem carries_31 : 1 ≤ carryCount 31 80 endpoint 0 := by decide

theorem carries_71 : 1 ≤ carryCount 71 80 endpoint 0 := by decide

theorem carries_101 : 1 ≤ carryCount 101 80 endpoint 0 := by decide

theorem carries_167 : 1 ≤ carryCount 167 80 endpoint 0 := by decide

theorem carries_4241 : 1 ≤ carryCount 4241 80 endpoint 0 := by decide

theorem carries_5209 : 1 ≤ carryCount 5209 80 endpoint 0 := by decide

theorem carries_7723 : 1 ≤ carryCount 7723 80 endpoint 0 := by decide

theorem carries_24103 : 1 ≤ carryCount 24103 80 endpoint 0 := by decide

theorem carries_40357 : 1 ≤ carryCount 40357 80 endpoint 0 := by decide

theorem carries_100907 : 1 ≤ carryCount 100907 80 endpoint 0 := by decide

theorem carries_149341 : 1 ≤ carryCount 149341 80 endpoint 0 := by decide

theorem carries_259339 : 1 ≤ carryCount 259339 80 endpoint 0 := by decide

theorem carries_383321 : 1 ≤ carryCount 383321 80 endpoint 0 := by decide

theorem carries_1065011 : 1 ≤ carryCount 1065011 80 endpoint 0 := by decide

theorem carries_48603791 : 1 ≤ carryCount 48603791 80 endpoint 0 := by decide

theorem carries_117990599 : 1 ≤ carryCount 117990599 80 endpoint 0 := by decide

theorem carries_149273149 : 1 ≤ carryCount 149273149 80 endpoint 0 := by decide

theorem carries_174050753 : 1 ≤ carryCount 174050753 80 endpoint 0 := by decide

theorem carries_746719711 : 1 ≤ carryCount 746719711 80 endpoint 0 := by decide

theorem carries_2534542949 : 1 ≤ carryCount 2534542949 80 endpoint 0 := by decide

theorem carries_37580620279 : 1 ≤ carryCount 37580620279 80 endpoint 0 := by decide

theorem carries_86792275961 : 1 ≤ carryCount 86792275961 80 endpoint 0 := by decide

theorem carries_224565400517 : 1 ≤ carryCount 224565400517 80 endpoint 0 := by decide

theorem carries_287930565709 : 1 ≤ carryCount 287930565709 80 endpoint 0 := by decide

end AlignedSeven.Arithmetic
