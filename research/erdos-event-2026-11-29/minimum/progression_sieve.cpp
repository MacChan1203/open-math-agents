// Verify the k=6 progression in blocks. Compile with:
// g++ -std=c++17 -O3 progression_sieve.cpp -lgmp -o progression_sieve
// Positive parameters are inclusive. Standard output holds the unresolved rows.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <gmp.h>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Word = unsigned long long;
using Wide = __uint128_t;
constexpr Word modulus = 18010885410000000ULL;  // 210^7
constexpr int sieveLimit = 750000;
constexpr int blockSize = 131072;

std::string decimal(Wide x) {
    std::string result;
    do { result.push_back('0' + x % 10); x /= 10; } while (x);
    std::reverse(result.begin(), result.end());
    return result;
}

int carryCount(Wide n, Wide p) {
    int carry = 0, count = 0;
    while (n) {
        const Wide digit = n % p;
        n /= p;
        carry = 2 * digit + carry >= p;
        count += carry;
    }
    return count;
}

int inverse(int x, int prime) {
    long long factor = x, result = 1;
    for (int e = prime - 2; e; e /= 2) {
        if (e % 2) result = result * factor % prime;
        factor = factor * factor % prime;
    }
    return static_cast<int>(result);
}

// Called only for odd candidates > sieveLimit^2, and only when x <=
// 210^7*17,000,000 < 318665857834031151167461. In this interval the
// first 12 prime bases prove primality (Sorenson & Webster, Math. Comp. 86).
bool primeInRange(Wide x) {
    if (x > Wide(modulus) * 17000000) throw std::range_error("primality bound");
    constexpr int bases[] = {2,3,5,7,11,13,17,19,23,29,31,37};
    mpz_t n, oddPart, base, residue, minusOne;
    mpz_inits(n, oddPart, base, residue, minusOne, nullptr);
    Word limbs[] = {Word(x), Word(x >> 64)};
    mpz_import(n, 2, -1, sizeof(Word), 0, 0, limbs);
    // GMP's fast prefilter only sends fewer values on to the 12-base proof.
    bool passes = mpz_probab_prime_p(n, 3) != 0;
    mpz_sub_ui(minusOne, n, 1);
    const auto twos = mpz_scan1(minusOne, 0);
    mpz_tdiv_q_2exp(oddPart, minusOne, twos);
    for (int b : bases) {
        if (!passes) break;
        mpz_set_ui(base, b);
        mpz_powm(residue, base, oddPart, n);
        if (mpz_cmp_ui(residue, 1) == 0 || mpz_cmp(residue, minusOne) == 0) continue;
        passes = false;
        for (unsigned s = 1; s < twos; ++s) {
            mpz_mul(residue, residue, residue);
            mpz_mod(residue, residue, n);
            if (mpz_cmp(residue, minusOne) == 0) { passes = true; break; }
        }
    }
    mpz_clears(n, oddPart, base, residue, minusOne, nullptr);
    return passes;
}

struct SievePrime { int p; int inverseModulus; };
std::vector<SievePrime> primes() {
    std::vector<bool> composite(sieveLimit + 1);
    std::vector<SievePrime> result;
    for (int p = 2; p <= sieveLimit; ++p) {
        if (composite[p]) continue;
        for (long long j = 1LL*p*p; j <= sieveLimit; j += p) composite[j] = true;
        if (modulus % p) result.push_back({p, inverse(modulus % p, p)});
    }
    return result;
}

void scan(int start, int end, const std::vector<SievePrime>& primes) {
    const int nParams = end - start + 1;
    std::vector<bool> live(nParams, true);
    std::vector<std::vector<Wide>> unresolved(nParams);
    std::vector<Wide> residual(nParams);
    for (int j = 1; j <= 7; ++j) {
        // The row indexed by j is n-(j-1) = 210^7*t-j.
        for (int i = 0; i < nParams; ++i) if (live[i]) {
            Wide value = Wide(modulus) * (start+i) - j;
            for (int p : {2,3,5,7}) while (value % p == 0) value /= p;
            residual[i] = value;
        }
        for (auto [p, inv] : primes) {
            const int first = ((1LL*j*inv-start) % p + p) % p;
            for (int i = first; i < nParams; i += p) if (live[i]) {
                int e = 0;
                do { residual[i] /= p; ++e; } while (residual[i] % p == 0);
                if (carryCount(Wide(modulus)*(start+i)-1, p) < e) live[i] = false;
            }
        }
        for (int i = 0; i < nParams; ++i) if (live[i] && residual[i] != 1) {
            const Wide value = residual[i];
            // Once all primes through the cutoff are stripped, a nonunit
            // remainder at most cutoff^2 must itself be a prime.
            if (value <= Word(sieveLimit)*sieveLimit || primeInRange(value)) {
                if (carryCount(Wide(modulus)*(start+i)-1, value) == 0) live[i] = false;
            } else {
                unresolved[i].push_back(value);
            }
        }
    }
    for (int i = 0; i < nParams; ++i) if (live[i]) {
        std::cout << start+i;
        for (Wide value : unresolved[i]) std::cout << ' ' << decimal(value);
        std::cout << '\n';
    }
}

int main(int argc, char** argv) {
    if (argc != 3) return 2;
    const int first = std::stoi(argv[1]), last = std::stoi(argv[2]);
    if (first < 1 || last < first || last > 17000000) return 2;
    const auto trial = primes();
    for (int start = first; start <= last; start += blockSize)
        scan(start, std::min(start+blockSize-1, last), trial);
}
