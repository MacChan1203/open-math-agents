import OMAReductions.R_oeis_a189024_R1_H2_R1

-- A189024. The intervals below are half-open and meet at their endpoints.
-- Each row gives its left endpoint, its right endpoint and a single prime.
-- Credit: @MacChan1203

namespace A189024Cover

def Covers (lo hi : ℕ) : Prop :=
  ∀ n : ℕ, lo ≤ n → n < hi → ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p)^2 < n

lemma block (lo hi p : ℕ) (hp : p.Prime) (hb : p ≤ lo ∧ (hi - p)^2 < lo) :
    Covers lo hi := by
  intro n hn h
  refine ⟨p, hp, hb.1.trans hn, ?_⟩
  exact lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.sub_le_sub_right h.le p) 2)
    (lt_of_lt_of_le hb.2 hn)

lemma glue {lo mid hi : ℕ} (a : Covers lo mid) (b : Covers mid hi) :
    Covers lo hi := by
  intro n hl hr
  by_cases h : n < mid
  · exact a n hl h
  · exact b n (Nat.le_of_not_lt h) hr

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma range5001 : Covers 5001 6088 :=
  (glue
    (glue
      (glue
        (glue
          (block 5001 5069 4999 (by norm_num) (by decide))
          (block 5069 5130 5059 (by norm_num) (by decide)))
        (glue
          (block 5130 5190 5119 (by norm_num) (by decide))
          (block 5190 5261 5189 (by norm_num) (by decide))))
      (glue
        (glue
          (block 5261 5333 5261 (by norm_num) (by decide))
          (block 5333 5406 5333 (by norm_num) (by decide)))
        (glue
          (block 5406 5472 5399 (by norm_num) (by decide))
          (block 5472 5544 5471 (by norm_num) (by decide)))))
    (glue
      (glue
        (glue
          (block 5544 5605 5531 (by norm_num) (by decide))
          (block 5605 5665 5591 (by norm_num) (by decide)))
        (glue
          (block 5665 5734 5659 (by norm_num) (by decide))
          (block 5734 5792 5717 (by norm_num) (by decide))))
      (glue
        (glue
          (block 5792 5867 5791 (by norm_num) (by decide))
          (block 5867 5943 5867 (by norm_num) (by decide)))
        (glue
          (block 5943 6016 5939 (by norm_num) (by decide))
          (block 6016 6088 6011 (by norm_num) (by decide))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma range6088 : Covers 6088 7277 :=
  (glue
    (glue
      (glue
        (glue
          (block 6088 6157 6079 (by norm_num) (by decide))
          (block 6157 6229 6151 (by norm_num) (by decide)))
        (glue
          (block 6229 6307 6229 (by norm_num) (by decide))
          (block 6307 6380 6301 (by norm_num) (by decide))))
      (glue
        (glue
          (block 6380 6458 6379 (by norm_num) (by decide))
          (block 6458 6531 6451 (by norm_num) (by decide)))
        (glue
          (block 6531 6609 6529 (by norm_num) (by decide))
          (block 6609 6688 6607 (by norm_num) (by decide)))))
    (glue
      (glue
        (glue
          (block 6688 6760 6679 (by norm_num) (by decide))
          (block 6760 6819 6737 (by norm_num) (by decide)))
        (glue
          (block 6819 6885 6803 (by norm_num) (by decide))
          (block 6885 6965 6883 (by norm_num) (by decide))))
      (glue
        (glue
          (block 6965 7044 6961 (by norm_num) (by decide))
          (block 7044 7126 7043 (by norm_num) (by decide)))
        (glue
          (block 7126 7205 7121 (by norm_num) (by decide))
          (block 7205 7277 7193 (by norm_num) (by decide))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma range7277 : Covers 7277 8619 :=
  (glue
    (glue
      (glue
        (glue
          (block 7277 7338 7253 (by norm_num) (by decide))
          (block 7338 7418 7333 (by norm_num) (by decide)))
        (glue
          (block 7418 7503 7417 (by norm_num) (by decide))
          (block 7503 7585 7499 (by norm_num) (by decide))))
      (glue
        (glue
          (block 7585 7670 7583 (by norm_num) (by decide))
          (block 7670 7756 7669 (by norm_num) (by decide)))
        (glue
          (block 7756 7841 7753 (by norm_num) (by decide))
          (block 7841 7929 7841 (by norm_num) (by decide)))))
    (glue
      (glue
        (glue
          (block 7929 8016 7927 (by norm_num) (by decide))
          (block 8016 8100 8011 (by norm_num) (by decide)))
        (glue
          (block 8100 8182 8093 (by norm_num) (by decide))
          (block 8182 8269 8179 (by norm_num) (by decide))))
      (glue
        (glue
          (block 8269 8359 8269 (by norm_num) (by decide))
          (block 8359 8444 8353 (by norm_num) (by decide)))
        (glue
          (block 8444 8534 8443 (by norm_num) (by decide))
          (block 8534 8619 8527 (by norm_num) (by decide))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma range8619 : Covers 8619 10072 :=
  (glue
    (glue
      (glue
        (glue
          (block 8619 8701 8609 (by norm_num) (by decide))
          (block 8701 8792 8699 (by norm_num) (by decide)))
        (glue
          (block 8792 8876 8783 (by norm_num) (by decide))
          (block 8876 8961 8867 (by norm_num) (by decide))))
      (glue
        (glue
          (block 8961 9045 8951 (by norm_num) (by decide))
          (block 9045 9138 9043 (by norm_num) (by decide)))
        (glue
          (block 9138 9232 9137 (by norm_num) (by decide))
          (block 9232 9323 9227 (by norm_num) (by decide)))))
    (glue
      (glue
        (glue
          (block 9323 9419 9323 (by norm_num) (by decide))
          (block 9419 9516 9419 (by norm_num) (by decide)))
        (glue
          (block 9516 9608 9511 (by norm_num) (by decide))
          (block 9608 9699 9601 (by norm_num) (by decide))))
      (glue
        (glue
          (block 9699 9795 9697 (by norm_num) (by decide))
          (block 9795 9889 9791 (by norm_num) (by decide)))
        (glue
          (block 9889 9986 9887 (by norm_num) (by decide))
          (block 9986 10072 9973 (by norm_num) (by decide))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma range10072 : Covers 10072 11658 :=
  (glue
    (glue
      (glue
        (glue
          (block 10072 10169 10069 (by norm_num) (by decide))
          (block 10169 10269 10169 (by norm_num) (by decide)))
        (glue
          (block 10269 10368 10267 (by norm_num) (by decide))
          (block 10368 10458 10357 (by norm_num) (by decide))))
      (glue
        (glue
          (block 10458 10559 10457 (by norm_num) (by decide))
          (block 10559 10661 10559 (by norm_num) (by decide)))
        (glue
          (block 10661 10760 10657 (by norm_num) (by decide))
          (block 10760 10856 10753 (by norm_num) (by decide)))))
    (glue
      (glue
        (glue
          (block 10856 10957 10853 (by norm_num) (by decide))
          (block 10957 11061 10957 (by norm_num) (by decide)))
        (glue
          (block 11061 11164 11059 (by norm_num) (by decide))
          (block 11164 11266 11161 (by norm_num) (by decide))))
      (glue
        (glue
          (block 11266 11367 11261 (by norm_num) (by decide))
          (block 11367 11459 11353 (by norm_num) (by decide)))
        (glue
          (block 11459 11554 11447 (by norm_num) (by decide))
          (block 11554 11658 11551 (by norm_num) (by decide))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma range11658 : Covers 11658 13344 :=
  (glue
    (glue
      (glue
        (glue
          (block 11658 11764 11657 (by norm_num) (by decide))
          (block 11764 11851 11743 (by norm_num) (by decide)))
        (glue
          (block 11851 11947 11839 (by norm_num) (by decide))
          (block 11947 12050 11941 (by norm_num) (by decide))))
      (glue
        (glue
          (block 12050 12158 12049 (by norm_num) (by decide))
          (block 12158 12267 12157 (by norm_num) (by decide)))
        (glue
          (block 12267 12373 12263 (by norm_num) (by decide))
          (block 12373 12484 12373 (by norm_num) (by decide)))))
    (glue
      (glue
        (glue
          (block 12484 12590 12479 (by norm_num) (by decide))
          (block 12590 12701 12589 (by norm_num) (by decide)))
        (glue
          (block 12701 12809 12697 (by norm_num) (by decide))
          (block 12809 12922 12809 (by norm_num) (by decide))))
      (glue
        (glue
          (block 12922 13032 12919 (by norm_num) (by decide))
          (block 13032 13123 13009 (by norm_num) (by decide)))
        (glue
          (block 13123 13235 13121 (by norm_num) (by decide))
          (block 13235 13344 13229 (by norm_num) (by decide))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma range13344 : Covers 13344 15139 :=
  (glue
    (glue
      (glue
        (glue
          (block 13344 13454 13339 (by norm_num) (by decide))
          (block 13454 13566 13451 (by norm_num) (by decide)))
        (glue
          (block 13566 13669 13553 (by norm_num) (by decide))
          (block 13669 13785 13669 (by norm_num) (by decide))))
      (glue
        (glue
          (block 13785 13898 13781 (by norm_num) (by decide))
          (block 13898 14000 13883 (by norm_num) (by decide)))
        (glue
          (block 14000 14117 13999 (by norm_num) (by decide))
          (block 14117 14225 14107 (by norm_num) (by decide)))))
    (glue
      (glue
        (glue
          (block 14225 14340 14221 (by norm_num) (by decide))
          (block 14340 14446 14327 (by norm_num) (by decide)))
        (glue
          (block 14446 14557 14437 (by norm_num) (by decide))
          (block 14557 14677 14557 (by norm_num) (by decide))))
      (glue
        (glue
          (block 14677 14790 14669 (by norm_num) (by decide))
          (block 14790 14904 14783 (by norm_num) (by decide)))
        (glue
          (block 14904 15019 14897 (by norm_num) (by decide))
          (block 15019 15139 15017 (by norm_num) (by decide))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma range15139 : Covers 15139 17073 :=
  (glue
    (glue
      (glue
        (glue
          (block 15139 15262 15139 (by norm_num) (by decide))
          (block 15262 15382 15259 (by norm_num) (by decide)))
        (glue
          (block 15382 15501 15377 (by norm_num) (by decide))
          (block 15501 15621 15497 (by norm_num) (by decide))))
      (glue
        (glue
          (block 15621 15743 15619 (by norm_num) (by decide))
          (block 15743 15864 15739 (by norm_num) (by decide)))
        (glue
          (block 15864 15984 15859 (by norm_num) (by decide))
          (block 15984 16099 15973 (by norm_num) (by decide)))))
    (glue
      (glue
        (glue
          (block 16099 16223 16097 (by norm_num) (by decide))
          (block 16223 16350 16223 (by norm_num) (by decide)))
        (glue
          (block 16350 16476 16349 (by norm_num) (by decide))
          (block 16476 16581 16453 (by norm_num) (by decide))))
      (glue
        (glue
          (block 16581 16701 16573 (by norm_num) (by decide))
          (block 16701 16828 16699 (by norm_num) (by decide)))
        (glue
          (block 16828 16952 16823 (by norm_num) (by decide))
          (block 16952 17073 16943 (by norm_num) (by decide))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma range17073 : Covers 17073 19056 :=
  (glue
    (glue
      (glue
        (glue
          (block 17073 17183 17053 (by norm_num) (by decide))
          (block 17183 17314 17183 (by norm_num) (by decide)))
        (glue
          (block 17314 17430 17299 (by norm_num) (by decide))
          (block 17430 17551 17419 (by norm_num) (by decide))))
      (glue
        (glue
          (block 17551 17683 17551 (by norm_num) (by decide))
          (block 17683 17815 17683 (by norm_num) (by decide)))
        (glue
          (block 17815 17940 17807 (by norm_num) (by decide))
          (block 17940 18072 17939 (by norm_num) (by decide)))))
    (glue
      (glue
        (glue
          (block 18072 18195 18061 (by norm_num) (by decide))
          (block 18195 18325 18191 (by norm_num) (by decide)))
        (glue
          (block 18325 18448 18313 (by norm_num) (by decide))
          (block 18448 18578 18443 (by norm_num) (by decide))))
      (glue
        (glue
          (block 18578 18689 18553 (by norm_num) (by decide))
          (block 18689 18815 18679 (by norm_num) (by decide)))
        (glue
          (block 18815 18940 18803 (by norm_num) (by decide))
          (block 18940 19056 18919 (by norm_num) (by decide))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma range19056 : Covers 19056 21234 :=
  (glue
    (glue
      (glue
        (glue
          (block 19056 19189 19051 (by norm_num) (by decide))
          (block 19189 19321 19183 (by norm_num) (by decide)))
        (glue
          (block 19321 19457 19319 (by norm_num) (by decide))
          (block 19457 19596 19457 (by norm_num) (by decide))))
      (glue
        (glue
          (block 19596 19722 19583 (by norm_num) (by decide))
          (block 19722 19857 19717 (by norm_num) (by decide)))
        (glue
          (block 19857 19993 19853 (by norm_num) (by decide))
          (block 19993 20134 19993 (by norm_num) (by decide)))))
    (glue
      (glue
        (glue
          (block 20134 20270 20129 (by norm_num) (by decide))
          (block 20270 20411 20269 (by norm_num) (by decide)))
        (glue
          (block 20411 20553 20411 (by norm_num) (by decide))
          (block 20553 20694 20551 (by norm_num) (by decide))))
      (glue
        (glue
          (block 20694 20836 20693 (by norm_num) (by decide))
          (block 20836 20953 20809 (by norm_num) (by decide)))
        (glue
          (block 20953 21091 20947 (by norm_num) (by decide))
          (block 21091 21234 21089 (by norm_num) (by decide))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma range21234 : Covers 21234 23463 :=
  (glue
    (glue
      (glue
        (glue
          (block 21234 21372 21227 (by norm_num) (by decide))
          (block 21372 21493 21347 (by norm_num) (by decide)))
        (glue
          (block 21493 21639 21493 (by norm_num) (by decide))
          (block 21639 21764 21617 (by norm_num) (by decide))))
      (glue
        (glue
          (block 21764 21904 21757 (by norm_num) (by decide))
          (block 21904 22040 21893 (by norm_num) (by decide)))
        (glue
          (block 22040 22187 22039 (by norm_num) (by decide))
          (block 22187 22319 22171 (by norm_num) (by decide)))))
    (glue
      (glue
        (glue
          (block 22319 22456 22307 (by norm_num) (by decide))
          (block 22456 22602 22453 (by norm_num) (by decide)))
        (glue
          (block 22602 22723 22573 (by norm_num) (by decide))
          (block 22723 22871 22721 (by norm_num) (by decide))))
      (glue
        (glue
          (block 22871 23022 22871 (by norm_num) (by decide))
          (block 23022 23172 23021 (by norm_num) (by decide)))
        (glue
          (block 23172 23319 23167 (by norm_num) (by decide))
          (block 23319 23463 23311 (by norm_num) (by decide))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma range23463 : Covers 23463 25839 :=
  (glue
    (glue
      (glue
        (glue
          (block 23463 23612 23459 (by norm_num) (by decide))
          (block 23612 23762 23609 (by norm_num) (by decide)))
        (glue
          (block 23762 23915 23761 (by norm_num) (by decide))
          (block 23915 24065 23911 (by norm_num) (by decide))))
      (glue
        (glue
          (block 24065 24216 24061 (by norm_num) (by decide))
          (block 24216 24358 24203 (by norm_num) (by decide)))
        (glue
          (block 24358 24493 24337 (by norm_num) (by decide))
          (block 24493 24637 24481 (by norm_num) (by decide)))))
    (glue
      (glue
        (glue
          (block 24637 24787 24631 (by norm_num) (by decide))
          (block 24787 24938 24781 (by norm_num) (by decide)))
        (glue
          (block 24938 25080 24923 (by norm_num) (by decide))
          (block 25080 25231 25073 (by norm_num) (by decide))))
      (glue
        (glue
          (block 25231 25387 25229 (by norm_num) (by decide))
          (block 25387 25532 25373 (by norm_num) (by decide)))
        (glue
          (block 25532 25682 25523 (by norm_num) (by decide))
          (block 25682 25839 25679 (by norm_num) (by decide))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma range25839 : Covers 25839 28290 :=
  (glue
    (glue
      (glue
        (glue
          (block 25839 25979 25819 (by norm_num) (by decide))
          (block 25979 26130 25969 (by norm_num) (by decide)))
        (glue
          (block 26130 26280 26119 (by norm_num) (by decide))
          (block 26280 26429 26267 (by norm_num) (by decide))))
      (glue
        (glue
          (block 26429 26585 26423 (by norm_num) (by decide))
          (block 26585 26736 26573 (by norm_num) (by decide)))
        (glue
          (block 26736 26894 26731 (by norm_num) (by decide))
          (block 26894 27056 26893 (by norm_num) (by decide)))))
    (glue
      (glue
        (glue
          (block 27056 27207 27043 (by norm_num) (by decide))
          (block 27207 27361 27197 (by norm_num) (by decide)))
        (glue
          (block 27361 27526 27361 (by norm_num) (by decide))
          (block 27526 27674 27509 (by norm_num) (by decide))))
      (glue
        (glue
          (block 27674 27839 27673 (by norm_num) (by decide))
          (block 27839 27993 27827 (by norm_num) (by decide)))
        (glue
          (block 27993 28150 27983 (by norm_num) (by decide))
          (block 28150 28290 28123 (by norm_num) (by decide))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma range28290 : Covers 28290 30938 :=
  (glue
    (glue
      (glue
        (glue
          (block 28290 28457 28289 (by norm_num) (by decide))
          (block 28457 28615 28447 (by norm_num) (by decide)))
        (glue
          (block 28615 28776 28607 (by norm_num) (by decide))
          (block 28776 28940 28771 (by norm_num) (by decide))))
      (glue
        (glue
          (block 28940 29103 28933 (by norm_num) (by decide))
          (block 29103 29271 29101 (by norm_num) (by decide)))
        (glue
          (block 29271 29440 29269 (by norm_num) (by decide))
          (block 29440 29608 29437 (by norm_num) (by decide)))))
    (glue
      (glue
        (glue
          (block 29608 29771 29599 (by norm_num) (by decide))
          (block 29771 29933 29761 (by norm_num) (by decide)))
        (glue
          (block 29933 30100 29927 (by norm_num) (by decide))
          (block 30100 30270 30097 (by norm_num) (by decide))))
      (glue
        (glue
          (block 30270 30442 30269 (by norm_num) (by decide))
          (block 30442 30605 30431 (by norm_num) (by decide)))
        (glue
          (block 30605 30767 30593 (by norm_num) (by decide))
          (block 30767 30938 30763 (by norm_num) (by decide))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma range30938 : Covers 30938 33686 :=
  (glue
    (glue
      (glue
        (glue
          (block 30938 31112 30937 (by norm_num) (by decide))
          (block 31112 31267 31091 (by norm_num) (by decide)))
        (glue
          (block 31267 31443 31267 (by norm_num) (by decide))
          (block 31443 31574 31397 (by norm_num) (by decide))))
      (glue
        (glue
          (block 31574 31750 31573 (by norm_num) (by decide))
          (block 31750 31919 31741 (by norm_num) (by decide)))
        (glue
          (block 31919 32085 31907 (by norm_num) (by decide))
          (block 32085 32262 32083 (by norm_num) (by decide)))))
    (glue
      (glue
        (glue
          (block 32262 32440 32261 (by norm_num) (by decide))
          (block 32440 32609 32429 (by norm_num) (by decide)))
        (glue
          (block 32609 32789 32609 (by norm_num) (by decide))
          (block 32789 32970 32789 (by norm_num) (by decide))))
      (glue
        (glue
          (block 32970 33150 32969 (by norm_num) (by decide))
          (block 33150 33331 33149 (by norm_num) (by decide)))
        (glue
          (block 33331 33513 33331 (by norm_num) (by decide))
          (block 33513 33686 33503 (by norm_num) (by decide))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma range33686 : Covers 33686 36533 :=
  (glue
    (glue
      (glue
        (glue
          (block 33686 33862 33679 (by norm_num) (by decide))
          (block 33862 34041 33857 (by norm_num) (by decide)))
        (glue
          (block 34041 34223 34039 (by norm_num) (by decide))
          (block 34223 34401 34217 (by norm_num) (by decide))))
      (glue
        (glue
          (block 34401 34566 34381 (by norm_num) (by decide))
          (block 34566 34734 34549 (by norm_num) (by decide)))
        (glue
          (block 34734 34915 34729 (by norm_num) (by decide))
          (block 34915 35099 34913 (by norm_num) (by decide)))))
    (glue
      (glue
        (glue
          (block 35099 35286 35099 (by norm_num) (by decide))
          (block 35286 35468 35281 (by norm_num) (by decide)))
        (glue
          (block 35468 35649 35461 (by norm_num) (by decide))
          (block 35649 35805 35617 (by norm_num) (by decide))))
      (glue
        (glue
          (block 35805 35992 35803 (by norm_num) (by decide))
          (block 35992 36172 35983 (by norm_num) (by decide)))
        (glue
          (block 36172 36351 36161 (by norm_num) (by decide))
          (block 36351 36533 36343 (by norm_num) (by decide))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma range36533 : Covers 36533 39511 :=
  (glue
    (glue
      (glue
        (glue
          (block 36533 36720 36529 (by norm_num) (by decide))
          (block 36720 36904 36713 (by norm_num) (by decide)))
        (glue
          (block 36904 37093 36901 (by norm_num) (by decide))
          (block 37093 37279 37087 (by norm_num) (by decide))))
      (glue
        (glue
          (block 37279 37470 37277 (by norm_num) (by decide))
          (block 37470 37656 37463 (by norm_num) (by decide)))
        (glue
          (block 37656 37843 37649 (by norm_num) (by decide))
          (block 37843 38025 37831 (by norm_num) (by decide)))))
    (glue
      (glue
        (glue
          (block 38025 38205 38011 (by norm_num) (by decide))
          (block 38205 38396 38201 (by norm_num) (by decide)))
        (glue
          (block 38396 38588 38393 (by norm_num) (by decide))
          (block 38588 38765 38569 (by norm_num) (by decide))))
      (glue
        (glue
          (block 38765 38945 38749 (by norm_num) (by decide))
          (block 38945 39130 38933 (by norm_num) (by decide)))
        (glue
          (block 39130 39316 39119 (by norm_num) (by decide))
          (block 39316 39511 39313 (by norm_num) (by decide))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma range39511 : Covers 39511 42614 :=
  (glue
    (glue
      (glue
        (glue
          (block 39511 39709 39511 (by norm_num) (by decide))
          (block 39709 39908 39709 (by norm_num) (by decide)))
        (glue
          (block 39908 40100 39901 (by norm_num) (by decide))
          (block 40100 40299 40099 (by norm_num) (by decide))))
      (glue
        (glue
          (block 40299 40489 40289 (by norm_num) (by decide))
          (block 40489 40688 40487 (by norm_num) (by decide)))
        (glue
          (block 40688 40840 40639 (by norm_num) (by decide))
          (block 40840 41031 40829 (by norm_num) (by decide)))))
    (glue
      (glue
        (glue
          (block 41031 41225 41023 (by norm_num) (by decide))
          (block 41225 41424 41221 (by norm_num) (by decide)))
        (glue
          (block 41424 41616 41413 (by norm_num) (by decide))
          (block 41616 41814 41611 (by norm_num) (by decide))))
      (glue
        (glue
          (block 41814 42017 41813 (by norm_num) (by decide))
          (block 42017 42221 42017 (by norm_num) (by decide)))
        (glue
          (block 42221 42426 42221 (by norm_num) (by decide))
          (block 42426 42614 42409 (by norm_num) (by decide))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma range42614 : Covers 42614 45826 :=
  (glue
    (glue
      (glue
        (glue
          (block 42614 42817 42611 (by norm_num) (by decide))
          (block 42817 43003 42797 (by norm_num) (by decide)))
        (glue
          (block 43003 43210 43003 (by norm_num) (by decide))
          (block 43210 43414 43207 (by norm_num) (by decide))))
      (glue
        (glue
          (block 43414 43619 43411 (by norm_num) (by decide))
          (block 43619 43821 43613 (by norm_num) (by decide)))
        (glue
          (block 43821 44010 43801 (by norm_num) (by decide))
          (block 44010 44206 43997 (by norm_num) (by decide)))))
    (glue
      (glue
        (glue
          (block 44206 44413 44203 (by norm_num) (by decide))
          (block 44413 44599 44389 (by norm_num) (by decide)))
        (glue
          (block 44599 44798 44587 (by norm_num) (by decide))
          (block 44798 45008 44797 (by norm_num) (by decide))))
      (glue
        (glue
          (block 45008 45219 45007 (by norm_num) (by decide))
          (block 45219 45409 45197 (by norm_num) (by decide)))
        (glue
          (block 45409 45616 45403 (by norm_num) (by decide))
          (block 45616 45826 45613 (by norm_num) (by decide))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma range45826 : Covers 45826 49240 :=
  (glue
    (glue
      (glue
        (glue
          (block 45826 46037 45823 (by norm_num) (by decide))
          (block 46037 46241 46027 (by norm_num) (by decide)))
        (glue
          (block 46241 46452 46237 (by norm_num) (by decide))
          (block 46452 46666 46451 (by norm_num) (by decide))))
      (glue
        (glue
          (block 46666 46879 46663 (by norm_num) (by decide))
          (block 46879 47093 46877 (by norm_num) (by decide)))
        (glue
          (block 47093 47310 47093 (by norm_num) (by decide))
          (block 47310 47526 47309 (by norm_num) (by decide)))))
    (glue
      (glue
        (glue
          (block 47526 47739 47521 (by norm_num) (by decide))
          (block 47739 47955 47737 (by norm_num) (by decide)))
        (glue
          (block 47955 48169 47951 (by norm_num) (by decide))
          (block 48169 48382 48163 (by norm_num) (by decide))))
      (glue
        (glue
          (block 48382 48590 48371 (by norm_num) (by decide))
          (block 48590 48809 48589 (by norm_num) (by decide)))
        (glue
          (block 48809 49029 48809 (by norm_num) (by decide))
          (block 49029 49240 49019 (by norm_num) (by decide))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma range49240 : Covers 49240 52686 :=
  (glue
    (glue
      (glue
        (glue
          (block 49240 49444 49223 (by norm_num) (by decide))
          (block 49444 49655 49433 (by norm_num) (by decide)))
        (glue
          (block 49655 49861 49639 (by norm_num) (by decide))
          (block 49861 50076 49853 (by norm_num) (by decide))))
      (glue
        (glue
          (block 50076 50292 50069 (by norm_num) (by decide))
          (block 50292 50515 50291 (by norm_num) (by decide)))
        (glue
          (block 50515 50737 50513 (by norm_num) (by decide))
          (block 50737 50948 50723 (by norm_num) (by decide)))))
    (glue
      (glue
        (glue
          (block 50948 51154 50929 (by norm_num) (by decide))
          (block 51154 51377 51151 (by norm_num) (by decide)))
        (glue
          (block 51377 51587 51361 (by norm_num) (by decide))
          (block 51587 51808 51581 (by norm_num) (by decide))))
      (glue
        (glue
          (block 51808 52030 51803 (by norm_num) (by decide))
          (block 52030 52255 52027 (by norm_num) (by decide)))
        (glue
          (block 52255 52481 52253 (by norm_num) (by decide))
          (block 52481 52686 52457 (by norm_num) (by decide))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma range52686 : Covers 52686 56277 :=
  (glue
    (glue
      (glue
        (glue
          (block 52686 52902 52673 (by norm_num) (by decide))
          (block 52902 53131 52901 (by norm_num) (by decide)))
        (glue
          (block 53131 53359 53129 (by norm_num) (by decide))
          (block 53359 53589 53359 (by norm_num) (by decide))))
      (glue
        (glue
          (block 53589 53800 53569 (by norm_num) (by decide))
          (block 53800 54022 53791 (by norm_num) (by decide)))
        (glue
          (block 54022 54245 54013 (by norm_num) (by decide))
          (block 54245 54449 54217 (by norm_num) (by decide)))))
    (glue
      (glue
        (glue
          (block 54449 54682 54449 (by norm_num) (by decide))
          (block 54682 54912 54679 (by norm_num) (by decide)))
        (glue
          (block 54912 55141 54907 (by norm_num) (by decide))
          (block 55141 55361 55127 (by norm_num) (by decide))))
      (glue
        (glue
          (block 55361 55586 55351 (by norm_num) (by decide))
          (block 55586 55814 55579 (by norm_num) (by decide)))
        (glue
          (block 55814 56049 55813 (by norm_num) (by decide))
          (block 56049 56277 56041 (by norm_num) (by decide))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma range56277 : Covers 56277 59973 :=
  (glue
    (glue
      (glue
        (glue
          (block 56277 56506 56269 (by norm_num) (by decide))
          (block 56506 56740 56503 (by norm_num) (by decide)))
        (glue
          (block 56740 56975 56737 (by norm_num) (by decide))
          (block 56975 57201 56963 (by norm_num) (by decide))))
      (glue
        (glue
          (block 57201 57432 57193 (by norm_num) (by decide))
          (block 57432 57666 57427 (by norm_num) (by decide)))
        (glue
          (block 57666 57893 57653 (by norm_num) (by decide))
          (block 57893 58121 57881 (by norm_num) (by decide)))))
    (glue
      (glue
        (glue
          (block 58121 58352 58111 (by norm_num) (by decide))
          (block 58352 58578 58337 (by norm_num) (by decide)))
        (glue
          (block 58578 58815 58573 (by norm_num) (by decide))
          (block 58815 59031 58789 (by norm_num) (by decide))))
      (glue
        (glue
          (block 59031 59271 59029 (by norm_num) (by decide))
          (block 59271 59506 59263 (by norm_num) (by decide)))
        (glue
          (block 59506 59740 59497 (by norm_num) (by decide))
          (block 59740 59973 59729 (by norm_num) (by decide))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma range59973 : Covers 59973 63811 :=
  (glue
    (glue
      (glue
        (glue
          (block 59973 60215 59971 (by norm_num) (by decide))
          (block 60215 60454 60209 (by norm_num) (by decide)))
        (glue
          (block 60454 60694 60449 (by norm_num) (by decide))
          (block 60694 60935 60689 (by norm_num) (by decide))))
      (glue
        (glue
          (block 60935 61169 60923 (by norm_num) (by decide))
          (block 61169 61416 61169 (by norm_num) (by decide)))
        (glue
          (block 61416 61656 61409 (by norm_num) (by decide))
          (block 61656 61899 61651 (by norm_num) (by decide)))))
    (glue
      (glue
        (glue
          (block 61899 62127 61879 (by norm_num) (by decide))
          (block 62127 62368 62119 (by norm_num) (by decide)))
        (glue
          (block 62368 62600 62351 (by norm_num) (by decide))
          (block 62600 62847 62597 (by norm_num) (by decide))))
      (glue
        (glue
          (block 62847 63077 62827 (by norm_num) (by decide))
          (block 63077 63324 63073 (by norm_num) (by decide)))
        (glue
          (block 63324 63568 63317 (by norm_num) (by decide))
          (block 63568 63811 63559 (by norm_num) (by decide))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma range63811 : Covers 63811 67748 :=
  (glue
    (glue
      (glue
        (glue
          (block 63811 64061 63809 (by norm_num) (by decide))
          (block 64061 64290 64037 (by norm_num) (by decide)))
        (glue
          (block 64290 64536 64283 (by norm_num) (by decide))
          (block 64536 64767 64513 (by norm_num) (by decide))))
      (glue
        (glue
          (block 64767 65017 64763 (by norm_num) (by decide))
          (block 65017 65265 65011 (by norm_num) (by decide)))
        (glue
          (block 65265 65512 65257 (by norm_num) (by decide))
          (block 65512 65752 65497 (by norm_num) (by decide)))))
    (glue
      (glue
        (glue
          (block 65752 65987 65731 (by norm_num) (by decide))
          (block 65987 66239 65983 (by norm_num) (by decide)))
        (glue
          (block 66239 66496 66239 (by norm_num) (by decide))
          (block 66496 66748 66491 (by norm_num) (by decide))))
      (glue
        (glue
          (block 66748 66997 66739 (by norm_num) (by decide))
          (block 66997 67235 66977 (by norm_num) (by decide)))
        (glue
          (block 67235 67490 67231 (by norm_num) (by decide))
          (block 67490 67748 67489 (by norm_num) (by decide))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma range67748 : Covers 67748 71836 :=
  (glue
    (glue
      (glue
        (glue
          (block 67748 68001 67741 (by norm_num) (by decide))
          (block 68001 68253 67993 (by norm_num) (by decide)))
        (glue
          (block 68253 68500 68239 (by norm_num) (by decide))
          (block 68500 68752 68491 (by norm_num) (by decide))))
      (glue
        (glue
          (block 68752 69011 68749 (by norm_num) (by decide))
          (block 69011 69273 69011 (by norm_num) (by decide)))
        (glue
          (block 69273 69526 69263 (by norm_num) (by decide))
          (block 69526 69762 69499 (by norm_num) (by decide)))))
    (glue
      (glue
        (glue
          (block 69762 70025 69761 (by norm_num) (by decide))
          (block 70025 70283 70019 (by norm_num) (by decide)))
        (glue
          (block 70283 70536 70271 (by norm_num) (by decide))
          (block 70536 70794 70529 (by norm_num) (by decide))))
      (glue
        (glue
          (block 70794 71059 70793 (by norm_num) (by decide))
          (block 71059 71325 71059 (by norm_num) (by decide)))
        (glue
          (block 71325 71584 71317 (by norm_num) (by decide))
          (block 71584 71836 71569 (by norm_num) (by decide))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma range71836 : Covers 71836 76018 :=
  (glue
    (glue
      (glue
        (glue
          (block 71836 72089 71821 (by norm_num) (by decide))
          (block 72089 72357 72089 (by norm_num) (by decide)))
        (glue
          (block 72357 72621 72353 (by norm_num) (by decide))
          (block 72621 72886 72617 (by norm_num) (by decide))))
      (glue
        (glue
          (block 72886 73152 72883 (by norm_num) (by decide))
          (block 73152 73411 73141 (by norm_num) (by decide)))
        (glue
          (block 73411 73657 73387 (by norm_num) (by decide))
          (block 73657 73922 73651 (by norm_num) (by decide)))))
    (glue
      (glue
        (glue
          (block 73922 74178 73907 (by norm_num) (by decide))
          (block 74178 74449 74177 (by norm_num) (by decide)))
        (glue
          (block 74449 74721 74449 (by norm_num) (by decide))
          (block 74721 74992 74719 (by norm_num) (by decide))))
      (glue
        (glue
          (block 74992 75232 74959 (by norm_num) (by decide))
          (block 75232 75501 75227 (by norm_num) (by decide)))
        (glue
          (block 75501 75753 75479 (by norm_num) (by decide))
          (block 75753 76018 75743 (by norm_num) (by decide))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma range76018 : Covers 76018 80360 :=
  (glue
    (glue
      (glue
        (glue
          (block 76018 76278 76003 (by norm_num) (by decide))
          (block 76278 76537 76261 (by norm_num) (by decide)))
        (glue
          (block 76537 76813 76537 (by norm_num) (by decide))
          (block 76813 77078 76801 (by norm_num) (by decide))))
      (glue
        (glue
          (block 77078 77346 77069 (by norm_num) (by decide))
          (block 77346 77617 77339 (by norm_num) (by decide)))
        (glue
          (block 77617 77895 77617 (by norm_num) (by decide))
          (block 77895 78172 77893 (by norm_num) (by decide)))))
    (glue
      (glue
        (glue
          (block 78172 78446 78167 (by norm_num) (by decide))
          (block 78446 78719 78439 (by norm_num) (by decide)))
        (glue
          (block 78719 78993 78713 (by norm_num) (by decide))
          (block 78993 79270 78989 (by norm_num) (by decide))))
      (glue
        (glue
          (block 79270 79540 79259 (by norm_num) (by decide))
          (block 79540 79819 79537 (by norm_num) (by decide)))
        (glue
          (block 79819 80099 79817 (by norm_num) (by decide))
          (block 80099 80360 80077 (by norm_num) (by decide))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma range80360 : Covers 80360 84823 :=
  (glue
    (glue
      (glue
        (glue
          (block 80360 80630 80347 (by norm_num) (by decide))
          (block 80630 80912 80629 (by norm_num) (by decide)))
        (glue
          (block 80912 81195 80911 (by norm_num) (by decide))
          (block 81195 81465 81181 (by norm_num) (by decide))))
      (glue
        (glue
          (block 81465 81748 81463 (by norm_num) (by decide))
          (block 81748 82022 81737 (by norm_num) (by decide)))
        (glue
          (block 82022 82307 82021 (by norm_num) (by decide))
          (block 82307 82593 82307 (by norm_num) (by decide)))))
    (glue
      (glue
        (glue
          (block 82593 82878 82591 (by norm_num) (by decide))
          (block 82878 83134 82847 (by norm_num) (by decide)))
        (glue
          (block 83134 83405 83117 (by norm_num) (by decide))
          (block 83405 83689 83401 (by norm_num) (by decide))))
      (glue
        (glue
          (block 83689 83978 83689 (by norm_num) (by decide))
          (block 83978 84258 83969 (by norm_num) (by decide)))
        (glue
          (block 84258 84537 84247 (by norm_num) (by decide))
          (block 84537 84823 84533 (by norm_num) (by decide))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma range84823 : Covers 84823 89411 :=
  (glue
    (glue
      (glue
        (glue
          (block 84823 85102 84811 (by norm_num) (by decide))
          (block 85102 85384 85093 (by norm_num) (by decide)))
        (glue
          (block 85384 85673 85381 (by norm_num) (by decide))
          (block 85673 85961 85669 (by norm_num) (by decide))))
      (glue
        (glue
          (block 85961 86226 85933 (by norm_num) (by decide))
          (block 86226 86502 86209 (by norm_num) (by decide)))
        (glue
          (block 86502 86795 86501 (by norm_num) (by decide))
          (block 86795 87077 86783 (by norm_num) (by decide)))))
    (glue
      (glue
        (glue
          (block 87077 87366 87071 (by norm_num) (by decide))
          (block 87366 87654 87359 (by norm_num) (by decide)))
        (glue
          (block 87654 87945 87649 (by norm_num) (by decide))
          (block 87945 88239 87943 (by norm_num) (by decide))))
      (glue
        (glue
          (block 88239 88534 88237 (by norm_num) (by decide))
          (block 88534 88820 88523 (by norm_num) (by decide)))
        (glue
          (block 88820 89117 88819 (by norm_num) (by decide))
          (block 89117 89411 89113 (by norm_num) (by decide))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma range89411 : Covers 89411 94133 :=
  (glue
    (glue
      (glue
        (glue
          (block 89411 89698 89399 (by norm_num) (by decide))
          (block 89698 89988 89689 (by norm_num) (by decide)))
        (glue
          (block 89988 90282 89983 (by norm_num) (by decide))
          (block 90282 90581 90281 (by norm_num) (by decide))))
      (glue
        (glue
          (block 90581 90847 90547 (by norm_num) (by decide))
          (block 90847 91148 90847 (by norm_num) (by decide)))
        (glue
          (block 91148 91442 91141 (by norm_num) (by decide))
          (block 91442 91735 91433 (by norm_num) (by decide)))))
    (glue
      (glue
        (glue
          (block 91735 92035 91733 (by norm_num) (by decide))
          (block 92035 92336 92033 (by norm_num) (by decide)))
        (glue
          (block 92336 92636 92333 (by norm_num) (by decide))
          (block 92636 92931 92627 (by norm_num) (by decide))))
      (glue
        (glue
          (block 92931 93231 92927 (by norm_num) (by decide))
          (block 93231 93534 93229 (by norm_num) (by decide)))
        (glue
          (block 93534 93834 93529 (by norm_num) (by decide))
          (block 93834 94133 93827 (by norm_num) (by decide))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma range94133 : Covers 94133 98955 :=
  (glue
    (glue
      (glue
        (glue
          (block 94133 94427 94121 (by norm_num) (by decide))
          (block 94427 94734 94427 (by norm_num) (by decide)))
        (glue
          (block 94734 95034 94727 (by norm_num) (by decide))
          (block 95034 95335 95027 (by norm_num) (by decide))))
      (glue
        (glue
          (block 95335 95635 95327 (by norm_num) (by decide))
          (block 95635 95942 95633 (by norm_num) (by decide)))
        (glue
          (block 95942 96238 95929 (by norm_num) (by decide))
          (block 96238 96543 96233 (by norm_num) (by decide)))))
    (glue
      (glue
        (glue
          (block 96543 96837 96527 (by norm_num) (by decide))
          (block 96837 97138 96827 (by norm_num) (by decide)))
        (glue
          (block 97138 97438 97127 (by norm_num) (by decide))
          (block 97438 97741 97429 (by norm_num) (by decide))))
      (glue
        (glue
          (block 97741 98041 97729 (by norm_num) (by decide))
          (block 98041 98354 98041 (by norm_num) (by decide)))
        (glue
          (block 98354 98660 98347 (by norm_num) (by decide))
          (block 98660 98955 98641 (by norm_num) (by decide))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma range98955 : Covers 98955 100001 :=
  (glue
    (glue
      (block 98955 99267 98953 (by norm_num) (by decide))
      (block 99267 99574 99259 (by norm_num) (by decide)))
    (glue
      (block 99574 99886 99571 (by norm_num) (by decide))
      (block 99886 100001 99881 (by norm_num) (by decide))))

lemma assembled : Covers 5001 100001 :=
  (glue
    (glue
      (glue
        (glue
          (glue
            range5001
            range6088)
          (glue
            range7277
            range8619))
        (glue
          (glue
            range10072
            range11658)
          (glue
            range13344
            range15139)))
      (glue
        (glue
          (glue
            range17073
            range19056)
          (glue
            range21234
            range23463))
        (glue
          (glue
            range25839
            range28290)
          (glue
            range30938
            range33686))))
    (glue
      (glue
        (glue
          (glue
            range36533
            range39511)
          (glue
            range42614
            range45826))
        (glue
          (glue
            range49240
            range52686)
          (glue
            range56277
            range59973)))
      (glue
        (glue
          (glue
            range63811
            range67748)
          (glue
            range71836
            range76018))
        (glue
          (glue
            range80360
            range84823)
          (glue
            range89411
            (glue
              range94133
              range98955))))))

end A189024Cover

theorem OMA.solution : OMA.R_oeis_a189024_R1_H2_R1.H1 := by
  intro n hl hu
  exact A189024Cover.assembled n hl (Nat.lt_succ_of_le hu)
