import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R2_H1_R1_H2_R1

-- Step Erdos1052.erdos_1052.R5.H2.R2.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R5.H2.R2.H1.R1.H2.R1
-- Credit: @gityosnax
-- Proof by Astra (gpt-6-astra); coordination and checking by Claude Sonnet 5.5.

namespace EzwProof

lemma sum_valuation {p q e : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq2 : q ≠ 2) (he : 0 < e) (h : q ∣ 1 + p ^ e) :
    padicValNat q (p ^ (2 * e) - 1) = padicValNat q (1 + p ^ e) := by
  let : Fact q.Prime := ⟨hq⟩
  have hpe : 1 < p ^ e := Nat.one_lt_pow (by omega) hp.one_lt
  have hn2 : ¬q ∣ 2 := by
    intro hd
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with hq1 | hq2'
    · exact hq.ne_one hq1
    · exact hq2 hq2'
  have hn : ¬q ∣ p ^ e - 1 := by
    intro hd
    have hd2 := Nat.dvd_sub h hd
    have hid : 1 + p ^ e - (p ^ e - 1) = 2 := by omega
    exact hn2 (hid ▸ hd2)
  have hid : p ^ (2 * e) - 1 = (1 + p ^ e) * (p ^ e - 1) := by
    rw [mul_comm 2 e, pow_mul]
    simpa [Nat.add_comm] using Nat.pow_two_sub_pow_two (p ^ e) 1
  rw [hid, padicValNat.mul (by omega) (by omega),
    padicValNat.eq_zero_of_not_dvd hn, add_zero]

end EzwProof

namespace EzwProof

theorem lte_target : ∀ p q e : ℕ, p.Prime → q.Prime → q ≠ 2 → 0 < e → q ∣ 1 + p ^ e →
    (1 + p ^ e).factorization q =
      (p ^ (q - 1) - 1).factorization q + e.factorization q := by
  intro p q e hp hq hq2 he h
  let : Fact q.Prime := ⟨hq⟩
  have hodd : Odd q := hq.odd_of_ne_two hq2
  have hqp : ¬q ∣ p := by
    intro hd
    have hpow : q ∣ p ^ e := dvd_pow hd (by omega)
    have h1 : q ∣ 1 := (Nat.dvd_add_iff_left hpow).mpr h
    exact hq.not_dvd_one h1
  have hn2 : ¬q ∣ 2 := by
    intro hd
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with hq1 | hq2'
    · exact hq.ne_one hq1
    · exact hq2 hq2'
  have hqm : q - 1 ≠ 0 := by have := hq.two_le; omega
  have h2e : 2 * e ≠ 0 := by omega
  have hfermat : q ∣ p ^ (q - 1) - 1 := by
    apply Nat.dvd_of_mod_eq_zero
    exact Nat.pow_card_sub_one_sub_one_mod_card hq
      (hq.coprime_iff_not_dvd.mpr hqp).symm
  have hprod : p ^ (2 * e) - 1 = (1 + p ^ e) * (p ^ e - 1) := by
    rw [mul_comm 2 e, pow_mul]
    simpa [Nat.add_comm] using Nat.pow_two_sub_pow_two (p ^ e) 1
  have hd : q ∣ p ^ (2 * e) - 1 := by
    rw [hprod]
    exact dvd_mul_of_dvd_left h _
  have hfirst := padicValNat.pow_sub_pow hodd
    (Nat.one_lt_pow hqm hp.one_lt) hfermat
    (fun hd => hqp (hq.dvd_of_dvd_pow hd)) h2e
  have hsecond := padicValNat.pow_sub_pow hodd
    (Nat.one_lt_pow h2e hp.one_lt) hd
    (fun hd => hqp (hq.dvd_of_dvd_pow hd)) hqm
  have hqmval : padicValNat q (q - 1) = 0 :=
    padicValNat.eq_zero_of_not_dvd
      (Nat.not_dvd_of_pos_of_lt (by omega) (by have := hq.two_le; omega))
  have h2eval : padicValNat q (2 * e) = padicValNat q e := by
    rw [padicValNat.mul (by omega) (by omega),
      padicValNat.eq_zero_of_not_dvd hn2, zero_add]
  simp only [one_pow, ← pow_mul] at hfirst hsecond
  rw [Nat.mul_comm (q - 1) (2 * e)] at hfirst
  rw [hqmval, add_zero, EzwProof.sum_valuation hp hq hq2 he h] at hsecond
  rw [h2eval] at hfirst
  simp only [Nat.factorization_def _ hq]
  exact hsecond.symm.trans hfirst

end EzwProof

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R5_H2_R2_H1_R1_H2_R1.H1 := EzwProof.lte_target
