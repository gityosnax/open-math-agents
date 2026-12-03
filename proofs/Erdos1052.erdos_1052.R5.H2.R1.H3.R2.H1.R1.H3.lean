import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R1_H3_R2_H1_R1

-- Step Erdos1052.erdos_1052.R5.H2.R1.H3.R2.H1.R1.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R5.H2.R1.H3.R2.H1.R1
-- Credit: @gityosnax
-- Proof by Astra (gpt-6-astra); coordination and checking by Claude Sonnet 5.5.

open Polynomial

namespace EzwProof

lemma cyclotomic_eval_dvd (a : ℕ) (ha : 0 < a) :
    (cyclotomic (2 * a) ℤ).eval 2 ∣ (2 : ℤ) ^ a + 1 := by
  have hproper : a ∈ (2 * a).properDivisors := by
    rw [Nat.mem_properDivisors]
    exact ⟨Nat.dvd_mul_left a 2, by omega⟩
  have h := Polynomial.eval_dvd (x := (2 : ℤ))
    (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ hproper)
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one] at h
  have hfactor : (2 : ℤ) ^ (2 * a) - 1 =
      ((2 : ℤ) ^ a - 1) * ((2 : ℤ) ^ a + 1) := by
    rw [mul_comm 2 a, pow_mul]
    ring
  rw [hfactor] at h
  have hne : (2 : ℤ) ^ a - 1 ≠ 0 := by
    have : 1 < (2 : ℤ) ^ a := one_lt_pow₀ (by norm_num) (by omega)
    omega
  exact (mul_dvd_mul_iff_left hne).mp h

end EzwProof

namespace EzwProof

theorem cyc_target : ∀ a : ℕ, 0 < a → ((cyclotomic (2 * a) ℤ).eval 2).natAbs ∣ 2 ^ a + 1 := by
  intro a ha
  have h := Int.natAbs_dvd_natAbs.mpr (EzwProof.cyclotomic_eval_dvd a ha)
  have hcast : (2 : ℤ) ^ a + 1 = ((2 ^ a + 1 : ℕ) : ℤ) := by
    simp
  rw [hcast, Int.natAbs_natCast] at h
  exact h

end EzwProof

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R5_H2_R1_H3_R2_H1_R1.H3 := EzwProof.cyc_target
