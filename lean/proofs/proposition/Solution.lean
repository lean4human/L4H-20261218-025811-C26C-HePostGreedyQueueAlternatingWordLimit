-- trureturing-ref: f756fd7a6fd9869b09ad875b9114a42b6a8d663d
import Target
import D5.S3.Combinatorics.Probability.HePostExcursionStages
import Mathlib.Data.Vector.Basic
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

open scoped Topology
open D5.S3.Combinatorics.Probability.HePostGreedyQueue
  (Ending q run step tendsto_twoRuns twoRuns)

theorem wishpool_solution : wishpool_target_prop := by
  let publicationStep (queue : List Bool) (bit : Bool) : List Bool :=
    match queue with
    | [] => [bit]
    | head :: rest => if head = bit then rest else queue ++ [bit]
  let probability (n : ℕ) (word : List Bool) : ℝ :=
    (Nat.card {input : Fin n → Bool //
      (List.ofFn input).foldl publicationStep [] = word} : ℝ) / (2 : ℝ) ^ n
  change Filter.Tendsto
    (fun t : ℕ => probability (2 * t + 2) [false, true] / probability (2 * t) [])
    Filter.atTop (𝓝 (Real.pi ^ (2 : ℕ) / 6 - 1))

  have step_eq : publicationStep = step := by
    funext queue bit
    cases queue with
    | nil => rfl
    | cons head rest => cases head <;> cases bit <;> rfl
  have probability_eq (n : ℕ) (word : List Bool) : probability n word = q n word := by
    let endingEquiv :
        {input : Fin n → Bool // (List.ofFn input).foldl publicationStep [] = word} ≃
          Ending n word :=
      (Equiv.vectorEquivFin Bool n).symm.subtypeEquiv (fun input => by
        change ((List.ofFn input).foldl publicationStep [] = word) ↔
          run [] (List.Vector.toList (List.Vector.ofFn input)) = word
        rw [List.Vector.toList_ofFn, run, step_eq])
    simp only [probability, q, Nat.card_congr endingEquiv]

  have series_eq :
      (∑' h : ℕ, (h : ℝ) ^ (1 - 1 : ℕ) * ((h : ℝ) + 1) ^ (1 : ℕ) /
        (((h : ℝ) + 1) ^ (1 : ℕ) * ((h : ℝ) + 2) ^ (1 + 1 : ℕ))) =
      Real.pi ^ (2 : ℕ) / 6 - 1 := by
    let f (n : ℕ) : ℝ := 1 / (n : ℝ) ^ (2 : ℕ)
    have basel : HasSum f (Real.pi ^ (2 : ℕ) / 6) := hasSum_zeta_two
    have first_terms : (∑ n ∈ Finset.range 2, f n) = 1 := by
      norm_num [Finset.sum_range_succ, f]
    have hsplit := basel.summable.sum_add_tsum_nat_add 2
    rw [first_terms, basel.tsum_eq] at hsplit
    calc
      _ = ∑' h : ℕ, f (h + 2) := by
        apply tsum_congr
        intro h
        have hcast : ((h + 2 : ℕ) : ℝ) = (h : ℝ) + 2 := by
          norm_num [Nat.cast_add]
        have hne : (h : ℝ) + 1 ≠ 0 := by positivity
        simpa only [f, hcast, Nat.sub_self, pow_zero, pow_one, one_mul, mul_one] using
          mul_div_mul_left (1 : ℝ) (((h : ℝ) + 2) ^ (2 : ℕ)) hne
      _ = Real.pi ^ (2 : ℕ) / 6 - 1 := eq_sub_iff_add_eq'.2 hsplit

  simp only [probability_eq]
  change Filter.Tendsto
    (fun t : ℕ => q (2 * t + 1 + 1) (twoRuns false 1 1) / q (2 * t) [])
    Filter.atTop (𝓝 (Real.pi ^ (2 : ℕ) / 6 - 1))
  rw [← series_eq]
  exact tendsto_twoRuns false 1 1 (by decide)
