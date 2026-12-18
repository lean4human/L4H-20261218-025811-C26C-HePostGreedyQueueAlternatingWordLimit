import Mathlib

open scoped Topology

private def hePostGreedyQueueStep (queue : List Bool) (bit : Bool) : List Bool :=
  match queue with
  | [] => [bit]
  | head :: rest => if head = bit then rest else queue ++ [bit]

private noncomputable def hePostGreedyQueueProbability (n : ℕ) (word : List Bool) : ℝ :=
  (Nat.card {input : Fin n → Bool //
    (List.ofFn input).foldl hePostGreedyQueueStep [] = word} : ℝ) / (2 : ℝ) ^ n

def wishpool_target_prop : Prop :=
  Filter.Tendsto
    (fun t : ℕ => hePostGreedyQueueProbability (2 * t + 2) [false, true] /
      hePostGreedyQueueProbability (2 * t) [])
    Filter.atTop
    (𝓝 (Real.pi ^ (2 : ℕ) / 6 - 1))
