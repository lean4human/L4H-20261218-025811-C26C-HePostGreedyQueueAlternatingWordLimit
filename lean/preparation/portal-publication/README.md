# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The He–Post conjecture for the alternating two-bit queue

## Original statement

    Start with an empty queue and read a binary input word from left to right. For each input bit, remove the head of the queue if the queue is nonempty and its head equals the bit. Otherwise append the bit to the tail. Let $q_n(w)$ be the probability that the final queue is $w$ when the input is uniform over the $2^n$ binary words of length $n$.
    
    Prove He and Post's conjecture that the limit exists and satisfies
    
    $$
    c(01)=\lim_{t\to\infty}\frac{q_{2t+2}(01)}{q_{2t}(\epsilon)}
    =\frac{\pi^2}{6}-1,
    $$
    
    where $\epsilon$ is the empty word.

## Source or original work

    Xiaoyu He and Logan Post, Asymptotically half of binary words are shuffle squares, arXiv:2512.12077v1, Section 5, page 21, Conjecture 5.5. The queue rule is Equation (2.1) in Section 2.1.

## Definitions and assumptions

    The $n$ input bits are independent and fair. The index $t$ ranges over the nonnegative integers. The shift in the numerator is $|01|=2$. The denominator is positive for each $t$ because $q_{2t}(\epsilon)=2^{-2t}\binom{2t}{t}$.
