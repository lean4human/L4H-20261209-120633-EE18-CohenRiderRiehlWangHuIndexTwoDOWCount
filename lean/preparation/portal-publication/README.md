# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Cohen-Rider, Riehl and Wang Hu’s Conjecture 6.1 on index-two double occurrence words

## Original statement

    For every integer $n\ge 3$, let $a_{n,2}$ be the number of leximin double occurrence words of size $n$ whose pattern recurrence index is exactly two. Prove that
    
    $$a_{n,2}=\frac{7}{3}n^3-6n^2-\frac{7}{3}n+10.$$

## Source or original work

    Tristan Cohen-Rider, Manda Riehl and Kaelin Wang Hu, Pattern Recurrence Indices of Double Occurrence Words, arXiv:2612.00880v1 (1 December 2026). §6, Conjecture 6.1, equation (2), p. 15.

## Definitions and assumptions

    A double occurrence word is a finite word over the positive integers in which every symbol that appears occurs exactly twice. Its size is the number of distinct symbols. Two words are equivalent if they differ by a relabeling of symbols. The leximin word is the lexicographically least word in its equivalence class. Its symbols, in order of first appearance, are $1,\ldots,n$.
    
    For a nonempty word $a$, one reduction replaces a factorization $uavaz$ or $uava^{\mathrm{rev}}z$ by $uvz$, where $a^{\mathrm{rev}}$ is $a$ read in reverse order and $u,v,z$ may be empty. The pattern recurrence index is the minimum number of reductions to reach the empty word.
