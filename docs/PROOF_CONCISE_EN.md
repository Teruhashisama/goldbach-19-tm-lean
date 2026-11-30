# Why `goldbach_19_k14_boot` halts exactly when Goldbach's conjecture fails

In the [19-state machine](../machine.txt), `pairCfg(p, q)` consists of two blocks of $p+1$ and $q+1$ ones separated by a zero, with zeros elsewhere. The head reads the first one in state 14. From the blank tape, 50 steps reach `pairCfg(2, 2)`, the first candidate for $n=4$. [Bootstrap proof](../lean4/Goldbach19/Outer.lean)

**Primality test.** On a block of $x+1$ ones bounded by zeros, $x=1$ takes two steps to the halting instruction (state 2 reading 0). For $x\ge2$, the machine tries divisors $d$ starting at 2. For each $d<x$, it starts a counter $c=1$ with $t=x-d-1$ ones left to process. Each sweep consumes one of these ones and advances $c$ cyclically through $1,\ldots,d$. Thus $c+t\equiv x\pmod d$ throughout. At $t=0$, $c=d$ holds exactly when $d\mid x$. In that case the machine restores the block and exits in state 15 on its right delimiter. Otherwise it tries $d+1$. Reaching $d=x$ means that no proper divisor was found. The machine then exits in state 14 just beyond the right delimiter. Both exits preserve the tape outside the delimiters. [Kernel proof](../lean4/Goldbach19/Kernel.lean)

**Pair search.** The machine first tests $p$. A prime exit puts the head at the start of the $q$ block, ready for the same test. The following moves start and end in the indicated pair configurations, except in the halting case. [Controller proof](../lean4/Goldbach19/Outer.lean)

| Test result | Next move from $(p,q)$ |
| --- | --- |
| $p=1$ | Halt in two steps. |
| $p$ composite, or $p$ prime and $q$ composite | Move one unit from the left block to the right and restart at $(p-1,q+1)$. |
| Both prime | Merge the blocks and start the next search at $(p+q,2)$. |

**Equivalence.** For each even $n\ge4$, the search starts at $(n-2,2)$. Each failed test preserves the sum $n$ and decreases $p$ by one, so the search finds a prime pair if one exists. Success starts the search for $n+2$ at $(n,2)$. If no prime pair exists, the search reaches $(1,n-1)$ and halts. Thus a least counterexample causes the machine to halt. If Goldbach's conjecture holds, every stage advances in finitely many positive steps, giving arbitrarily long runs of the deterministic machine. It therefore never halts. [Equivalence proof](../lean4/Goldbach19/Main.lean)
