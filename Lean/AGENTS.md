# Reviewing Lean proofs of Harder’s congruence

Start with the [repair history and open proof obligations](README.md) and refresh `python Lean/queue.py status` from the repository root. Follow the [queue instructions](QUEUE.txt) for ownership, file scope, repairs and merging. `DONE` records a merged task with its entry files and prerequisites in place. Review the mathematical hypotheses separately.

## Check the mathematical statement

1. Read the relevant statement and proof in the [manuscript](harder-proof.txt) and the declarations that call it. Preserve the original conclusion. Match the order of quantifiers, coefficient rings, actions, twists, levels and local conditions. Identify the same objects on both sides of each comparison.
2. State each condition on its data. For instance, define oddness by `Odd D.twistedExponent` and prove it from the weights. Do not replace a mathematical condition with a free field such as `twistedOdd : Prop`, an unconstrained flag or a premise equivalent to the goal. A proof field such as `hp : p.Prime` and a structure defining a predicate in `Prop` are legitimate.
3. Trace each claimed dependency to the step that uses it. If deleting an import, a field or a discarded `have _ := …` leaves the same proof, identify what the argument actually needs. Derive the requested conclusion from those inputs and pass the result to its caller.
4. Check that the hypotheses allow the intended cases. When repairing a sign, range or instance constraint, include a Lean construction or a regression lemma that would fail with the old condition. Check both branches when the argument splits.

## Apply the relevant regression checks

- **Quantifiers and witnesses.** Choose one form and one prime ideal before `∀ ℓ : ℕ, ℓ.Prime → …`. Restore $p$ and extract the trace with the same witnesses. Keep “all sufficiently deep twists” and the full range of auxiliary primes.
- **Integral structures.** Apply finite generation and saturation inside the lattice. Keep integral cohomology over the valuation ring. Verify the finite local condition at $p$ separately from lifting through a coefficient sequence.
- **Local and global maps.** Identify the ring and ideal before applying Nakayama. In an exact sequence, write down the kernel, image and vanishing term before concluding injectivity or surjectivity.
- **Signs and ranks.** Track the total exponent of the twisted character. For W24, $H^0=H^2=0$ gives $\chi=-\dim H^1$. Check both weights. The odd exponent $a_i$ gives rank one and the even boundary exponent $a_i-w$ gives rank zero. The [paired example](Harder/Eisenstein/Vertical.lean) constructs both cases together.

## Verify the proposed commit

- Use the pinned toolchain and manifest. Build each changed module and its existing direct consumers, including imports outside the task graph. Run the full build for shared interfaces and final integration. Run `lake env lean Harder.lean` as well when checking the W33 entry point, since the library glob covers submodules.
- Inspect the full signatures and structure fields of the main results and the lemmas connecting them. Run `#print axioms` on those declarations. The expected dependencies are a subset of `propext`, `Classical.choice` and `Quot.sound`. Check ordinary hypotheses and typeclass instances separately.
- Check the changed sources for `sorry`, `admit`, new axioms, unexplained opaque declarations and unsafe shortcuts. Inspect any bare `Prop` fields. Zero matches cannot establish that the proof applies to the intended objects.

For example, build the W24 modules together from `Lean/`.

```sh
lake build Harder.Eisenstein.Vertical Harder.Eisenstein.Zeta
```

Use a temporary Lean file or `lake env lean --stdin` to inspect the interface.

```lean
import Harder.Eisenstein.Zeta
open Harder.Eisenstein.Vertical

#print GlobalEulerRankData
#check @vertical_boundary_vanishing
#print axioms vertical_boundary_vanishing
#print axioms Harder.Eisenstein.Zeta.zeta_comparison_summary
```

## Report the proof status

In the PR, name the paper item, the declarations proved, the affected callers, the checks actually run and any remaining inputs. For a repair, link the original finding and explain why the previous argument failed. Check review threads against the tested head, including findings posted after an earlier merge. If the head changes, repeat the relevant checks.

For each external input, distinguish **source located**, **statement matched**, **local proof conditional on the input** and **dependency integrated and checked**. Give the pinned source and declaration, the required hypotheses and the conversion to the local types. An unresolved premise keeps every result that relies on it conditional. For the final theorem, account for all four branches and discharge the extra premises beyond the [two upstream results](../README.md#upstream-results).

Leave the next task a concrete starting point in the PR or the module documentation. Name the declaration to call, the data it needs and the first implication still to prove. Keep changes on `lean/ID` within the assigned Lean files. Record any out-of-scope correction under the task that owns it.
