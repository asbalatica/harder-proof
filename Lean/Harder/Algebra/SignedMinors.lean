import Harder.Algebra.SignedMinors.Basic
import Harder.Algebra.SignedMinors.GradedKernel
import Harder.Algebra.SignedMinors.GroupRingOrder
import Harder.Algebra.SignedMinors.OrderElimination
import Harder.Algebra.SignedMinors.Augmentation

/-! # W02: signed maximal minors, graded kernel, and group-ring augmentation

This entry point collects the six parts of Lemma 2.4 of the Harder project:

1. `Harder.signedMinor`, `Harder.signedMinorVec`: the signed maximal minors of an
   `h × (h+1)` matrix, `Harder.signedMinor_mulVec_eq_zero`, and the empty-row case
   `Harder.signedMinorVec_zero_rows`.
2. `Harder.generic_signedMinor_ne_zero` and
   `Harder.generic_signedMinors_isUnit_of_dvd` for the generic polynomial matrix.
3. `Harder.field_ker_eq_span_signedMinor` and
   `Harder.integral_ker_eq_span_signedMinor`, valid with extra variables.
4. `Harder.initialMatrix_graded_ker` after extending the independent linear terms
   and fixing the leading form of the uniformizer.
5. `Harder.groupRing_relation_mem_groupIdeal_pow` and `Harder.orderElimination`:
   the order bound for group-ring relations and order-by-order subtraction of the
   signed-minor column.
6. `Harder.augment_valuation_compare`: comparison of augmentation valuations at a
   coordinate of minimal valuation, recovering the integral leading term.
-/
