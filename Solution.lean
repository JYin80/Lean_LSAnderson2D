module

public import Anderson2D.Statement.Main

public section

/-!
# Proofs of the statements of `Challenge.lean`

Each theorem below has the same name and the same statement as its counterpart in
`Challenge.lean`, and is proved by the theorem of the library `Anderson2D` named in its proof. The
definitions that occur in the statements are those of `Anderson2D/MainDefs.lean`.
-/

section
namespace Anderson2D

/-- Theorem 1: the localization scale throughout the bulk (`BulkTheorem`). -/
theorem thm1 : BulkTheorem :=
  bulkTheorem_holds

/-- §2, fixed closed intervals, which may cross zero (`FixedIntervalTarget`). -/
theorem cor_fixed_interval : FixedIntervalTarget :=
  fixedInterval_holds

/-- §2, (2.8): the regular scale at nonzero energies (`RegularScaleTarget`). -/
theorem cor_regular_scale : RegularScaleTarget :=
  regularScale_holds

end Anderson2D
end
