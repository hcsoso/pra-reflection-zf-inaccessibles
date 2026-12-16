import TimeTravelZF.SelectionDirections

/-! The two implications are tested at a single fresh object.
Closing the resulting proof supplies the numerical Separation program
for every parameter count and every scoped matrix. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Source.Family
open Arithmetic Arithmetic.Program Coding Stopping Lowering ZF

def comparison (A : Formula) :=
  (belongsAt 0 1).iff ((belongsAt 0 2).conj (Selection.atArg A 0 3))

def comparisonP : Term comparison := lhs.iff rhs

def challenge (A : Formula) : Ctx :=
  [(comparison A).neg.ex,Selection.law A 0 1 2]

theorem shift (A : Formula) :
    (comparison A).neg.ex.lift =
      ((belongsAt 0 2).iff ((belongsAt 0 3).conj (Selection.atArg A 0 4))).neg.ex := by
  have e : (Selection.atArg A 0 3).rename (up Nat.succ) = Selection.atArg A 0 4 :=
    Selection.move (i := 0) (up Nat.succ) (fun _ => rfl)
  simp only [comparison, F.lift, F.iff, F.imp, F.rename, Agreement.renameBelongs, e,
    up_zero, up_succ]

theorem shiftChallenge (A : Formula) : (challenge A).map F.lift =
    [((belongsAt 0 2).iff ((belongsAt 0 3).conj (Selection.atArg A 0 4))).neg.ex,
     Selection.law A 1 2 3] := by
  rw [challenge, List.map_cons, List.map_cons, List.map_nil, shift, Selection.liftLaw]

def challengeCode : ContextP challenge :=
  pushP comparisonP.neg.ex (pushP (lawP 0 1 2) nil)

def challengeLift : ContextP (fun A => (challenge A).map F.lift) :=
  (pushP ((atom (belongsAt 0 2)).iff (testP 3 0 4)).neg.ex
    (pushP (lawP 1 2 3) nil)).castTo (fun A => (shiftChallenge A).symm)

def testBoth : Plan 1 2 challenge := by
  refine witness comparisonP.neg (fun _ => List.mem_cons_self ..) challengeLift ?_
  refine Family.split (lhs.imp rhs) (rhs.imp lhs) (fun _ => List.mem_cons_self ..) ?_ ?_
  · refine flip (lhs.conj rhs.neg) (fun _ => List.mem_cons_self ..) ?_
    refine unpack lhs rhs.neg (fun _ => List.mem_cons_self ..) ?_
    refine keep forwardCode ?_ forward
    intro A Z h
    simp only [forwardCtx, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> simp [shiftChallenge]
  · refine flip (rhs.conj lhs.neg) (fun _ => List.mem_cons_self ..) ?_
    refine unpack rhs lhs.neg (fun _ => List.mem_cons_self ..) ?_
    refine keep reverseCode ?_ backward
    intro A Z h
    simp only [reverseCtx, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> simp [shiftChallenge]

def premises (A : Formula) : Ctx := [Selection.law A 0 1 2,(Selection.body A).neg]

def comparePlan : Plan 1 2 premises := by
  refine flip comparisonP.neg.ex (fun _ => List.mem_cons_of_mem _ (List.mem_cons_self ..)) ?_
  refine keep challengeCode ?_ testBoth
  intro A Z h
  simp only [challenge, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> simp [premises]

def comparisonOut : Out 1 2 premises :=
  comparePlan (pushP (lawP 0 1 2) (pushP comparisonP.all.neg nil))

theorem compare_ok : Schema.CompareOK comparisonOut.p := comparisonOut.ok

def separationBase := Schema.selectionWith comparisonOut.p

theorem separation_base_ok : Schema.AtBase 1 separationTemplate separationBase :=
  Schema.selection_ok compare_ok

def separationProof := Schema.family separationCode separationBase

theorem separation_ok : SchemaOK .separation separationProof :=
  Schema.sep_ok separation_base_ok

theorem replacement_prefix {r : Program 2} (hr : Schema.AtBase 2 replacementTemplate r)
    {p : Nat} (ok : Program.refuteZF.eval (Fin.cases p Fin.elim0) = 1) (i : Nat) :
    let c := Schema.compiled separationBase r
    let n := (budgetWith c).eval (Fin.cases p Fin.elim0)
    boardMoves.legal.eval (two n ((history .nodeCode (strategyWith c)).eval (three i n p))) = 1 :=
  Schema.base_prefix separation_base_ok hr ok i

end TimeTravelZF.Aux.Replay.Numeric.Source.Family
