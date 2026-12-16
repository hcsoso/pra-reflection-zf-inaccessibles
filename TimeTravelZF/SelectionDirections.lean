import TimeTravelZF.FamilyMembership

/-! The forward direction reads the raw law at the representative
provided by membership. The reverse direction transports the test
back to such a representative before applying the reverse raw law. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Source.Family
open ZF

def testP (j i r : Nat) := (atom (belongsAt i j)).conj (arg i r)
def lhs := atom (belongsAt 0 1)
def rhs := testP 2 0 3

def forwardCtx (A : Formula) : Ctx :=
  [belongsAt 0 1, ((belongsAt 0 2).conj (Selection.atArg A 0 3)).neg, Selection.law A 1 2 3]

def reverseCtx (A : Formula) : Ctx :=
  [(belongsAt 0 2).conj (Selection.atArg A 0 3), (belongsAt 0 1).neg, Selection.law A 1 2 3]

def forwardCode : ContextP forwardCtx := pushP lhs (pushP rhs.neg (pushP (lawP 1 2 3) nil))
def reverseCode : ContextP reverseCtx := pushP rhs (pushP lhs.neg (pushP (lawP 1 2 3) nil))

theorem liftNeg (X : F) : X.neg.lift = X.lift.neg := rfl
theorem liftConj (X Y : F) : (X.conj Y).lift = X.lift.conj Y.lift := rfl

theorem liftForward (A : Formula) : (forwardCtx A).map F.lift =
    [belongsAt 1 2, ((belongsAt 1 3).conj (Selection.atArg A 1 4)).neg, Selection.law A 2 3 4] := by
  simp only [forwardCtx, List.map_cons, List.map_nil, liftNeg, liftConj, Der.liftBelongs,
    Selection.liftLaw, Selection.liftArg]

def liftedForward : ContextP (fun A => (forwardCtx A).map F.lift) :=
  (pushP (atom (belongsAt 1 2)) (pushP (testP 3 1 4).neg (pushP (lawP 2 3 4) nil))).castTo
    (fun A => (liftForward A).symm)

def rawLeft := atom (F.mem 0 2)
def rawRight := (atom (F.mem 0 3)).conj (arg 0 4)

def forward : Plan 1 3 forwardCtx := by
  refine member 1 (fun _ => List.mem_cons_self ..) liftedForward ?_
  refine readRaw (by intro A; simp [liftForward]) ?_
  refine unpack (rawLeft.imp rawRight) (rawRight.imp rawLeft) (fun _ => List.mem_cons_self ..) ?_
  refine Family.split rawLeft rawRight.neg (fun _ => List.mem_cons_self ..) ?_ ?_
  · exact clash rawLeft (by intro A; simp) (fun _ => List.mem_cons_self ..)
  refine flip rawRight (fun _ => List.mem_cons_self ..) ?_
  refine unpack (atom (.mem 0 3)) (arg 0 4) (fun _ => List.mem_cons_self ..) ?_
  refine Family.split (atom (belongsAt 1 3)) (arg 1 4) (by intro A; simp [liftForward]) ?_ ?_
  · exact fromMember 3 (by decide) (by intro A; simp) (by intro A; simp)
      (fun _ => List.mem_cons_self ..)
  exact transfer 0 1 (Or.inr ⟨rfl,rfl⟩) (by intro A; simp) (by intro A; simp)
    (fun _ => List.mem_cons_self ..)

def reverseOpen (A : Formula) : Ctx :=
  [belongsAt 0 2, Selection.atArg A 0 3, (belongsAt 0 1).neg, Selection.law A 1 2 3]

def reverseOpenCode : ContextP reverseOpen :=
  pushP (atom (belongsAt 0 2)) (pushP (arg 0 3) (pushP lhs.neg (pushP (lawP 1 2 3) nil)))

theorem liftReverse (A : Formula) : (reverseOpen A).map F.lift =
    [belongsAt 1 3, Selection.atArg A 1 4, (belongsAt 1 2).neg, Selection.law A 2 3 4] := by
  simp only [reverseOpen, List.map_cons, List.map_nil, liftNeg, Der.liftBelongs,
    Selection.liftLaw, Selection.liftArg]

def liftedReverse : ContextP (fun A => (reverseOpen A).map F.lift) :=
  (pushP (atom (belongsAt 1 3)) (pushP (arg 1 4) (pushP (atom (belongsAt 1 2)).neg
    (pushP (lawP 2 3 4) nil)))).castTo (fun A => (liftReverse A).symm)

def backward : Plan 1 3 reverseCtx := by
  refine unpack (atom (belongsAt 0 2)) (arg 0 3) (fun _ => List.mem_cons_self ..) ?_
  refine keep reverseOpenCode (by intro A Z hz; simp only [reverseOpen, reverseCtx, List.mem_cons, List.not_mem_nil, or_false] at hz ⊢; grind) ?_
  refine member 2 (fun _ => List.mem_cons_self ..) liftedReverse ?_
  refine cut rawLeft (by intro k A _; simp only [F.Fits, F.obj, F.num]; omega) ?_ ?_
  · exact fromMember 2 (by decide) (fun _ => List.mem_cons_self ..) (by intro A; simp)
      (by intro A; simp [liftReverse])
  refine readRaw (by intro A; simp [liftReverse]) ?_
  refine unpack (rawLeft.imp rawRight) (rawRight.imp rawLeft) (fun _ => List.mem_cons_self ..) ?_
  refine Family.split rawRight rawLeft.neg (fun _ => List.mem_cons_of_mem _ (List.mem_cons_self ..)) ?_ ?_
  · refine Family.split (atom (.mem 0 3)) (arg 0 4) (fun _ => List.mem_cons_self ..) ?_ ?_
    · exact clash (atom (.mem 0 3)) (by intro A; simp) (fun _ => List.mem_cons_self ..)
    exact transfer 1 0 (Or.inl ⟨rfl,rfl⟩) (by intro A; simp) (by intro A; simp [liftReverse])
      (fun _ => List.mem_cons_self ..)
  exact clash rawLeft.neg (by intro A; simp) (fun _ => List.mem_cons_self ..)

end TimeTravelZF.Aux.Replay.Numeric.Source.Family
