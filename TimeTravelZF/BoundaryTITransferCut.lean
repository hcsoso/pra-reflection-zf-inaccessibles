import TimeTravelZF.BoundaryTIRepresent
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Transfer
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Travel.Agreement
variable {n : Nat} {Δ : List (Formula n)} {q : Program 3} {d g r : Term n}

def checked (q : Program 3) (d t g : Term n) := Formula.conj (provesAt q t g) (WidthScan.valid t d)

def Book.insert (b : Book) (g r : Term n) :=
  let a := ClosedUse.form b.bad
  cutCell a g (ClosedUse.cell b.closed (push a g)) r

def Book.use (b : Book) (path : Includes (ClosedUse.rule b.closed) q)
    (hit : Proof Δ (present g (ClosedUse.form b.bad))) (d : Term n) :
    Proof Δ (checked q d (ClosedUse.cell b.closed g) g) :=
  .conjIntro (ClosedUse.intro b.closed path hit)
    (WidthScan.keep (WidthScan.Compiler.closedBook b.closed b.fits d))

def Book.cut (b : Book) (path : Includes (ClosedUse.rule b.closed) q)
    (cut : Includes cutRule q)
    (next : Proof Δ (checked q d r (deniedCtx (ClosedUse.form b.bad) g))) :
    Proof Δ (checked q d (b.insert g r) g) := by
  have child := b.use (Δ := Δ) path (presentHead _ g) d
  have fits := WidthScan.Compiler.quotedForm (Δ := Δ) b.bad b.fits.1
    (d := d) (fitOfGap (zeroAdd _))
  exact .conjIntro (TreeScan.cut cut (.conjLeft child) (.conjLeft next))
    (WidthScan.cut fits (.conjRight child) (.conjRight next))

def extend (q : Program 3) : List Book → Program 3
  | [] => q
  | b::bs => eitherP (ClosedUse.rule b.closed) (extend q bs)

def retain {p : Program 3} (path : Includes p q) (books : List Book) : Includes p (extend q books) :=
  match books with
  | [] => path
  | _ :: bs => .second (retain path bs)

def catalogue := [empty,vacantOfZero,successor,predecessor,existence,omega,inside,
  comparison .equality,comparison .membership]

def position (q : Program 3) (books : List Book) (i : Fin books.length) :
    Includes (ClosedUse.rule (books.get i).closed) (extend q books) := by
  match books with
  | [] => exact Fin.elim0 i
  | b::bs =>
    cases i using Fin.cases with
    | zero => exact .first .here
    | succ i => exact .second (position q bs i)
termination_by structural books

end TimeTravelZF.Inaccessible.Induction.Transfer
