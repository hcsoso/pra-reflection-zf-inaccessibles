import TimeTravelZF.BoundaryTITransferProgram
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Transfer
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Travel.Agreement
variable {n : Nat} {Δ : List (Formula n)} {q : Program 3} {d g r : Term n}

def carry {x : Term n} (bs : List Book) {g : Term n} (h : Proof Δ (present g x)) :
    Proof Δ (present (assumeAll g bs) x) := by
  match bs with
  | [] => exact h
  | b::bs => exact carry bs (presentTail (tagTerm 8 (ClosedUse.form b.bad)) h)
termination_by structural bs

def find (bs : List Book) (i : Fin bs.length) (g : Term n) :
    Proof Δ (present (assumeAll g bs) (tagTerm 8 (ClosedUse.form (bs.get i).bad))) := by
  match bs with
  | [] => exact Fin.elim0 i
  | b::bs =>
    cases i using Fin.cases with
    | zero => exact carry bs (presentHead _ _)
    | succ i => exact find bs i (deniedCtx (ClosedUse.form b.bad) g)
termination_by structural bs

def splice (bs : List Book) : Program 2 := compile (.proj 0) (.proj 1) bs

def spliceLaw (q : Program 3) (bs : List Book) (g r d : Term n) :=
  let scanner := extend q bs
  Formula.imp (checked scanner d r (assumeAll g bs))
    (checked scanner d (.binary (splice bs) g r) g)

def spliceInPRA (q : Program 3) (path : Includes cutRule q) (bs : List Book) :
    Proof (n := 0) [] (.all (.all (.all (spliceLaw q bs (.var 2) (.var 1) (.var 0))))) := by
  refine .allIntro (.allIntro (.allIntro (.impIntro ?_)))
  let ys : Fin 2 → Term 3 := Fin.cases (.var 2) (Fin.cases (.var 1) Fin.elim0)
  let rule := extend q bs
  let premise := checked rule (.var 0) (.var 1) (assumeAll (Term.var (n := 3) 2) bs)
  have h : Proof [premise] premise := .logical (.premise .zero)
  have e : Proof [premise] (.eq (.app (.proj 1) ys) (.var 1)) := .equation (.proj 1 ys)
  have sub : Proof [premise] (checked rule (.var 0) (.app (.proj 1) ys) (assumeAll (.var 2) bs)) :=
    .conjIntro (transport e (.refl _) (.conjLeft h)) (WidthScan.change e.symmEq (.refl _) (.conjRight h))
  exact run bs (position q bs) (retain path bs) (.equation (.proj 0 ys)) sub

def allNine (q : Program 3) (path : Includes cutRule q) :
    Proof (n := 0) [] (.all (.all (.all (spliceLaw q catalogue (.var 2) (.var 1) (.var 0))))) :=
  spliceInPRA q path catalogue

end TimeTravelZF.Inaccessible.Induction.Transfer
