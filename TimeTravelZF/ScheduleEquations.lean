import TimeTravelZF.ScheduleProgram

/-! Open PRA deductions for the stage recursion. All parameters are
terms in an arbitrary context, including the induction variable. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric
open Arithmetic PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)} (boot : Program 2) (emit : Program 3)
    (i N p : Term n)

def stageTerm := Term.ternary (stagesCode boot emit) i N p

def initialEquation : Proof Δ (.eq (stageTerm boot emit .zero N p) (.binary (init boot) N p)) :=
  Iteration.initialEquation (init boot) (advance emit) N p

def successorEquation :
    Proof Δ (.eq (stageTerm boot emit (.unary .succ i) N p)
      (.ternary (advance emit) N p (stageTerm boot emit i N p))) :=
  Iteration.successorEquation (init boot) (advance emit) i N p

def historyTerm (g : Program 2) (f : Program 3) :=
  Term.ternary (Stopping.history g f) i N p

def historyBase (g : Program 2) (f : Program 3) :
    Proof Δ (.eq (historyTerm .zero N p g f) .zero) := by
  let args : Fin 2 → Term n := Fin.cases N (Fin.cases p Fin.elim0)
  exact Proof.eqTrans (.equation (.recZero (.zero 2)
    (g.apply₂ (.proj 1) (f.apply₃ (.proj 2) (.proj 3) (.proj 0))) args)) (.equation (.zero args))

def historyNext (g : Program 2) (f : Program 3) :
    Proof Δ (.eq (historyTerm (.unary .succ i) N p g f)
      (.binary g (historyTerm i N p g f) (.ternary f N p i))) := by
  let args : Fin 2 → Term n := Fin.cases N (Fin.cases p Fin.elim0)
  let zs : Fin 4 → Term n := Fin.cases i (Fin.cases (historyTerm i N p g f) args)
  let call : Program 4 := f.apply₃ (.proj 2) (.proj 3) (.proj 0)
  let hs : Arguments 4 3 := .cons (.proj 2) (.cons (.proj 3) (.cons (.proj 0) .nil))
  have move : Proof Δ (.eq (.app call zs) (.ternary f N p i)) := by
    refine Proof.replaceArgs (f := f) (xs := argumentTerms zs hs)
      (ys := Fin.cases N (Fin.cases p (Fin.cases i Fin.elim0))) (.equation (.comp _ hs zs)) ?_
    intro j
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun k => Fin.elim0 k))) j
    · exact .equation (.proj 2 zs)
    · exact .equation (.proj 3 zs)
    · exact .equation (.proj 0 zs)
  have recEq : Proof Δ (.eq (historyTerm (.unary .succ i) N p g f)
      (.app (g.apply₂ (.proj 1) call) zs)) :=
    .equation (.recSucc (.zero 2) (g.apply₂ (.proj 1) call) args i)
  refine recEq.eqTrans ?_
  let gs : Arguments 4 2 := .cons (.proj 1) (.cons call .nil)
  refine Proof.replaceArgs (f := g) (xs := argumentTerms zs gs)
    (ys := Fin.cases (historyTerm i N p g f) (Fin.cases (.ternary f N p i) Fin.elim0))
    (.equation (.comp _ gs zs)) ?_
  intro j
  refine Fin.cases ?_ (Fin.cases ?_ (fun k => Fin.elim0 k)) j
  · exact .equation (.proj 1 zs)
  · exact move

/-- Move i reads stage i+1. The read is from the left field, the
newest-first tape. This equality uses no hypothesis on the input. -/
def readTerm := Term.binary Program.Batch.readMove
  (.unary .leftCode (stageTerm boot emit (.unary .succ i) N p)) i

def readEquation :
    Proof Δ (.eq (.ternary (schedule boot emit) N p i) (readTerm boot emit i N p)) := by
  let args : Fin 3 → Term n := Fin.cases N (Fin.cases p (Fin.cases i Fin.elim0))
  let inc : Program 3 := Program.succ.apply₁ (.proj 2)
  let gs : Arguments 3 3 := .cons inc (.cons (.proj 0) (.cons (.proj 1) .nil))
  let st := stagesCode boot emit
  let z := st.apply₃ inc (.proj 0) (.proj 1)
  have hi : Proof Δ (.eq (.app inc args) (.unary .succ i)) := by
    refine Proof.replaceArgs (f := .succ) (xs := argumentTerms args (.cons (.proj 2) .nil))
      (ys := Fin.cases i Fin.elim0) (.equation (.comp _ _ args)) ?_
    intro j
    refine Fin.cases ?_ (fun k => Fin.elim0 k) j
    exact .equation (.proj 2 args)
  have current : Proof Δ (.eq (.app z args) (stageTerm boot emit (.unary .succ i) N p)) := by
    refine Proof.replaceArgs (f := st) (xs := argumentTerms args gs)
      (ys := Fin.cases (.unary .succ i) (Fin.cases N (Fin.cases p Fin.elim0)))
      (.equation (.comp _ gs args)) ?_
    intro j
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun k => Fin.elim0 k))) j
    · exact hi
    · exact .equation (.proj 0 args)
    · exact .equation (.proj 1 args)
  let tape := Program.leftCode.apply₁ z
  have field : Proof Δ (.eq (.app tape args)
      (.unary .leftCode (stageTerm boot emit (.unary .succ i) N p))) := by
    refine Proof.replaceArgs (f := .leftCode) (xs := argumentTerms args (.cons z .nil))
      (ys := Fin.cases (stageTerm boot emit (.unary .succ i) N p) Fin.elim0)
      (.equation (.comp _ _ args)) ?_
    intro j
    refine Fin.cases ?_ (fun k => Fin.elim0 k) j
    exact current
  let ps : Arguments 3 2 := .cons tape (.cons (.proj 2) .nil)
  refine Proof.replaceArgs (f := Program.Batch.readMove) (xs := argumentTerms args ps)
    (ys := Fin.cases (.unary .leftCode (stageTerm boot emit (.unary .succ i) N p))
      (Fin.cases i Fin.elim0)) (.equation (.comp _ ps args)) ?_
  intro j
  refine Fin.cases ?_ (Fin.cases ?_ (fun k => Fin.elim0 k)) j
  · exact field
  · exact .equation (.proj 2 args)

def historyRead (g : Program 2) :
    Proof Δ (.eq (historyTerm (.unary .succ i) N p g (schedule boot emit))
      (.binary g (historyTerm i N p g (schedule boot emit)) (readTerm boot emit i N p))) := by
  refine Proof.replaceArgs (f := g)
    (xs := Fin.cases (historyTerm i N p g (schedule boot emit))
      (Fin.cases (.ternary (schedule boot emit) N p i) Fin.elim0))
    (ys := Fin.cases (historyTerm i N p g (schedule boot emit))
      (Fin.cases (readTerm boot emit i N p) Fin.elim0))
    (historyNext i N p g (schedule boot emit)) ?_
  intro j
  refine Fin.cases ?_ (Fin.cases ?_ (fun k => Fin.elim0 k)) j
  · exact .refl _
  · exact readEquation boot emit i N p

end TimeTravelZF.Aux.Replay.Numeric
