import TimeTravelZF.BoundaryTITransferIssue
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Transfer.Index
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Library (Site Reach paths descend follow followEq)
open TreeScan.Library.Encode (code val)
variable {n : Nat} {Δ : List (Formula n)} {x g l r : Term n} {R : Formula n}

variable {q scanner : Program 3}

def splitRules (bs : List Book)
    (base : Proof Δ (.imp (enabled q scanner x g) R))
    (step : ∀ j : Fin bs.length, Proof Δ (.imp
      (enabled (ClosedUse.rule (bs.get j).closed) scanner x g) R)) :
    Proof Δ (.imp (enabled (extend q bs) scanner x g) R) := by
  match bs with
  | [] => exact base
  | b :: bs =>
    exact .impIntro (TreeScan.alternative (.logical (.premise .zero))
      (PRA.under _ (step ⟨0,Nat.zero_lt_succ _⟩))
      (PRA.under _ (splitRules bs base (fun j => step j.succ))))
termination_by structural bs

def selected (q : Program 3) (j : Idx) (x g : Term n) :=
  let b := entry j
  Formula.conj (.eq x (ClosedUse.cell b.closed g))
    (.conj (present g (ClosedUse.form b.bad))
      (provesAt (rule q) (lowered (ClosedUse.raw b.closed)) (push (ClosedUse.form b.bad) .zero)))

def select (q : Program 3) (j : Idx)
    (h : Proof Δ (enabled (ClosedUse.rule (entry j).closed) scanner x g)) :
    Proof Δ (selected q j x g) := by
  have parsed := ClosedUse.elim (entry j).closed h
  exact .conjIntro (.conjLeft parsed) (.conjIntro (.conjRight parsed) (atRoot q j))

def route (replay : Program 3) (ok : Proof Δ (provesAt (extend q transferBooks) x g))
    (base : Proof Δ (.imp (enabled q (extend q transferBooks) x g) R))
    (step : ∀ j : Idx, Proof Δ (.imp (selected replay j x g) R)) : Proof Δ R := by
  refine .impElim (splitRules transferBooks base ?_) (rootEnabled ok)
  intro j
  exact .impIntro (.impElim (PRA.under _ (step j)) (select replay j (.logical (.premise .zero))))

end TimeTravelZF.Inaccessible.Induction.Transfer.Index
