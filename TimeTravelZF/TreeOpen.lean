import TimeTravelZF.TreeCourse

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan
open Script.Scan

def lhs (x : Term n) := Term.unary .leftCode (tl x)
def rhs (x : Term n) := Term.unary .rightCode (tl x)
def shape (x : Term n) := Term.unary .leftCode (hd x)
def fields (x : Term n) := Term.unary .rightCode (hd x)
def instr (x : Term n) := Term.unary .leftCode (fields x)
def ctx (x : Term n) := Term.unary .rightCode (fields x)

def rebuild {x : Term n} (live : Proof Δ (nonzeroTerm x)) :
    Proof Δ (.eq (node (hd x) (lhs x) (rhs x)) x) :=
  (mapTwo .nodeCode (.refl _) (PairRange.allPairs _)).eqTrans (PairRange.nonempty live)

def rebuildCell {x : Term n} (live : Proof Δ (nonzeroTerm x)) :
    Proof Δ (.eq (Stock.cellTerm (shape x) (instr x) (ctx x) (lhs x) (rhs x)) x) :=
  (mapTwo .nodeCode ((mapTwo .pairCode (.refl _) (PairRange.allPairs (fields x))).eqTrans
    (PairRange.allPairs (hd x))) (.refl _)).eqTrans (rebuild live)

def accepted (rule : Program 3) (x : Term n) := Formula.eq (.unary (scan rule) x) .one

def liveOf {rule : Program 3} {x : Term n} (ok : Proof Δ (accepted rule x)) :
    Proof Δ (nonzeroTerm x) :=
  .impIntro (.impElim (.succNotZero .zero) ((PRA.under _ ok.symmEq).eqTrans
    ((mapOne (scan rule) assumeEq).eqTrans (empty rule))))

def localRule (rule : Program 3) (x : Term n) :=
  Term.ternary rule x (.unary (scan rule) (lhs x)) (.unary (scan rule) (rhs x))

def atLive (rule : Program 3) {x : Term n} (live : Proof Δ (nonzeroTerm x)) :
    Proof Δ (.eq (.unary (scan rule) x) (localRule rule x)) :=
  (mapOne (scan rule) (rebuild live).symmEq).eqTrans ((unfoldNode rule _ _ _).eqTrans
    (mapThree rule (rebuild live) (.refl _) (.refl _)))

def openAccepted {rule : Program 3} {x : Term n} (ok : Proof Δ (accepted rule x)) :
    Proof Δ (.eq (localRule rule x) .one) :=
  (atLive rule (liveOf ok)).symmEq.eqTrans ok

end TreeScan
end TimeTravelZF.Aux.Replay.Numeric.Internal
