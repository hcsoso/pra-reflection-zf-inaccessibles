import TimeTravelZF.BookLookup
import TimeTravelZF.ReplaceCases

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Library
open Script.Scan Lowering
variable {x g l r : Term n} {R : Formula n}
def legacy : Program 3 := (scan Replace.scanner).apply₁ (.proj 0)
def rule := eitherP legacy (lookup catalogue)
def legacyEq (x l r : Term n) : Proof Δ (.eq (.ternary legacy x l r)
    (.unary (scan Replace.scanner) x)) :=
  unaryComp _ _ (input x l r) (currentEq x l r)

def promote (ok : Proof Δ (provesAt Replace.scanner x g)) : Proof Δ (provesAt rule x g) := by
  have parts := recover ok
  have src := Proof.conjRight parts
  exact enter ((atLive rule (liveOf src)).eqTrans ((branchEq legacy (lookup catalogue) x _ _).eqTrans
      (firstChoice _ ((legacyEq _ _ _).eqTrans src)))) (.conjLeft parts)

def quoted (e : Key) (mem : e ∈ catalogue) (eq : Proof Δ (.eq x (address e)))
    (live : Proof Δ (nonzeroTerm x)) (same : Proof Δ (.eq (ctx x) g)) :
    Proof Δ (provesAt rule x g) :=
  enter ((atLive rule live).eqTrans ((branchEq legacy (lookup catalogue) x _ _).eqTrans
    (secondChoice _ (intro catalogue e _ _ mem eq)))) same

def Cases (Δ : List (Formula n)) (x g : Term n) (R : Formula n) :=
  ∀ e ∈ catalogue, Proof Δ (.imp (.conj (.eq x (address e)) (.eq (ctx x) g)) R)

def cases (ok : Proof Δ (provesAt rule x g))
    (normal : Proof Δ (.imp (provesAt Replace.scanner x g) R)) (quotes : Cases Δ x g R) :
    Proof Δ R := by
  have parts := recover ok
  refine branchCases (a := legacy) (b := lookup catalogue) (x := x) (.conjRight parts) ?_ ?_
  · exact .impIntro (.impElim (PRA.under _ normal) (enter
      ((legacyEq _ _ _).symmEq.eqTrans assumeEq) (PRA.under _ (.conjLeft parts))))
  · refine .impIntro (elim (x := x) (l := .unary (scan rule) (lhs x))
      (r := .unary (scan rule) (rhs x)) catalogue assumeEq ?_)
    intro e mem
    exact .impIntro (.impElim (PRA.under _ (PRA.under _ (quotes e mem)))
      (.conjIntro assumeEq (PRA.under _ (PRA.under _ (.conjLeft parts)))))

def casesAt (ok : Proof Δ (provesAt rule x g))
    (arith : ∀ e ∈ Stock.sourceStock, e.valid → Proof Δ (.imp
      (.conj (.eq x (.binary (Source.Quote.addr e.tree e.ctx) .zero .zero))
        (.eq g (Stock.ctxAt e .zero .zero))) R))
    (steps : Replace.BranchProofs Replace.scanner Δ x g R)
    (quotes : Cases Δ x g R) : Proof Δ R :=
  cases ok (.impIntro (Replace.casesAt (.logical (.premise .zero))
    (fun e h v => PRA.under _ (arith e h v)) (fun b => PRA.under _ (steps b)))) quotes
end TreeScan.Library

end TimeTravelZF.Aux.Replay.Numeric.Internal
