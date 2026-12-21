import TimeTravelZF.CertificatePackedRestore

import TimeTravelZF.CertificateFoldDispatch
import TimeTravelZF.CertificateOperandAtoms
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.PathFold
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel (pair fst snd)
open TreeScan.Travel.Inputs (Test.correct)
open TreeScan.Travel.Agreement.ProofTree
variable {n : Nat} {Δ : List (Formula n)} {H r d p a b x y z i : Term n}



open PRA.Specialize (closed termComp formulaComp)
open TreeScan.Travel.Inputs
namespace Packed
variable {c t : Term n}

open Template (HistoryRow)
open HistoryInduction (Language)



open ClaimCode.Path.ArithmeticRead.Logic.Atomic (hd tl lhsAt rhsAt parts tagLimit)
open ClaimCode.Operand.Compare (same smaller)
open Descent (bump bumpNext bumpZero)
open Script.Scan (needLive nonzeroTerm)
open ArityProgram (formulaArity)

namespace Table
variable {T : Table} {req l r u v : Term 2} {Ξ : List (Formula 2)}

abbrev Output (T : Table) (req : Term 2) (Ξ : List (Formula 2)) :=
  HistoryRow T.language Ξ (.unary T.width req) (.unary T.context req) bottom

def subject (req : Term 2) := Vector.read req 23 1
def arity (req : Term 2) := Vector.read req 23 7

abbrev Handles (T : Table) (req l r u : Term 2) :=
  ∀ {Ξ : List (Formula 2)}, Frame T Ξ (.var 0) req l r →
    Proof Ξ (.eq (subject req) u) → T.Output req Ξ

structure Handlers (T : Table) (req l r : Term 2) where
  scope : ∀ {Ξ}, Frame T Ξ (.var 0) req l r → Proof Ξ (Bounds.inForm (arity req) (subject req))
  equal : ∀ a b, T.Handles req l r (same a b)
  less : ∀ a b, T.Handles req l r (smaller a b)
  negative : ∀ a, T.Handles req l r (cons .one a)
  both : ∀ a b, T.Handles req l r (Translation.split (.numeral 2) a b)
  binder : ∀ a, T.Handles req l r (cons (.numeral 3) a)

def dispatch (j : Nat) (m t : Term 2)
    (yes : T.Handles req l r (cons (.numeral j) t))
    (no : T.Handles req l r (cons (Nat.repeat (Term.unary .succ) (j+1) (.unary .pred m)) t)) :
    T.Handles req l r (cons (Nat.repeat (Term.unary .succ) j m) t) := by
  intro Γ frame h
  refine selectRow m (.unary .pred m) (zeroCases m) ?_ ?_
  · have e : Proof (.eq m .zero :: Γ) (.eq m .zero) := assumeEq
    have eq := bump j e
    rw [bumpZero] at eq
    exact yes (frame.under _) ((PRA.under _ h).eqTrans (mapTwo .nodeCode eq (.refl _)))
  · let E := Formula.eq m (.unary .succ (.unary .pred m))
    have e : Proof (E :: Γ) E := assumeEq
    have eq := bump j e
    rw [bumpNext] at eq
    exact no (frame.under E) ((PRA.under _ h).eqTrans (mapTwo .nodeCode eq (.refl _)))

namespace Handlers
variable (H : Handlers T req l r)

def atShape (frame : Frame T Ξ (.var 0) req l r) (e : Proof Ξ (.eq (subject req) u)) :
    Proof Ξ (Bounds.inForm (arity req) u) :=
  Bounds.transport (mapOne formulaArity e) (H.scope frame)

def atomic (m : Term 2) : T.Handles req l r (cons .zero m) := by
  intro Γ frame e
  have h := Bounds.transport (Bounds.atomicArity m) (H.atShape frame e)
  have p := e.eqTrans (mapTwo .nodeCode (.refl _) (parts h))
  refine selectRow (hd m) .zero (tagLimit h) ?_ ?_
  · exact H.equal (lhsAt m) (rhsAt m) (frame.under _) ((PRA.under _ p).eqTrans
      (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode assumeEq (PairRange.allPairs (tl m)).symmEq)))
  · exact H.less (lhsAt m) (rhsAt m) (frame.under _) ((PRA.under _ p).eqTrans
      (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode assumeEq (PairRange.allPairs (tl m)).symmEq)))

end Handlers
end Table
end Packed
end TimeTravelZF.Arithmetic.Certificate.PathFold