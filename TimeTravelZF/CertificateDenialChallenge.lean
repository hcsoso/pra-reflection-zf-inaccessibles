import TimeTravelZF.CertificateDenialPair

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y a b d i : Term n}

open TreeScan.Travel.Inputs.Archive.Links (compatible sourceF)
open TreeScan.Travel.Inputs.Archive.Links.Cert.Vault.Correspondence (agreement)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (frameOf)
open Pattern (index up)
open Inaccessible.Induction.NumericBridge (quoted)

open TreeScan.Travel (fst snd)
open Target (unaryEq binaryEq)


open TreeScan.Travel.Agreement hiding project
open Walk (Action)
variable {t z : Term n}

open Template (Row Ambient pairMove)
open Template.Standard (Admissible)
variable {σ : Pattern.Slots n 2}

open Recover (ref)
open TreeScan (incBound withinFromSub extendBound)

open Fusion (admissible lifted)
open Script.Scan (nonzeroTerm liveEq)

open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Inputs
variable {g : Term n}

namespace ArithmeticRead
variable {m : Nat} {xs : Fin m → Term n} {p q u v : Term n}
open TupleSyntax (arithmetic bin)

namespace Logic
open Translation (split)
variable {e : Term n} {back : Bool}

open Maximal (existsCode)
open Assembly (row)

namespace Machine
open TreeScan.Travel (pair)
open Atomic (hd tl lhsAt rhsAt tag)
open Script.Scan (scopeValue)
open Bounds (inForm)
variable {r s k : Term n}

open ArityProgram (formulaArity)
open Script.Scan (needLive)


namespace Denied
open Template (HistoryRow)
variable {L : HistoryInduction.Language}


open ClaimCode.Matching (linksAt numbers)
open ArityProgram (formulaArity)

def arity (a : Term n) := Term.unary Uniform.arityP a
def formulaSize (h : Proof Δ (inForm i a)) :
    Proof Δ (.eq (.unary formulaArity a) (.unary .succ (arity a))) := by
  have e : Proof Δ (.eq (arity a) (.unary .pred (.unary formulaArity a))) :=
    unaryComp .pred formulaArity (Fin.cases a Fin.elim0) (.refl _)
  exact ((zeroCases _).impElim (needLive h)).eqTrans (mapOne .succ e.symmEq)

def exactWidth (h : Proof Δ (inForm i a)) : Proof Δ (inForm (arity a) a) :=
  TreeScan.scopedBy (needLive h) (withinOf ((addZero _).eqTrans (formulaSize h)))

def fits (h : Proof Δ (inForm i a)) : Proof Δ (lower i (arity a)) := by
  have le := TreeScan.replaceBound (.refl _) (formulaSize h) (TreeScan.slotBound h)
  exact TreeScan.withinFromSub ((subBoth _ _).symmEq.eqTrans
    ((mapTwo .sub (.refl _) le.symmEq).eqTrans (subBound _ _)))

/-- The width records available arguments. The two children of a conjunction
can require different numbers of them. -/
structure Challenge (Δ : List (Formula n)) (w g f y i a : Term n) where
  ctx : Proof Δ (envOk w g)
  frame : Proof Δ (expression w f)
  tuple : Proof Δ (expression w y)
  scope : Proof Δ (inForm i a)
  matching : Row Δ w g (linksAt (numbers f) y i)
  denied : Row Δ w g (Assembly.neg (truth a y))

namespace Challenge
variable {f : Term n}

def trim (h : Challenge Δ w g f y i a) : Challenge Δ w g f y (arity a) a where
  ctx := h.ctx
  frame := h.frame
  tuple := h.tuple
  scope := exactWidth h.scope
  matching := Matching.suffix (Matching.ready h.frame h.tuple) h.ctx h.matching (fits h.scope)
  denied := h.denied

def witness (h : Challenge Δ w g f y i (cons (.numeral 3) a))
    (hx : Proof Δ (expression w x)) :
    Challenge Δ w g (Matching.extend f x) (packed x y) (.unary .succ i) a where
  ctx := h.ctx
  frame := Matching.extendedOk h.frame hx
  tuple := appTwo .pairCode hx h.tuple
  scope := Bounds.childBound h.scope
  matching := Matching.Rebuild.extendAll h.ctx h.frame h.tuple hx h.matching
  denied := atWitness h.ctx hx h.tuple h.scope h.denied

def positive (h : Challenge Δ w g f y i (cons .one a)) : Row Δ w g (truth a y) :=
  affirm h.ctx h.tuple h.scope h.denied

def finish (h : Challenge Δ w g f y i a) (p : Row Δ w g (truth a y))
    (L : HistoryInduction.Language) : HistoryRow L Δ w g bottom :=
  refute h.denied p L

end Challenge

end Denied

end Machine

end Logic

end ArithmeticRead

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path