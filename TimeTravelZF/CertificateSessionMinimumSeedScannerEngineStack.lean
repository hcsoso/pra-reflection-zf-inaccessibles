import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineAddress
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
open Program Stopping PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open Restart.Cutoff.Guarded
open ClaimCode.Path.ArithmeticRead (direct directValid)
open TreeScan.Travel.Agreement
open Script.Scan (nonzeroTerm liveEq)
open Template (Row pairMove)
open Transfer Aux Aux.Replay
open Safe
open ScannerCode (fixedP)
open RootCut (four)
set_option maxRecDepth 9000
set_option maxHeartbeats 90000
set_option pp.maxSteps 120
namespace CodeValidity
open Indexed (X W fetch scan)
open SourceProgram (tagged paired literal)
open SourceProgram.Checked (ok tagOk pairOk literalOk)
open Translation (lhsLt rhsLt fromLeft fromRight fromTail)
open Scan.MP (lhs)
variable {n : Nat} {Δ : List (Formula n)} {x y a b i d : Term n}
variable {p q s : Program 2}

open OpenCode (Part)
open TupleCode (first rest stack run)
open Sequence (headEq restEq)
open TreeScan.Travel.Inputs.Test (termEq)
variable (part : Part) {m : Nat} {t : Term n}

theorem downSub (σ : Fin n → Term m) :
    (part.descend x).subst σ = part.descend (x.subst σ) := by
  cases part <;> simp only [Part.descend,Part.push,Part.instruction,Part.below,Part.rep,
    AddressCode.quoted,AddressCode.liftN,AddressCode.liftO,AddressCode.label,AddressCode.pair,
    AddressCode.app,cons,first,rest,TupleCode.ctx,stack,Term.subst_binary,Term.subst_unary,
    Term.subst_zero,Inaccessible.Deduction.Permanent.Merge.Reserve.History.numberSubst]

theorem backSub (σ : Fin n → Term m) :
    (Part.ascend x).subst σ = Part.ascend (x.subst σ) := by
  simp only [Part.ascend,AddressCode.cell,AddressCode.pair,AddressCode.nil,AddressCode.pack,
    AddressCode.app,cons,first,rest,Term.subst_binary,Term.subst_unary,
    Term.subst_zero,Inaccessible.Deduction.Permanent.Merge.Reserve.History.numberSubst]

def downEq (x : Term n) : Proof Δ (.eq (.unary part.down x) (part.descend x)) := by
  have e := termEq (Δ := Δ) (Fin.cases x Fin.elim0) (part.descend (.var 0))
  rw [downSub] at e
  exact e

def backEq (x : Term n) : Proof Δ (.eq (.unary Part.back x) (Part.ascend x)) := by
  have e := termEq (Δ := Δ) (Fin.cases x Fin.elim0) (Part.ascend (.var 0))
  rw [backSub] at e
  exact e

def state (x i : Term n) := Term.binary (run part.down) i x
def opcode (x : Term n) := part.instruction (.unary .pred (first x)) (first (rest x))

def saved (x i : Term n) :
    let y := state part x i
    Proof Δ (.eq (stack (state part x (.unary .succ i)))
      (cons (cons (opcode part y) (TupleCode.ctx y)) (stack y))) :=
  restEq (restEq (restEq ((Sequence.next part.down i x).eqTrans (downEq part _))))

def reverse (x d t i : Term n) :=
  Term.binary (run Part.back) i (cons t (stack (state part x d)))

def returning (x d t i : Term n) :=
  let y := reverse part x d t i
  Formula.conj (.eq (rest y) (stack (state part x (.binary .sub d i)))) (ok (first y))

def advance (h : Proof Δ (returning part x d t i)) (lt : Proof Δ (Internal.lower d (.unary .succ i))) :
    Proof Δ (returning part x d t (.unary .succ i)) := by
  let j := Term.binary .sub d (.unary .succ i)
  have a := h.conjLeft.eqTrans ((mapOne headP (mapOne headP (mapOne headP
    (mapTwo (run part.down) (posDiff lt) (.refl _))))).eqTrans (saved part x j))
  have step := (Sequence.next (Δ := Δ) Part.back i (cons t (stack (state part x d)))).eqTrans (backEq _)
  have op := SeedSymbols.move (headEq (headEq a)) (instruction part _ _)
  exact .conjIntro ((restEq step).eqTrans (restEq a))
    (SeedSymbols.move (headEq step) (cellOk _ op h.conjRight))

end CodeValidity
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
