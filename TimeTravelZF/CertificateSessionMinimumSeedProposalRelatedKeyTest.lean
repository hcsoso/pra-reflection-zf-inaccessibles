import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedKey
import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterPoint
import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterOpenNumber
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan
open TreeScan.Travel.Agreement hiding project
open Uniform.Fields.SeedScanner
open ClaimCode.Path.ArithmeticRead (direct directValid)
open ClaimCode.Path (fromEnv)
open Template (Row HistoryRow)
open Template.Standard (Admissible)
open Pattern (Slots)
open MinimumFold.Pack (Expressible)
open MinimumFold.Pack.ContextCode
open Uniform (hypotheses)
variable {n m d : Nat} {Δ : List (Formula n)} {Γ : List (Formula 2)}
variable {w g a b c x y z : Term 2} {L : HistoryInduction.Language}
set_option maxHeartbeats 450000
set_option maxRecDepth 7500
set_option pp.maxSteps 130
open TreeScan.Travel (size cat catNil)
open CompileTerm.Checked.Cursor (post state subState preNil atTail atHead splitPost atEnd)
variable {i t : Term n}
open TreeScan.Travel.Inputs.Test (termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {e p q r u v : Term n}
open TreeScan.Travel (fst snd pair)
open MinimumFold.Pack (bind)
open PathFold.Packed
open Loop (X I)
open TreeScan.Travel.Inputs
open TreeScan.Travel (Law catCons)
open Scan.MP
open Stopping
open Uniform.Fields.SeedScanner.Quote (Link)
open SourceProgram.Checked.AllowanceRead (target)
open Safe (apply3)


open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open FixedLookup.NumberGate.LiteralPass (remainingThree)
open Slot (registerNode)
open HistoryInduction
namespace ChoiceCode
attribute [local irreducible] Arithmetic.Certificate.program
variable {R S : Program 2} {s l j : Term n}


open Joint.Stock (Visit Rows input premises entry)
open TreeSyntax (treeAt)
open Structural (Kind)
variable (E : Engines) (k : Nat) (u : Term 2) (fit : Space d) (Ξ : List (Formula 31))
variable {σ : Slots 2 31} {W G Y Z : Term 2}
local notation "T₀" => ForEngine.frame E k d (TreeSyntax.guard u)

variable {E k u fit Ξ}
variable {P Q : Program 2}

open FixedLookup.NumberGate (truthAt)
open Joint.Stock (RawLeaf)
open Joint.Stock.RawLeaf
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Numeric


open Dynamic.Session.PhysicalLaunch
open Dynamic.Session
open Slot (registerContext)
open Script.Scan (nonzeroTerm)
open FixedLookup.NumberGate (off)
namespace RawNumber
variable {a b c g l x y z : Term n} {q : Program 3} {S : Slot 2}

def data (x g a l : Term n) :=
  Formula.conj (NumberLift.canonical g) (.conj (.eq x (unaryCell 8 a g l))
    (.conj (Travel.mem g (tagTerm 11 a))
      (.conj (.eq (TreeScan.ctx l) (NumberRows.context g a)) (nonzeroTerm l))))
def condition (x : Term n) := data x (TreeScan.ctx x) (TreeScan.argument x) (TreeScan.lhs x)
def flag : Program 3 := Test.code (condition (.var 0))
def marked (x : Term n) := ChoiceCode.accept flag x
def test := ChoiceCode.atom flag

def ctxMap (e : Proof Δ (.eq x y)) : Proof Δ (.eq (TreeScan.ctx x) (TreeScan.ctx y)) :=
  mapOne .rightCode (mapOne .rightCode (mapOne .leftCode (mapOne .pred e)))
def argMap (e : Proof Δ (.eq x y)) : Proof Δ (.eq (TreeScan.argument x) (TreeScan.argument y)) :=
  mapOne .rightCode (mapOne .pred (mapOne .leftCode (mapOne .rightCode (mapOne .leftCode (mapOne .pred e)))))
def lhsMap (e : Proof Δ (.eq x y)) : Proof Δ (.eq (TreeScan.lhs x) (TreeScan.lhs y)) :=
  mapOne .leftCode (mapOne .rightCode (mapOne .pred e))

def transport (ex : Proof Δ (.eq x y)) (eg : Proof Δ (.eq g b)) (ea : Proof Δ (.eq a c))
    (el : Proof Δ (.eq l z)) (h : Proof Δ (data y b c z)) : Proof Δ (data x g a l) := by
  have cell := mapTwo .nodeCode (mapTwo .pairCode (.refl .one)
    (mapTwo .pairCode (mapTwo .nodeCode (.refl (.numeral 8)) ea) eg)) (mapTwo .pairCode el (.refl .zero))
  have hit := mapTwo Lists.member eg (mapTwo .nodeCode (.refl (.numeral 11)) ea)
  have e : Proof Δ (.eq (NumberRows.context g a) (NumberRows.context b c)) :=
    mapTwo .nodeCode ea (mapOne _ eg)
  have w := h.conjRight.conjRight.conjRight
  exact .conjIntro (NumberLift.renameCtx eg h.conjLeft)
    (.conjIntro (ex.eqTrans (h.conjRight.conjLeft.eqTrans cell.symmEq))
      (.conjIntro (hit.eqTrans h.conjRight.conjRight.conjLeft)
        (.conjIntro ((ctxMap el).eqTrans (w.conjLeft.eqTrans e.symmEq)) (Script.Scan.liveEq el.symmEq w.conjRight))))

def reflects (x : Term n) : Test.Reflects (Safe.args3 x .zero .zero) flag (condition x) := by
  have free : QuantifierFree (condition (.var (n := 3) 0)) :=
    .conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.imp (.eq _ _) .falsum))))
  have h := Test.correct (Safe.args3 x .zero .zero) free
  have e : (condition (.var 0)).subst (Safe.args3 x .zero .zero) = condition x := by
    simp only [condition,data,NumberLift.canonical,Opening.C,Evaluation.raw,AddressCode.pack,
      unaryCell,Internal.Stock.cellTerm,tagTerm,TreeScan.ctx,TreeScan.fields,TreeScan.argument,
      TreeScan.instr,TreeScan.lhs,Script.Scan.hd,Script.Scan.tl,Travel.mem,NumberRows.context,
      TreeScan.push,imageOf,nonzeroTerm,Formula.neg,Formula.subst,Term.subst_binary,Term.subst_unary,
      numberSubst,Term.subst_one,Term.subst_zero,Term.subst]
    rfl
  rw [e] at h
  exact h

def give (z : Term n) (h : Proof Δ (condition x)) : Proof Δ (holds test z x) :=
  ChoiceCode.introAtom _ z ((reflects x).give h)

def take (h : Proof Δ (holds test z x)) : Proof Δ (condition x) :=
  (reflects x).take (ChoiceCode.elimAtom flag h)

def atCell (ok : Proof Δ (data (unaryCell 8 a g l) g a l)) :
    Proof Δ (condition (unaryCell 8 a g l)) :=
  transport (.refl _) (cellContext _ _ _ _ _) (cellArgument _ _ _ _ _ _) (cellLeft _ _ _ _ _) ok

end RawNumber
end ChoiceCode
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
