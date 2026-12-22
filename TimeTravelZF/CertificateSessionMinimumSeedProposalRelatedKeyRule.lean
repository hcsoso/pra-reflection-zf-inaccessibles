import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedKeyTest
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

def aligned (x g y : Term n) :=
  Formula.imp (.eq x y) (.imp (.eq (TreeScan.ctx x) g) (.imp (marked y)
    (data x g (TreeScan.argument x) (TreeScan.lhs x))))

def align (x g y : Term n) : Proof [] (aligned x g y) := by
  let Ψ := [marked y,Formula.eq (TreeScan.ctx x) g,Formula.eq x y]
  have h : Proof Ψ (marked y) := .logical (.premise .zero)
  have c : Proof Ψ (.eq (TreeScan.ctx x) g) := .logical (.premise (.succ .zero))
  have e : Proof Ψ (.eq x y) := .logical (.premise (.succ (.succ .zero)))
  exact .impIntro (.impIntro (.impIntro
    (transport e (c.symmEq.eqTrans (ctxMap e)) (argMap e) (lhsMap e) ((reflects y).take h))))

def form := aligned (.var (n := 3) 0) (.var 1) (.var 2)

def applyAt (bound : Slot.formulaPeak form < S.arity) (x g y : Term n) :
    Procedure S Δ (aligned x g y) := by
  let σ := Safe.args3 x g y
  have a : Procedure S Δ (form.subst σ) := .fixed σ (align _ _ _) bound
  simp only [form,aligned,marked,ChoiceCode.accept,data,TreeScan.ctx,nonzeroTerm,Formula.neg,
    Term.subst_ternary,NumberLift.canonical,Opening.C,Evaluation.raw,
    AddressCode.pack,unaryCell,Internal.Stock.cellTerm,tagTerm,TreeScan.fields,
    TreeScan.argument,TreeScan.instr,TreeScan.lhs,Script.Scan.hd,Script.Scan.tl,Travel.mem,
    NumberRows.context,TreeScan.push,imageOf,Formula.subst,
    Term.subst_binary,Term.subst_unary,numberSubst,Term.subst_one,Term.subst_zero,Term.subst] at a
  exact a

theorem inst (q : Program 3) (u : Term n) :
    (RawBind.accepts q (.var 0) (.var 1)).subst (FixedLookup.NumberGate.args u) =
      RawBind.accepts q (registerNode u) (registerContext u) := by
  simp only [RawBind.accepts,TreeScan.provesAt,NumberLift.canonical,Opening.C,Evaluation.raw,
    AddressCode.pack,unaryCell,Internal.Stock.cellTerm,tagTerm,TreeScan.fields,
    TreeScan.argument,TreeScan.instr,TreeScan.lhs,Script.Scan.hd,Script.Scan.tl,Travel.mem,
    NumberRows.context,TreeScan.push,imageOf,Formula.subst,
    Term.subst_binary,Term.subst_unary,numberSubst,Term.subst_one,Term.subst_zero,Term.subst]
  rfl

def detect (gt : 3 < S.arity) (q : Program 3) (u : Term n) :
    Procedure S Δ (.imp (RawBind.accepts q (registerNode u) (registerContext u))
      (FixedLookup.NumberGate.fires (RawBind.siteKey q) u)) := by
  have free : QuantifierFree (RawBind.accepts q (.var (n := 2) 0) (.var 1)) :=
    .conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _)))
  have h := (Gates.reflect (Δ := Δ) gt (FixedLookup.NumberGate.args u) _ (Test.plainOf free)).conjLeft
  rw [inst] at h
  exact h

def solve (gt : 3 < S.arity) (bound : Slot.formulaPeak form < S.arity)
    (q : Program 3) (u x l : Term n) :
    Procedure S [] (.imp (Bridge.source q u) (.imp (off (RawBind.siteKey q) u)
      (.imp (marked x) (.imp (.eq (TreeScan.lhs x) l) (.imp (TreeScan.accepted q l)
        (Formula.eq (registerNode u) x).neg))))) := by
  let v := registerNode u
  let g := registerContext u
  let Γ := [Formula.eq v x,TreeScan.accepted q l,Formula.eq (TreeScan.lhs x) l,
    marked x,off (RawBind.siteKey q) u,Bridge.source q u]
  have e : Procedure S Γ (.eq v x) := .logical (.premise .zero)
  have le := Procedure.unary gt .leftCode (Procedure.unary gt .rightCode (Procedure.unary gt .pred e))
  have child : Procedure S Γ (.eq (TreeScan.lhs v) l) :=
    Procedure.chainEq gt le (.logical (.premise (.succ (.succ .zero))))
  have ok : Procedure S Γ (TreeScan.accepted q (TreeScan.lhs v)) :=
    Procedure.chainEq gt (Procedure.unary gt (TreeScan.scan q) child) (.logical (.premise (.succ .zero)))

  have src : Procedure S Γ (Bridge.source q u) :=
    .logical (.premise (.succ (.succ (.succ (.succ (.succ .zero))))))
  have ban : Procedure S Γ (off (RawBind.siteKey q) u) :=
    .logical (.premise (.succ (.succ (.succ (.succ .zero)))))
  have dataAt := (((applyAt bound v g x).impElim e).impElim src.conjRight.conjLeft).impElim
    (.logical (.premise (.succ (.succ (.succ .zero)))))
  have a := dataAt.conjRight
  have b := a.conjRight
  have gate := enterScan gt b.conjRight.conjLeft ok
  have fire := (detect gt q u).impElim (Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.join gt dataAt.conjLeft
    (Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.join gt a.conjLeft (Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.join gt b.conjLeft gate)))
  exact .impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro
    ((FixedLookup.NumberGate.quiet gt ban).impElim fire))))))

end RawNumber
end ChoiceCode
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
