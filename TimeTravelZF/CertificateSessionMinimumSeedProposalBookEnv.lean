import TimeTravelZF.CertificateSessionMinimumSeedProposalBookShift
import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentShapeCode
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


namespace Descent
open TupleCode (first rest)
open Script.Scan (nonzeroTerm liveEq)
open Traversal (Rules choose)
attribute [local irreducible] Arithmetic.Certificate.program
variable {x y z a b d k s l h j w : Term n}



open Descend (widthAt flag localCtx pos opp deny)
open TreeScan (present)
variable {P : Program 2} {atom binder : Term 3}

open Script.Scan (needLive passLive)
open ArityProgram (formulaArity)
open Descend (arg nextNeg nextConj nextEx)


open OpenCode (Part)
open TreeScan (memTransport presentHead presentTail)
open NumberLift (canonical pairCtx renameCtx)
variable {g : Term n}

open Lowering
open Opening (C R good)
open TreeScan (clashCell cutCell unaryCell terminal deniedCtx)
open TreeSyntax (ok)
open Evaluation (raw)
variable {S : Opening.Supports .number P NumberLift.check}

open Inaccessible.Induction Aux Aux.Replay
open TreeScan.Library.Encode (val ident)
open Source.Quote (form num lit)
open TreeScan.Rename (extend)
namespace Shape


open TreeScan.Travel.Agreement.ProofTree.Path.Retain.Related
open TreeScan.Travel.Agreement.ProofTree.Path.Retain.Related.Instantiation
open Numerals (raised)
variable {ρ : Nat → Term n} {t u : Term n}

def Regular (Δ : List (Formula n)) (ρ : Nat → Term n) := ∀ j, Proof Δ (NumberLift.term (ρ j))

def slot (ρ : Nat → Term n) (d j : Nat) :=
  if j < d then tagTerm 0 (.numeral j) else raised (ρ (j-d)) (.numeral d)

def realize (ρ : Nat → Term n) (d : Nat) : Num → Term n
  | .var j => slot ρ d j
  | .zero => tagTerm 1 .zero
  | .succ u => tagTerm 2 (realize ρ d u)
  | .add u v => joinCode 3 (realize ρ d u) (realize ρ d v)
  | .mul u v => joinCode 4 (realize ρ d u) (realize ρ d v)

def trivialEnv (i : Nat) : Term n := tagTerm 0 (.numeral i)

def reg : Regular (n := n) Δ trivialEnv := fun _ => NumberLift.variableAt _

def addReg (h : Regular Δ ρ) (ht : Proof Δ (NumberLift.term t)) :
    Regular Δ (ZF.push t ρ) := by
  intro j
  cases j with
  | zero => exact ht
  | succ j => exact h j

def slotReg (h : Regular Δ ρ) (d j : Nat) : Proof Δ (NumberLift.term (slot ρ d j)) := by
  unfold slot
  split
  · exact NumberLift.variableAt _
  · exact (Numerals.Discharge.discharge .zero _ (h _)).conjRight.conjLeft

def regular (h : Regular Δ ρ) (d : Nat) (u : Num) : Proof Δ (NumberLift.term (realize ρ d u)) := by
  match u with
  | .var j => exact slotReg h d j
  | .zero => exact NumberLift.zeroAt _
  | .succ a => exact NumberLift.next (regular h d a)
  | .add a b => exact NumberLift.plus (regular h d a) (regular h d b)
  | .mul a b => exact NumberLift.times (regular h d a) (regular h d b)
termination_by structural u

def slotMove (t : Term n) (h : Regular Δ ρ) (d j : Nat) :
    Proof Δ (.eq (substNum Numerals.op t (slot ρ (d+1) j) (.numeral d))
      (slot (ZF.push t ρ) d j)) := by
  by_cases lt : j < d
  · rw [slot, ite_eq_left (show j < d+1 by omega), slot, ite_eq_left lt]
    exact (Numerals.variableAt Numerals.replace _ _ _).eqTrans
      (Numerals.near _ (toUpper (Raise.numeralLe (j+1) d lt)))
  by_cases e : j = d
  · subst j
    rw [slot,ite_eq_left (Nat.lt_succ_self _),slot,ite_eq_right lt,Nat.sub_self]
    exact (Numerals.variableAt Numerals.replace _ _ _).eqTrans (Numerals.same _ _)
  rw [slot,ite_eq_right (show ¬j < d+1 by omega),slot,ite_eq_right lt,
    show j - d = (j-(d+1))+1 by omega]
  exact (Numerals.Discharge.discharge t (.numeral d) (h (j-(d+1)))).conjRight.conjRight

def realizeMove (t : Term n) (h : Regular Δ ρ) (d : Nat) (u : Num) :
    Proof Δ (.eq (substNum Numerals.op t (realize ρ (d+1) u) (.numeral d))
      (realize (ZF.push t ρ) d u)) := by
  match u with
  | .var j => exact slotMove t h d j
  | .zero => exact Numerals.constant Numerals.replace _ _ _
  | .succ a => exact (Numerals.branch2 Numerals.replace _ _ _).eqTrans (Elevate.tagMap 2 (realizeMove t h d a))
  | .add a b => exact (Numerals.branch3 Numerals.replace _ _ _ _).eqTrans (Elevate.tagMap 3 (mapTwo .pairCode (realizeMove t h d a) (realizeMove t h d b)))
  | .mul a b => exact (Numerals.branch4 Numerals.replace _ _ _ _).eqTrans (Elevate.tagMap 4 (mapTwo .pairCode (realizeMove t h d a) (realizeMove t h d b)))
termination_by structural u

def slotId (d j : Nat) : Proof Δ (.eq (slot trivialEnv d j) (tagTerm 0 (.numeral j))) := by
  unfold slot
  split
  · exact .refl _
  · have e : d+(j-d) = j := by omega
    have r := numeralSum (Δ := Δ) d (j-d)
    rw [e] at r
    exact (Numerals.raiseVar _ _).eqTrans (Elevate.tagMap 0 r)

def literalId (d : Nat) (u : Num) : Proof Δ (.eq (literal d u) (realize trivialEnv d u)) := by
  match u with
  | .var j => exact (LiteralSubst.varAt j).eqTrans (slotId d j).symmEq
  | .zero => exact Library.Encode.tag 1 (numeralEquation Library.Encode.args 0)
  | .succ a => exact Library.Encode.tag 2 (literalId d a)
  | .add a b => exact Library.Encode.tag 3 (Library.Encode.join (literalId d a) (literalId d b))
  | .mul a b => exact Library.Encode.tag 4 (Library.Encode.join (literalId d a) (literalId d b))
termination_by structural u

def codeId (σ : Nat → Term n) (d : Nat) (A : F) :
    Proof Δ (.eq (code σ literal d A) (code σ (realize trivialEnv) d A)) := by
  match A with
  | .eq i j => exact .refl _
  | .mem i j => exact .refl _
  | .prec i j => exact .refl _
  | .roof i => exact .refl _
  | .bank i => exact .refl _
  | .row u i => exact Elevate.tagMap 5 (mapTwo .pairCode (literalId d u) (.refl _))
  | .numEq u v => exact Elevate.tagMap 6 (mapTwo .pairCode (literalId d u) (literalId d v))
  | .lt u v => exact Elevate.tagMap 7 (mapTwo .pairCode (literalId d u) (literalId d v))
  | .neg a => exact Elevate.tagMap 8 (codeId σ d a)
  | .conj a b => exact Elevate.tagMap 9 (mapTwo .pairCode (codeId σ d a) (codeId σ d b))
  | .ex a => exact Elevate.tagMap 10 (codeId (TreeScan.Rename.extend σ) d a)
  | .exN a => exact Elevate.tagMap 11 (codeId σ (d+1) a)
termination_by structural A

def codeMove (t : Term n) (h : Regular Δ ρ) (σ : Nat → Term n) (d : Nat) (A : F) :
    Proof Δ (.eq (concrete.form (code σ (realize ρ) (d+1) A) (.numeral d) t)
      (code σ (realize (ZF.push t ρ)) d A)) := by
  match A with
  | .eq i j => exact Instantiation.low Numerals.op _ _ 0 (by decide) (Script.Scan.headEq _ _)
  | .mem i j => exact Instantiation.low Numerals.op _ _ 1 (by decide) (Script.Scan.headEq _ _)
  | .prec i j => exact Instantiation.low Numerals.op _ _ 2 (by decide) (Script.Scan.headEq _ _)
  | .roof i => exact Instantiation.low Numerals.op _ _ 3 (by decide) (Script.Scan.headEq _ _)
  | .bank i => exact Instantiation.low Numerals.op _ _ 4 (by decide) (Script.Scan.headEq _ _)
  | .row u i => exact (Instantiation.lift5 Numerals.op _ _ _ _).eqTrans (Elevate.tagMap 5 (mapTwo .pairCode (realizeMove t h d u) (.refl _)))
  | .numEq u v => exact (Instantiation.lift6 Numerals.op _ _ _ _).eqTrans (Elevate.tagMap 6 (mapTwo .pairCode (realizeMove t h d u) (realizeMove t h d v)))
  | .lt u v => exact (Instantiation.lift7 Numerals.op _ _ _ _).eqTrans (Elevate.tagMap 7 (mapTwo .pairCode (realizeMove t h d u) (realizeMove t h d v)))
  | .neg a => exact (Instantiation.lift8 Numerals.op _ _ _).eqTrans (Elevate.tagMap 8 (codeMove t h σ d a))
  | .conj a b => exact (Instantiation.lift9 Numerals.op _ _ _ _).eqTrans (Elevate.tagMap 9 (mapTwo .pairCode (codeMove t h σ d a) (codeMove t h σ d b)))
  | .ex a => exact (Instantiation.lift10 Numerals.op _ _ _).eqTrans (Elevate.tagMap 10 (codeMove t h (TreeScan.Rename.extend σ) d a))
  | .exN a => exact (Instantiation.lift11 Numerals.op _ _ _).eqTrans (Elevate.tagMap 11 (codeMove t h σ (d+1) a))
termination_by structural A

end Shape
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
