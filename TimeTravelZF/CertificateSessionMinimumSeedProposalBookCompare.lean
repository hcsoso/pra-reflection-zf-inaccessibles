import TimeTravelZF.CertificateSessionMinimumSeedProposalBookRecipe
import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentShapeBook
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


open Opening.Specialize (Support numberStep objectStep applyTree start beginBook)
open Inaccessible.Induction.Transfer.Index (Idx entry)
variable {σ : Nat → Term n}

open Aux.Rows (represents)
open Elevate (tagMap joinMap)
def zeroRead (h : Regular Δ ρ) (j : Nat) :
    Proof Δ (.eq (realize ρ 0 (.var j)) (ρ j)) := by
  rw [realize,slot,ite_eq_right (Nat.not_lt_zero _),Nat.sub_zero]
  exact (Numerals.Discharge.discharge .zero .zero (h j)).conjLeft

namespace Compare
open Aux.Rows (Test)
def key : Aux.Rows.Test → Idx
  | .equality => ⟨7,by decide⟩
  | .membership => ⟨8,by decide⟩
def body (q : Aux.Rows.Test) :=
  F.conj (.conj (represents (.var 1) 1) (represents (.var 0) 0))
    (.neg ((q.objTest 1 0).iff (q.numTest (.var 1) (.var 0))))
def args (x y i j : Term n) : List (Arg n) := [.number x,.number y,.object i,.object j]
theorem matchesBook (q : Aux.Rows.Test) (x y i j : Term n) :
    (entry (key q)).bad = wrap (body q) (args x y i j) := by cases q <;> rfl

def number (q : Aux.Rows.Test) (x y : Term n) :=
  joinCode (match q with | .equality => 6 | .membership => 7) x y
def relation (q : Aux.Rows.Test) (i j : Term n) :=
  TreeScan.rendered (joinCode (match q with | .equality => 0 | .membership => 1) i j)
def arrow (a b : Term n) := deny (targetJoin a (deny b))
def equiv (a b : Term n) := targetJoin (arrow a b) (arrow b a)
def bad (a b c d : Term n) := targetJoin (targetJoin a b) (deny (equiv c d))
def result (q : Aux.Rows.Test) (x y i j : Term n) :=
  bad (Terms.rep x i) (Terms.rep y j) (relation q i j) (number q x y)

def relationEq (q : Aux.Rows.Test) (v : Nat → Term n) (η : Nat → Num → Term n) :
    Proof Δ (.eq (code v η 0 (q.objTest 1 0)) (relation q (v 1) (v 0))) := by
  cases q with
  | equality => exact (Shape.rendered (.eq 1 0) v η 0).symmEq
  | membership => exact (Shape.rendered (.mem 1 0) v η 0).symmEq

def numberEq (q : Aux.Rows.Test) (v : Nat → Term n) (h : Regular Δ ρ) :
    Proof Δ (.eq (code v (realize ρ) 0 (q.numTest (.var 1) (.var 0))) (number q (ρ 1) (ρ 0))) := by
  cases q with
  | equality => exact joinMap 6 (zeroRead h 1) (zeroRead h 0)
  | membership => exact joinMap 7 (zeroRead h 1) (zeroRead h 0)

def repEq (v : Nat → Term n) (h : Regular Δ ρ) (i : Nat) :
    Proof Δ (.eq (code v (realize ρ) 0 (represents (.var i) i)) (Terms.rep (ρ i) (v i))) :=
  (repAt _ _ _ _ _).symmEq.eqTrans (tagMap 10 (joinMap 9 (joinMap 5 (zeroRead h i) (.refl _)) (.refl _)))

def arrowEq {a b c d : Term n} (e : Proof Δ (.eq a b)) (f : Proof Δ (.eq c d)) :
    Proof Δ (.eq (arrow a c) (arrow b d)) :=
  tagMap 8 (joinMap 9 e (tagMap 8 f))

def resultEq (q : Aux.Rows.Test) (v : Nat → Term n) (h : Regular Δ ρ) :
    Proof Δ (.eq (code v (realize ρ) 0 (body q)) (result q (ρ 1) (ρ 0) (v 1) (v 0))) := by
  have e := relationEq (Δ := Δ) q v (realize ρ)
  have f := numberEq q v h
  exact joinMap 9 (joinMap 9 (repEq v h 1) (repEq v h 0))
    (tagMap 8 (joinMap 9 (arrowEq e f) (arrowEq f e)))

def tree (q : Aux.Rows.Test) (x y i j g : Term n) :=
  recipe (key q) (body q) g (args x y i j)

def proof (S : Opening.Supports .number P NumberLift.check) (T : Support P concrete) (books : Books P)
    (q : Aux.Rows.Test) (i j z : Term n) (cg : Proof Δ (canonical g))
    (hx : Proof Δ (NumberLift.term x)) (hy : Proof Δ (NumberLift.term y)) :
    Proof Δ (proofAt P z (cons (result q x y i j) g) (tree q x y i j g)) := by
  have e := resultEq q (ZF.push j (firstSlot i)) (addReg (addReg reg hx) hy)
  exact proofMap (mapTwo .nodeCode e.symmEq (.refl _)) (.refl _)
    (derive S T books _ _ _ (matchesBook q x y i j) z cg ⟨hx,hy,()⟩)

end Compare

end Shape
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
