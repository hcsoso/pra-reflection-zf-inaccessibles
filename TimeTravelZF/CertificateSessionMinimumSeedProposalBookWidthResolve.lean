import TimeTravelZF.CertificateSessionMinimumSeedProposalBookReduction
import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentBinderWidthScope
import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineOpenRecipe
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
open Sequence (headEq restEq)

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
namespace Width
open ObjectWalk.DiagonalRead (accepts widthTest)
open Opening.Specialize (openAt)
variable {c f : Term n}


namespace AtomicProof
open BinderProof (Scoped zeroLe)
open Shell (inner matrix graphAt ex twiceCtx)
open Shape.Compare (bad equiv arrow relation)
open Shape.Compare.Local (pick resolve applyArrow useIff rejectPair)
open Terms (rep)

def representation (ht : Proof Δ (NumberLift.term t)) (lt : Proof Δ (Internal.lower d (.unary .succ i))) :
    Scoped Δ d (rep t i) := by
  have z := incBound (Δ := Δ) (withinOf (zeroAdd d))
  have s := TreeScan.Clauses.atomScope 0 (by decide) (incBound lt) z
  exact ⟨Terms.repFixed ht i, ObjectRoom.bind (ObjectRoom.joinValid
    (Bounds.transport (ObjectRoom.row _ _).symmEq (ObjectRoom.locate z))
    (ObjectRoom.move (ObjectRoom.sameEq _) (EmbeddedRoom.render s)))⟩

def compareAt (q : Aux.Rows.Test) (e : Proof Δ (Internal.lower d (.numeral 2))) :
    Scoped Δ d (Shape.Compare.relation q .one .zero) := by
  refine ⟨Shell.relFixed q,?_⟩
  cases q with
  | equality => exact EmbeddedRoom.render (TreeScan.Clauses.atomScope 0 (by decide) e (zeroLe e))
  | membership => exact EmbeddedRoom.render (TreeScan.Clauses.atomScope 1 (by decide) e (zeroLe e))

def numerical (q : Aux.Rows.Test) (d : Term n) (hx : Proof Δ (NumberLift.term x))
    (hy : Proof Δ (NumberLift.term y)) : Scoped Δ d (Shape.Compare.number q x y) := by
  refine ⟨Shell.numFixed q hx hy,?_⟩
  cases q with
  | equality => exact ObjectRoom.atom (ObjectRoom.atom6 _) _
  | membership => exact ObjectRoom.atom (ObjectRoom.atom7 _) _

def eqv (u : Scoped Δ d a) (v : Scoped Δ d b) : Scoped Δ d (Shape.Compare.equiv a b) :=
  (u.imp v).both (v.imp u)
def applyAt (g : Term n) (u : Scoped Δ d a) (v : Scoped Δ d b) :
    Proof Δ (wide d (applyArrow a b g)) :=
  Width.fork _ _ _ u.fit v.neg.fit (Width.clash _ _ _) (Width.clash _ _ _)

def iffAt (rev : Bool) (g : Term n) (u : Scoped Δ d a) (v : Scoped Δ d b) :
    Proof Δ (wide d (useIff rev a b g)) := by
  cases rev
  · exact Width.double _ _ (eqv u v).fit (Opening.Width.unpack _ _ _ (applyAt _ u v))
  · exact Width.double _ _ (eqv u v).fit (Opening.Width.unpack _ _ _ (applyAt _ v u))

def resolveAt (rev : Bool) (g : Term n) (p : Scoped Δ d a) (q : Scoped Δ d b)
    (u : Scoped Δ d c) (v : Scoped Δ d f) (book : Proof Δ (wide d l)) :
    Proof Δ (wide d (Shape.Compare.Local.resolve rev a b c f g l)) :=
  Width.cut ((p.both q).both (eqv u v).neg).fit book
    (Width.fork _ _ _ (p.both q).fit (eqv u v).neg.fit
      (Width.fork _ _ _ p.fit q.fit (Width.clash _ _ _) (Width.clash _ _ _))
      (iffAt rev _ u v)) _

def terminal (rev : Bool) (q : Aux.Rows.Test) (g : Term n) (hx : Proof Δ (NumberLift.term x))
    (hy : Proof Δ (NumberLift.term y)) (e : Proof Δ (Internal.lower d (.numeral 2))) :
    Proof Δ (wide d (Shell.closeTree rev q x y g)) :=
  resolveAt rev _ (representation hx e) (representation hy (zeroLe e))
    (compareAt q e) (numerical q _ hx hy)
    (Width.recipe _ _ _ _ (Shape.Compare.matchesBook q x y .one .zero)
      ⟨hx,hy,()⟩ ⟨e,zeroLe e,()⟩)

end AtomicProof
end Width
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
