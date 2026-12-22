import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineOpenChoose
import TimeTravelZF.CertificateSessionMinimumSeedProposalBookWidthResolve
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


def linkRead (a b c g : Term n) (px : Scoped Δ d x) (py : Scoped Δ d y)
    (left : Proof Δ (wide d l)) (right : Proof Δ (wide d r)) (final : Proof Δ (wide d u)) :
    Proof Δ (wide d (Shell.linkRead a b c x y g l r u)) :=
  Opening.Width.unpack _ _ _ (Opening.Width.unpack _ _ _ (Width.cut py.fit
    (Width.cut px.fit (Width.keep _ _ final) (Width.keep _ _ left) _) (Width.keep _ _ right) _))

def linkGive (x y g : Term n) (fa : Scoped Δ d a) (fb : Scoped Δ d b) (fc : Scoped Δ d c)
    (left : Proof Δ (wide d l)) (right : Proof Δ (wide d r)) (final : Proof Δ (wide d u)) :
    Proof Δ (wide d (Shell.linkGive a b c x y g l r u)) :=
  Width.fork _ _ _ fa.fit (fb.both fc).fit (Width.keep _ _ left)
    (Width.fork _ _ _ fb.fit fc.fit (Width.keep _ _ right) (Width.keep _ _ final))

def twoMore (d : Term n) := Term.unary .succ (.unary .succ d)
def twoSlots (d : Term n) : Proof Δ (Internal.lower (twoMore d) (.numeral 2)) :=
  incBound (incBound (withinOf (zeroAdd d)))

def matrixAt (q : Aux.Rows.Test) (z : Term n) (adm : Proof Δ (Uniform.admissible k a))
    (eq : Proof Δ (.eq a (Shell.syntaxAt q x y)))
    (hx : Proof Δ (Bounds.inTerm k x)) (hy : Proof Δ (Bounds.inTerm k y)) :
    Scoped Δ (twoMore (sizeAt k z)) (Shell.matrix q x y) := by
  have e := (mapTwo AuxCode.matrix (.refl k) eq).eqTrans (Shell.objectEq q k x y)
  refine ⟨Shell.matrixFixed q hx hy, ObjectRoom.child (ObjectRoom.child
    (ObjectRoom.move e.symmEq (ObjectRoom.Checked.extend (fitOfGap (Proof.refl (sizeAt k z))) ?_)))⟩
  exact ObjectRoom.move (unaryComp (Source.render ZF.Bisimulation.templates) _ (slots k a)
    (.refl (Quote.Expose.body k a))) (EmbeddedRoom.render (BodyInduction.Scope.body adm))

def separate (h : Scoped Δ d (targetJoin a b)) : Scoped Δ d a × Scoped Δ d b := by
  have p := NumberLift.parts ((Opening.both a b).symmEq.eqTrans h.normal)
  have v := Bounds.splitAt (ObjectRoom.join a b) h.bound
  exact ⟨⟨p.conjLeft,v.conjLeft⟩,⟨p.conjRight,v.conjRight⟩⟩

def rootCtx (a g l r : Term n) :
    Proof Δ (.eq (TreeScan.ctx (Evaluation.lower (cutTree a g l r))) (C g)) :=
  (lowerContext _).eqTrans ((TreeScan.ctxMap (evaluateCell 3 2 _ g l r)).eqTrans (cellContext _ _ _ _ _))

def twoGive (g : Term n) (fa : Scoped Δ (twoMore d) a)
    (hx : Proof Δ (NumberLift.term x)) (hy : Proof Δ (NumberLift.term y))
    (v : Proof Δ (wide (twoMore d) l)) :
    Proof Δ (wide d (Shell.twoGive a x y g l)) :=
  Width.choose _ _ _ hx fa.ex.fit (rootCtx _ _ _ _)
    (Width.choose _ _ _ hy fa.fit (keepCtx _ _ _) (Width.keep _ _ v))

def twoRead (a g : Term n) (v : Proof Δ (wide (twoMore d) l)) :
    Proof Δ (wide d (Shell.twoRead a g l)) :=
  Width.keep _ _ (Width.single _ _ (Width.single _ _ v))

end AtomicProof
end Width
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
