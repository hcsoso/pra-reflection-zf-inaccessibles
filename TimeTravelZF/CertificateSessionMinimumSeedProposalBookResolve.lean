import TimeTravelZF.CertificateSessionMinimumSeedProposalBookCompare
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
namespace Compare
variable {c : Term n}

namespace Local
def has (g a : Term n) := present (C g) (R a)
def head (a g : Term n) : Proof Δ (has (cons a g) a) :=
  memTransport (Opening.push _ _) (.refl _) (presentHead _ _)
def tail (a : Term n) (h : Proof Δ (has g b)) : Proof Δ (has (cons a g) b) :=
  memTransport (Opening.push _ _) (.refl _) (presentTail _ h)
def pairEq (a b : Term n) :
    Proof Δ (.eq (R (targetJoin a b)) (targetJoin (R a) (R b))) := Opening.both _ _
def no (h : Proof Δ (has g (deny a))) : Proof Δ (present (C g) (deny (R a))) :=
  memTransport (.refl _) (denyEq _).symmEq h
def noPair (h : Proof Δ (has g (deny (targetJoin a b)))) :
    Proof Δ (present (C g) (deny (targetJoin (R a) (R b)))) :=
  memTransport (.refl _) (tagMap 8 (pairEq _ _).symmEq) (no h)
def noNo (h : Proof Δ (has g (deny (deny a)))) :
    Proof Δ (present (C g) (deny (deny (R a)))) :=
  memTransport (.refl _) (tagMap 8 (denyEq _).symmEq) (no h)

variable (S : Opening.Supports .number P NumberLift.check)
def refute (a g : Term n) := clashTree a (cons (deny a) g)
include S in
def falseAt (z : Term n) (ha : Proof Δ (has g a)) :
    Proof Δ (proofAt P z (cons (deny a) g) (refute a g)) :=
  clash S (tail _ ha) (no (head _ _))

def rejectPair (a b g : Term n) :=
  let h := cons (deny (targetJoin a b)) g
  Descend.fork a b h (refute a h) (refute b h)
include S in
def pairAt (z : Term n) (ha : Proof Δ (has g a)) (hb : Proof Δ (has g b)) :
    Proof Δ (proofAt P z (cons (deny (targetJoin a b)) g) (rejectPair a b g)) :=
  fork S (noPair (head _ _)) (falseAt S z (tail _ ha)) (falseAt S z (tail _ hb))

def applyArrow (a b g : Term n) := Descend.fork a (deny b) g (refute a g) (refute (deny b) g)
include S in
def arrowAt (z : Term n) (ha : Proof Δ (has g a)) (hb : Proof Δ (has g (deny b)))
    (hab : Proof Δ (has g (arrow a b))) :
    Proof Δ (proofAt P z g (applyArrow a b g)) :=
  fork S (noPair hab) (falseAt S z ha) (falseAt S z hb)

def pick (rev : Bool) (a b : Term n) := if rev then b else a
def useIff (rev : Bool) (a b g : Term n) :=
  let h := cons (equiv a b) g
  let left := arrow a b
  let right := arrow b a
  doubleTree (equiv a b) g (AddressCode.unpack left right h
    (applyArrow (pick rev a b) (pick rev b a) (cons left (cons right h))))

include S in
def iffAt (rev : Bool) (z : Term n) (ha : Proof Δ (has g (pick rev a b)))
    (hb : Proof Δ (has g (deny (pick rev b a)))) (he : Proof Δ (has g (deny (deny (equiv a b))))) :
    Proof Δ (proofAt P z g (useIff rev a b g)) := by
  refine double S (noNo he) (unpack S (memTransport (.refl _) (pairEq _ _).symmEq
    (head _ _)) (arrowAt S z (tail _ (tail _ (tail _ ha))) (tail _ (tail _ (tail _ hb))) ?_))
  cases rev
  · exact head _ _
  · exact tail _ (head _ _)

def resolve (rev : Bool) (a b c d g l : Term n) :=
  let key := bad a b c d
  let h := cons (deny key) g
  cutTree key g l (Descend.fork (targetJoin a b) (deny (equiv c d)) h
    (rejectPair a b h) (useIff rev c d (cons (deny (deny (equiv c d))) h)))

include S in
def resolveAt (rev : Bool) (ha : Proof Δ (has g a)) (hb : Proof Δ (has g b))
    (hc : Proof Δ (has g (pick rev c d))) (hd : Proof Δ (has g (deny (pick rev d c))))
    (book : Proof Δ (proofAt P z (cons (bad a b c d) g) l)) :
    Proof Δ (proofAt P z g (resolve rev a b c d g l)) :=
  cut S book (fork S (noPair (head _ _)) (pairAt S z (tail _ ha) (tail _ hb))
    (iffAt S rev z (tail _ (tail _ hc)) (tail _ (tail _ hd)) (head _ _)))
end Local
end Compare

end Shape
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
