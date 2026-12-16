import TimeTravelZF.TripAgreementProofTreeDepthLedgerMinimumNumeral

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt testAt)
open Annotation (consEq)
variable {log : Term n}
namespace Depth
open Library
open Reindex Lowering Placement Funding
open Cert.Vault.Special
variable {ctx xs ann refs stack trees ms cs pc : Term n} {R : Formula n}
open Exit Annotation
variable {driver : Program 4} {gate : Program 1}
open Track.Batch

open Inputs (pick)
open Library.Encode Source.Quote
variable {idx o m : Nat} {path : List Bool} {Γ : Ctx}
namespace Ledger
variable {labels next flag mark : Term n}

namespace Minimum
open ObjectWalk

def template (a b : Term n) := tagTerm 11 (joinCode 9 (tagTerm 7 a) b)

def templateCompatible (a b c : Term n) :
    Proof Δ (compatible (template a b) (template c b)) := by
  have l := headEq (Δ := Δ) (.numeral 7) a
  have r := headEq (Δ := Δ) (.numeral 7) c
  have L := Signature.atom (replaceBound (.refl _) l.symmEq (withinSelf _))
  have R := Signature.atom (replaceBound (.refl _) r.symmEq (withinSelf _))
  have h : Proof Δ (compatible (tagTerm 7 a) (tagTerm 7 c)) :=
    .conjIntro ((Proof.conjLeft L).eqTrans ((mapTwo .nodeCode (l.eqTrans r.symmEq)
      (.refl _)).eqTrans (Proof.conjLeft R).symmEq))
      ((Proof.conjRight L).eqTrans (Proof.conjRight R).symmEq)
  exact Signature.bind (withinNext (withinSelf (.numeral 10)))
    (Signature.both h (Links.formulaEq (.refl b)))

def compareChange (left : Proof Δ (.eq f g)) (right : Proof Δ (.eq a b))
    (h : Proof Δ (ObjectWalk.compare g b s x y)) : Proof Δ (ObjectWalk.compare f a s x y) :=
  (mapTwo (paramCourse ObjectWalk.step)
    (mapTwo .pairCode (mapTwo .pairCode left left) (mapTwo .pairCode right right))
    (mapTwo .pairCode left (.refl _))).eqTrans h

/-- Only the numerical test changes. Even the source of the comparison
can be an arbitrary archived formula. -/
def replaceTest (c : Term n) (h : Proof Δ (ObjectWalk.compare f (template a b) s x y)) :
    Proof Δ (ObjectWalk.compare f (template c b) s x y) := by
  have e := Cert.Transport.numberTag
    ((Proof.conjLeft (ObjectWalk.expose h)).eqTrans (headEq _ _))
  have child := Pass.underNumber (compareChange e.symmEq (.refl _) h)
  have p := Cert.exposePair ((Proof.conjLeft (ObjectWalk.expose child)).eqTrans (headEq _ _))
  have parts := Pass.underBoth (compareChange p.symmEq (.refl _) child)
  have atomTag := (Proof.conjLeft (ObjectWalk.expose (Proof.conjLeft parts))).eqTrans (headEq _ _)
  refine compareChange e (.refl _) (Pass.quantifyNumber ?_)
  refine compareChange p (.refl _) (Pass.combine ?_ (.conjRight parts))
  exact ObjectWalk.leaf atomTag (headEq _ _) (by decide) (noAtoms _ _ _ atomTag (by decide))

def testPayload (i : Term n) := pair (val (num (.var 0))) (literal i)
def oldPayload : Term n := pair (val (num (.var 0))) (val (num (.var 1)))
def rest (A : F) : Term n := val (form (A.substN (Aux.under nextVar)))

def expandQuestion (A : F) :
    Proof Δ (.eq (question A) (template oldPayload (rest A))) :=
  mapTwo .nodeCode (.refl _) (Encode.tag 9 (Encode.join
    (Encode.tag 7 (Encode.join (Encode.ident _) (Encode.ident _))) (Encode.ident _)))

def trialShape (A : F) (i : Term n) : Proof Δ (compatible (question A) (trial A i)) :=
  Links.join (Links.formulaEq (expandQuestion A))
    (templateCompatible oldPayload (rest A) (testPayload i))

def shiftReader (w i j : Term n) :
    Proof Δ (.eq (Env.obj (frame w j)) (Env.obj (frame w i))) :=
  (Proof.conjLeft (Env.extendEq true w j)).eqTrans (Proof.conjLeft (Env.extendEq true w i)).symmEq

def rebase {m : Term n} (A : F) (j : Term n)
    (call : Proof Δ (Track.caller N p s log f x t r v m (question A) (frame w i) (Env.obj (frame w i)))) :
    Proof Δ (Track.caller N p s log f x t r v m (trial A i) (frame w j) (Env.obj (frame w j))) := by
  have data := Proof.conjRight call
  have E := Proof.conjRight data
  have V := Track.Batch.changeRight (expandQuestion A) (Proof.conjRight E)
  have obj := shiftReader (Δ := Δ) w i j
  exact .conjIntro (.conjLeft call) (.conjIntro (Links.join (.conjLeft data) (trialShape A i))
    (.conjIntro ((Proof.conjLeft E).eqTrans (trialAgreement A w i j))
      (.conjIntro (Pass.bindings (.refl _) obj (replaceTest (testPayload i) (.conjLeft V)))
        (Pass.bindings (.refl _) (mapTwo (Lists.transform (.proj 1)) obj (.refl .one))
          (replaceTest (testPayload i) (.conjRight V))))))

def restore {m : Term n} (A : F)
    (call : Proof Δ (Track.caller N p s log f x t r v m (trial A i) (frame w j) (Env.obj (frame w j)))) :
    Proof Δ (Track.caller N p s log f x t r v m (question A) (frame w i) (Env.obj (frame w i))) := by
  have data := Proof.conjRight call
  have E := Proof.conjRight data
  have V := Proof.conjRight E
  have obj := shiftReader (Δ := Δ) w j i
  refine .conjIntro (.conjLeft call) (.conjIntro (Links.join (.conjLeft data)
    (Signature.reverse (trialShape A i))) (.conjIntro
    ((Proof.conjLeft E).eqTrans (trialAgreement A w i j).symmEq) ?_))
  exact Track.Batch.changeRight (expandQuestion A).symmEq
    (.conjIntro (Pass.bindings (.refl _) obj (replaceTest oldPayload (.conjLeft V)))
      (Pass.bindings (.refl _) (mapTwo (Lists.transform (.proj 1)) obj (.refl .one))
        (replaceTest oldPayload (.conjRight V))))

def rewritten (g x y c : Term n) :=
  let z := pointer c
  denialTree g x y (noteAt z) (refAt z) (images z)

def saveEarlier (A : F) (labels j : Term n)
    (h : Proof Δ (Context.usable N p s log (frame w i) (neg (question A)) x c)) :
    Proof Δ (checked labels N p s log (frame w j) (neg (trial A i)) x
      (rewritten (trial A i) x (frame w j) c)) :=
  fromCaller labels (rebase A j (Context.call h))

def recoverEarlier (A : F) (labels : Term n)
    (h : Proof Δ (Context.usable N p s log (frame w j) (neg (trial A i)) x c)) :
    Proof Δ (checked labels N p s log (frame w i) (neg (question A)) x
      (rewritten (question A) x (frame w i) c)) :=
  fromCaller labels (restore A (Context.call h))

def changeOwner (A : F) (labels k : Term n)
    (h : Proof Δ (Context.usable N p s log (frame w j) (neg (trial A i)) x c)) :
    Proof Δ (checked labels N p s log (frame w k) (neg (trial A i)) x
      (rewritten (trial A i) x (frame w k) c)) :=
  fromCaller labels (rebase A k (restore A (Context.call h)))
end Minimum

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
