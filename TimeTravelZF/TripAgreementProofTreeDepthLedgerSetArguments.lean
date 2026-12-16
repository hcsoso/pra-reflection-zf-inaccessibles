import TimeTravelZF.TripAgreementProofTreeDepthLedgerSetTrees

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

namespace TriggerDraw
open Support.Check.Origin (leftHole rightHole colHole)
variable {fr fr' objs objs' t' r' : Term n}

def boundNew (w j : Term n) : Proof Δ (.eq (Facts.pt (Env.extended false w j) .zero) j) :=
  (Env.readMap (.conjLeft (Env.extendEq false w j)) .zero).eqTrans (Env.first _ _)

def boundOld (w j i : Term n) :
    Proof Δ (.eq (Facts.pt (Env.extended false w j) (plus i .one)) (Facts.pt w i)) :=
  (mapTwo getDefault (.conjLeft (Env.extendEq false w j))
    ((addSucc i .zero).eqTrans (mapOne .succ (addZero _)))).eqTrans (Env.next _ _ _)

def collectPosition (N s x : Term n) :
    Proof Δ (validAt (count (collected N s x)) (plus (count s) (.numeral 5))) := by
  have len := (outputCount (Δ := Δ) N s x (.numeral 4)).eqTrans
    ((addAssoc _ _ _).eqTrans (mapTwo .add (.refl _) (numeralSum 4 4)))
  have endEq := (addAssoc (Δ := Δ) (count s) (.numeral 6) (.numeral 2)).eqTrans
    (mapTwo .add (.refl _) (numeralSum 6 2))
  exact outputBase N x (.numeral 2) (replaceBound len.symmEq (addSucc _ (.numeral 5))
    (fitOfGap endEq))

def rightRecord (s w c : Term n) := recordAt w (count s) (Support.clock s) c 4 1 8
def leftRecord (s w c : Term n) := recordAt w (count s) (Support.clock s) c 3 1 4
def insertFrame (s w : Term n) := Env.extended false w (plus (count s) .one)
def collectFrame (s w : Term n) := Env.extended false w (plus (count s) (.numeral 5))

def insertVerified (labels : Term n) (h : Above Δ s (Facts.pt w i) (Facts.pt w b) a)
    (diag : Diagonal Δ (inserted N s (Facts.pt w i) y))
    (left : Proof Δ (Track.caller N p (inserted N s (Facts.pt w i) y) log (leftHole c)
      (leftRecord s w c) t r fr objs (leftHole c) (insertFrame s w) (Env.obj (insertFrame s w))))
    (right : Proof Δ (Track.caller N p (inserted N s (Facts.pt w i) y) log (rightHole c)
      (rightRecord s w c) t' r' fr' objs' (rightHole c) (insertFrame s w) (Env.obj (insertFrame s w)))) :
    Proof Δ (verified labels N p (inserted N s (Facts.pt w i) y) log w (tagTerm 10 (body i b c))
      (insertArg (count s) (insertData s w c)) (insertTree s w i b c (packet t r objs) (packet t' r' objs'))) := by
  let q := plus (count s) .one
  have e := completed N y h
  have fresh := (boundNew (Δ := Δ) w q).symmEq
  have L := shiftEdge (boundOld w q i).symmEq fresh e.left
  have R := shiftEdge fresh (boundOld w q b).symmEq e.right
  exact witness (diag (.conjLeft e.right)) (join (precedence L) (join (precedence R)
    (join (denial (Minimum.fromCaller labels left)) (denial (Minimum.fromCaller labels right)))))

def collectVerified (labels : Term n) (diag : Diagonal Δ (collected N s x))
    (call : Proof Δ (Track.caller N p (collected N s x) log (colHole a c)
      (collectData s w a c) t r fr objs (colHole a c) (collectFrame s w) (Env.obj (collectFrame s w)))) :
    Proof Δ (verified labels N p (collected N s x) log w (tagTerm 10 (neg (colHole a c)))
      (collectArg (count s) (collectData s w a c)) (collectTree s w a c (packet t r objs))) :=
  witness (diag (collectPosition N s x)) (denial (Minimum.fromCaller labels call))

end TriggerDraw
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
