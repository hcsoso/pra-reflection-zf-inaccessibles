import TimeTravelZF.TripAgreementTrackHistory

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace Track
open Inputs Inputs.Archive Inputs.Archive.Links Inputs.Archive.Links.Cert
open Inputs.Archive.Links.Cert.Vault.Special
open Inputs.Archive.Links.Cert.Vault.Special.Support (clock)
open Inputs.Archive.Links.Cert.Vault.Special.Support.Check (header)
open Inputs.Archive.Links.Cert.Vault.Special.Support.Check.Origin
open Funding (required)
variable {log book vault shelf labels key : Term n}

def insertion (x y w p log : Term n)
    (live : Proof Δ (Env.live (count s) (Env.obj w)))
    (paid : Proof Δ (Internal.lower N (required (.unary TriggerKeys.insertKey (pair i (pair b c)))))) :
    let h := clock s
    let u := output N s x (.numeral 2)
    let v := post N u y .zero
    let L := frameAt w (count s) h c 3 1
    let R := frameAt w (count s) h c 4 1
    let logL := Mixed.after N u y log (leftHole c) L
    let logR := Mixed.after N v y logL (rightHole c) R
    let out := post N v y .zero
    let val := Term.ternary TriggerRecord.insertion w (pair (count s) h) c
    Proof Δ (.conj
      (holds N p out logR (leftHole c) (fst val) (Mixed.note N u y L)
        (Mixed.pointer log (leftHole c)) L (Env.obj L))
      (holds N p out logR (rightHole c) (snd val) (Mixed.note N v y R)
        (Mixed.pointer logL (rightHole c)) R (Env.obj R))) := by
  have grade := insertGrades paid
  have access := Mixed.insertionAccess s x y w (clock s) c p log
    (Proof.conjLeft grade) (Proof.conjLeft (Proof.conjRight grade))
  have rows := ObjectWalk.Mixed.insertion N x y (clock s) c live
  exact .conjIntro (initial _ _ _ _ access.1 (.conjLeft rows))
    (initial _ _ _ _ access.2 (.conjRight rows))

def collection (x w p log : Term n)
    (live : Proof Δ (Env.live (count s) (Env.obj w)))
    (paid : Proof Δ (Internal.lower N (required (.unary TriggerKeys.collectKey (pair a c))))) :
    let h := clock s
    let u := output N s x (.numeral 4)
    let fr := frameAt w (count s) h (pair a c) 5 5
    let log' := Mixed.after N u x log (colHole a c) fr
    let val := Term.ternary TriggerRecord.collection w (pair (count s) h) (pair a c)
    Proof Δ (holds N p (post N u x .zero) log' (colHole a c) val (Mixed.note N u x fr)
      (Mixed.pointer log (colHole a c)) fr (Env.obj fr)) :=
  initial _ _ _ _ (Mixed.collectionAccess s x w (clock s) (pair a c) p log (.conjLeft (collectionGrades paid)))
    (ObjectWalk.Mixed.collection N x (clock s) (pair a c) live)

def retainInsertion (a b g q l k : Term n) (ok : Proof Δ (holds N p s log f x t r w m)) :
    let u := post N s a .zero
    let v := post N u b .zero
    let first := Mixed.after N u b log g l
    let second := Mixed.after N v b first q k
    Proof Δ (holds N p (post N v b .zero) second f x t r w m) :=
  append _ (draw b .one (append _ (draw b .one (draw a .one ok))))

def retainCollection (a g l : Term n) (ok : Proof Δ (holds N p s log f x t r w m)) :
    let u := output N s a (.numeral 4)
    Proof Δ (holds N p (post N u a .zero) (Mixed.after N u a log g l) f x t r w m) :=
  append _ (draw a .one (draw a (.numeral 3) ok))
end Track

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
