import TimeTravelZF.TripAgreementTrackReplay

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

def insertCallers (state : State Δ N p s book log vault shelf labels) (x y : Term n)
    (room : Proof Δ (Internal.lower (Birth.amount s) (.numeral 3)))
    (sc : Proof Δ (fitsAt (.unary .succ (size (Env.obj w))) c))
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
      (caller N p out logR (leftHole c) (fst val) (Mixed.note N u y L)
        (Mixed.pointer log (leftHole c)) L (Env.obj L) (leftHole c) L (Env.obj L))
      (caller N p out logR (rightHole c) (snd val) (Mixed.note N v y R)
        (Mixed.pointer logL (rightHole c)) R (Env.obj R) (rightHole c) R (Env.obj R))) := by
  have next := state.insert x y room live sc paid
  have both := insertion x y w p log live paid
  exact .conjIntro (start next (noteZero _ _ _ _) (.conjLeft both)) (start next (noteZero _ _ _ _) (.conjRight both))

def collectCaller (state : State Δ N p s book log vault shelf labels) (x : Term n)
    (room : Proof Δ (Internal.lower (Birth.amount s) (.numeral 3)))
    (idx : Proof Δ (Inputs.inRange (Env.obj w) a))
    (sc : Proof Δ (fitsAt (.unary .succ (.unary .succ (size (Env.obj w)))) c))
    (live : Proof Δ (Env.live (count s) (Env.obj w)))
    (paid : Proof Δ (Internal.lower N (required (.unary TriggerKeys.collectKey (pair a c))))) :
    let h := clock s
    let u := output N s x (.numeral 4)
    let fr := frameAt w (count s) h (pair a c) 5 5
    let log' := Mixed.after N u x log (colHole a c) fr
    let val := Term.ternary TriggerRecord.collection w (pair (count s) h) (pair a c)
    Proof Δ (caller N p (post N u x .zero) log' (colHole a c) val (Mixed.note N u x fr)
      (Mixed.pointer log (colHole a c)) fr (Env.obj fr) (colHole a c) fr (Env.obj fr)) :=
  start (state.collect x room live idx sc paid) (noteZero _ _ _ _) (collection x w p log live paid)

def useCaller (ok : Proof Δ (caller N p s log f x t r w m g y q)) :
    Proof Δ (Formula.conj (pointsTo log (size log) g t r)
      (.conj (Vault.Correspondence.agreement w y f g)
        (ObjectWalk.Joint.valid f g (Mixed.boardFor s t) (Env.obj w) (shift q (width (Annotation.page t)))))) := by
  have D := read (Proof.conjLeft ok)
  have A := Proof.conjRight ok
  have eq := Proof.conjLeft A
  have rev : Proof Δ (compatible g f) :=
    .conjIntro (Proof.conjLeft eq).symmEq (Proof.conjRight eq).symmEq
  exact .conjIntro (retarget D.acc.index rev) (.conjIntro (.conjLeft (.conjRight A)) (callerReturn ok))
end Track

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
