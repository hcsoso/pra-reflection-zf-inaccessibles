import TimeTravelZF.TripAgreementProofTreePathRetainBody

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
namespace Path
open PairRange

namespace Retain

open RebuildRows
variable {key H out : Term n} {rev : Bool} {op : Program 2}

open Library.Encode Source.Quote ObjectWalk Occurrence Library.Partial

namespace Rows
variable {ctx xs cs : Term n}

def arg (y a ctx xs cs : Term n) := pair (pair y a) (pair ctx (pair xs cs))

def cell (j y a ctx xs cs : Term n) :=
  liftTree (Env.get ctx j) y a (Env.get xs j) (Reframe.run y (Env.get cs j))

def body : Term 6 := cell (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)

def values (j y a ctx xs cs : Term n) : Fin 6 → Term n :=
  Fin.cases j (Fin.cases y (Fin.cases a (Fin.cases ctx (Fin.cases xs (Fin.cases cs Fin.elim0)))))

def selectors : Arguments 2 6 :=
  let l := fun x : Program 2 => leftCode.apply₁ x
  let r := fun x : Program 2 => rightCode.apply₁ x
  let q : Program 2 := .proj 1
  .cons (.proj 0) (.cons (l (l q)) (.cons (r (l q)) (.cons (l (r q))
    (.cons (l (r (r q))) (.cons (r (r (r q))) .nil)))))

def program : Program 2 := .comp (Test.term body) selectors

set_option maxHeartbeats 1200000 in
theorem inst (j y a ctx xs cs : Term n) :
    body.subst (values j y a ctx xs cs) = cell j y a ctx xs cs := by
  simp only [body,cell,liftTree,rebuild,run,runAt,addr,radius,plus,limit,pack,pair,
    Env.extended,Reframe.run,Env.get,Term.subst_binary,Term.subst_unary,Term.subst_zero,
    Term.subst_one,Term.subst]
  rfl

def equation (j y a ctx xs cs : Term n) :
    Proof Δ (.eq (.binary program j (arg y a ctx xs cs)) (cell j y a ctx xs cs)) := by
  have p := Test.termEq (Δ := Δ) (values j y a ctx xs cs) body
  rw [inst] at p
  let ts := binaryArgs j (arg y a ctx xs cs)
  have q : Proof Δ (.eq (.app (.proj 1) ts) (arg y a ctx xs cs)) := .equation (.proj 1 ts)
  refine Proof.eqTrans ?_ p
  refine Proof.replaceArgs (f := Test.term body) (xs := argumentTerms ts selectors)
    (.equation (.comp _ _ _)) ?_
  exact consEq (.equation (.proj 0 ts)) (consEq (Copy.L (Copy.L q)) (consEq (Copy.R (Copy.L q))
    (consEq (Copy.L (Copy.R q)) (consEq (Copy.L (Copy.R (Copy.R q)))
      (consEq (Copy.R (Copy.R (Copy.R q))) (fun i => Fin.elim0 i))))))

def row (a : Term n) (old : Proof Δ (Context.usable N p s log y (Env.get ctx j)
    (Env.get xs j) (Env.get cs j))) :
    Proof Δ (.conj (Context.usable N p s log (Env.extended false y a)
      (.unary Commute.targetLift (Env.get ctx j)) (Env.get xs j) (.binary program j (arg y a ctx xs cs)))
      (.eq (pointer (.binary program j (arg y a ctx xs cs))) (pointer (Env.get cs j)))) := by
  have e := equation (Δ := Δ) j y a ctx xs cs
  have tree := liftValid a (Reframe.exactFrame old)
  have eq := Reframe.runEq y (Proof.conjLeft old)
  have ptr := (ptrEq eq).eqTrans (packetEq _ _ _ _ _ _)
  refine .conjIntro (Context.useExact (changeCert e tree)) ((ptrEq e).eqTrans ?_)
  exact (samePacket _ _ _ _ _ _ _ _).eqTrans ptr

end Rows

end Retain
end Path
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
